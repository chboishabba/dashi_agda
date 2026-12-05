#pragma once
// Canonical trace consumer of the stable arithmetic forest. No bigint
// P/Q/T joins. Immutable ropes retain canonical postorder bytes only.
// Reuse the existing valuation cut and P9GCD1 writer, never relabel a
// differently associated trace. Budget is stable payload, not RSS.
#include "pi_p0_stable_prefix_forest.hpp"
namespace paper9_valuation {
struct CanonicalTraceCache {
 using Key=std::pair<unsigned,unsigned>;
 struct Rope;
 using Span=std::shared_ptr<const Rope>;
 struct Rope {Span l,r;std::string bytes;size_t charge;};
 struct Entry {Ledger ledger;Span span;};
 using Ptr=std::shared_ptr<const Entry>;
 struct Work {
  std::vector<std::pair<Key,Ptr>> candidates;
  uint64_t computed=0,reused=0,hits=0;
  void absorb(Work&& w){
   computed+=w.computed;reused+=w.reused;hits+=w.hits;
   candidates.insert(candidates.end(),std::make_move_iterator(w.candidates.begin()),std::make_move_iterator(w.candidates.end()));
  }
 };
 std::map<Key,Ptr> cache;
 size_t budget,retained=0,peak=0;uint64_t evicted=0,computed=0,reused=0,hits=0;
 FactorWriter codec=nullptr;
 explicit CanonicalTraceCache(size_t b):budget(b){}
 static size_t payload(const Ptr& p){
  return sizeof(Key)+sizeof(Entry)+sizeof(Ptr)+p->span->charge+
    sizeof(Factor)*(p->ledger.p.capacity()+p->ledger.q.capacity());
 }
 static Span rope(Span l,Span r,std::string bytes){
  size_t cost=sizeof(Rope)+bytes.capacity()+(l?l->charge:0)+(r?r->charge:0);
  return std::make_shared<Rope>(Rope{std::move(l),std::move(r),std::move(bytes),cost});
 }
 static void write(const Span& p,std::ostream& out){
  if(p->l)write(p->l,out);
  if(p->r)write(p->r,out);
  out.write(p->bytes.data(),static_cast<std::streamsize>(p->bytes.size()));
  if(!out)throw std::runtime_error("canonical rope write");
 }
 Ptr build(unsigned a,unsigned b,const Atlas& atlas,unsigned threads,FactorWriter emit,Work& w)const{
  auto hit=cache.find({a,b});
  if(hit!=cache.end()){++w.hits;w.reused+=b-a-1;return hit->second;}
  Ptr e;
  if(b-a<=256){
   std::ostringstream out;auto ledger=canonicalLedger(a,b,atlas,1,out,emit);
   w.computed+=b-a-1;e=std::make_shared<Entry>(Entry{std::move(ledger),rope({}, {},out.str())});
  }else{
   unsigned m=a+(b-a)/2;Ptr l,r;
   if(threads>1&&b-a>=1024){
    auto f=std::async(std::launch::async,[&]{Work local;auto p=build(a,m,atlas,threads/2,emit,local);return std::make_pair(std::move(p),std::move(local));});
    r=build(m,b,atlas,threads-threads/2,emit,w);auto v=f.get();l=std::move(v.first);w.absorb(std::move(v.second));
   }else{l=build(a,m,atlas,1,emit,w);r=build(m,b,atlas,1,emit,w);}
   auto c=ledgerJoin(l->ledger.p,l->ledger.q,r->ledger.p,r->ledger.q);
   std::ostringstream out;emit(out,product(c.g,0,c.g.size()));++w.computed;
   e=std::make_shared<Entry>(Entry{{std::move(c.p),std::move(c.q)},rope(l->span,r->span,out.str())});
  }
  if(b-a>=256&&payload(e)<=budget)w.candidates.emplace_back(Key{a,b},e);
  return e;
 }
 Ptr request(unsigned n,const Atlas& atlas,unsigned threads,FactorWriter emit){
  if(!n||n>10000000u||!threads||threads>4||atlas.spf.size()<=6ull*n||!emit)
   throw std::invalid_argument("canonical trace cache bounds");
  if(codec&&codec!=emit)throw std::invalid_argument("canonical trace codec changed");
  codec=emit;
  Work w;auto root=build(0,n,atlas,threads,emit,w);
  if(w.computed+w.reused!=n-1)throw std::logic_error("canonical trace occurrence accounting");
  computed=w.computed;reused=w.reused;hits=w.hits;
  for(auto& c:w.candidates)cache.emplace(c.first,std::move(c.second));
  // Conservative recursive accounting double charges shared spans.
  // Largest exact canonical intervals first, deterministic ties.
  std::vector<Key> keys;for(const auto& c:cache)keys.push_back(c.first);
  std::sort(keys.begin(),keys.end(),[](Key a,Key b){auto x=a.second-a.first,y=b.second-b.first;return x!=y?x>y:a<b;});
  retained=0;for(auto k:keys){auto i=cache.find(k);auto size=payload(i->second);if(size>budget-retained){cache.erase(i);++evicted;}else retained+=size;}
  peak=std::max(peak,retained);return root;
 }
};
struct SharedPrefixSession {
 StableForest arithmetic;CanonicalTraceCache trace;
 size_t budget;
 explicit SharedPrefixSession(size_t bytes):arithmetic(bytes-bytes/4),trace(bytes/4),budget(bytes){}
 size_t retained()const{return arithmetic.stableBytes+(arithmetic.last.value?StableForest::payload(arithmetic.last):0)+trace.retained;}
 static bool sameLedger(const Factors& a,const Factors& b){
  return a.size()==b.size()&&std::equal(a.begin(),a.end(),b.begin(),[](auto x,auto y){return x.p==y.p&&x.e==y.e;});
 }
 void canonical(unsigned n,const StableForest::Entry& root,std::ostream& out,FactorWriter emit){
  if(!root.plan||root.plan->a!=0||root.plan->b!=n)throw std::logic_error("trace source address");
  auto t=trace.request(n,arithmetic.atlas,4,emit);
  if(!sameLedger(t->ledger.p,root.value->p)||!sameLedger(t->ledger.q,root.value->q))
   throw std::logic_error("canonical ledger mismatch");
  CanonicalTraceCache::write(t->span,out);
  if(retained()>budget)throw std::logic_error("shared retention allowance");
 }
};
} // namespace paper9_valuation
