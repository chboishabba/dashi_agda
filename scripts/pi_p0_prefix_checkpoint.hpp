#pragma once
// Bounded, untrusted checkpoint for the actual latest StableForest root.
// Independent original GCD root before installing; default restores
// the parsed association's ledger without a second signed P/Q/T walk.
// Full replay remains a referee. No hash trust or cold speed claim.
#include "pi_p0_stable_prefix_forest.hpp"
#include <fstream>
namespace paper9_valuation {
struct PrefixCheckpoint {
 static constexpr const char* schema="P9FOREST1 Chudnovsky-A13591409-B545140134-C640320cube cross-gcd-all tile256 P9GCD1";
 static constexpr unsigned maxDepth=128, maxCutoff=10000000, defaultReplayLimit=1000000;
 static void require(bool ok,const char* msg){if(!ok)throw std::runtime_error(msg);}
 static void u32(std::ostream& o,uint32_t v){for(int i=3;i>=0;--i)o.put(char((v>>(8*i))&255));}
 static uint32_t u32(std::istream& in){uint32_t v=0;for(unsigned i=0;i<4;++i){int c=in.get();require(c!=EOF,"truncated checkpoint");v=(v<<8)|unsigned(c);}return v;}
 static void blob(std::ostream& out,const std::string& b){require(b.size()<=UINT32_MAX,"checkpoint field too large");u32(out,b.size());out.write(b.data(),b.size());}
 static std::string blob(std::istream& in,size_t cap){auto n=u32(in);require(n<=cap,"checkpoint field bound");std::string b(n,'\0');in.read(b.data(),n);require(bool(in),"truncated checkpoint field");return b;}
 static void integer(std::ostream& o,const Z& z){blob(o,z.get_str(16));}
 static Z integer(std::istream& in,size_t cap){auto s=blob(in,cap);Z z;require(!s.empty()&&mpz_set_str(z.get_mpz_t(),s.c_str(),16)==0&&z.get_str(16)==s,"noncanonical integer");return z;}
 static void plan(std::ostream& o,const StableForest::PlanPtr& p,unsigned depth=0){
  require(p&&depth<=maxDepth&&p->a<p->b&&p->b<=maxCutoff,"checkpoint plan bound");
  u32(o,p->a);u32(o,p->b);require(bool(p->l)==bool(p->r),"checkpoint children");
  o.put(p->l?1:0);
  if(p->l){require(p->l->a==p->a&&p->l->b==p->r->a&&p->r->b==p->b,"checkpoint plan incidence");plan(o,p->l,depth+1);plan(o,p->r,depth+1);}
  else require(p->b-p->a<=StableForest::tile,"checkpoint tile");
 }
 static StableForest::PlanPtr plan(std::istream& in,unsigned a,unsigned b,size_t& nodes,size_t maxNodes,unsigned depth=0){
  require(depth<=maxDepth&&nodes<maxNodes&&a<b,"checkpoint plan limit");++nodes;
  require(u32(in)==a&&u32(in)==b,"checkpoint source address");
  int tag=in.get();require(tag==0||tag==1,"checkpoint plan tag");
  if(!tag){require(b-a<=StableForest::tile,"checkpoint tile");return std::make_shared<StableForest::Plan>(StableForest::Plan{a,b,{},{}});}
  // Child address is encoded directly, rewind only the fixed 8-byte prefix.
  auto pos=in.tellg();require(pos!=std::streampos(-1),"checkpoint seek");
  auto la=u32(in),m=u32(in);require(la==a&&a<m&&m<b,"checkpoint split");
  in.seekg(pos);require(bool(in),"checkpoint seek");
  auto l=plan(in,a,m,nodes,maxNodes,depth+1),r=plan(in,m,b,nodes,maxNodes,depth+1);
  return std::make_shared<StableForest::Plan>(StableForest::Plan{a,b,l,r});
 }
 static bool same(const Triple& a,const Triple& b){return a.p==b.p&&a.q==b.q&&a.t==b.t;}
 static void writeLegacy(std::ostream& out,const StableForest& f){
  require(f.last.value&&f.lastN&&f.last.plan->a==0&&f.last.plan->b==f.lastN,"no retained prefix");
  require(StableForest::payload(f.last)<=f.budget,"checkpoint budget");
  blob(out,schema);u32(out,f.lastN);plan(out,f.last.plan);
  integer(out,f.last.value->x.p);integer(out,f.last.value->x.q);integer(out,f.last.value->x.t);
  require(bool(out),"checkpoint write");
 }
 // V2 persists the full retained arithmetic forest, including the last
 // root's actual association. Factors are derived, never deserialized.
 static constexpr const char* forestSchema="P9FOREST2 Chudnovsky-A13591409-B545140134-C640320cube cross-gcd-all tile256 P9GCD1";
 struct RestoreStats {uint64_t freshJoins=0,reusedJoins=0,entries=0;};
 static bool canWrite(const StableForest& f,unsigned limit=defaultReplayLimit){
  if(!f.last.value||!f.lastN||f.lastN>limit)return false;
  for(const auto& v:f.cache)if(v.first.second>limit)return false;
  return true;
 }
 static void writeEntry(std::ostream& out,StableForest::Key k,const StableForest::Entry& e){
  require(e.value&&e.plan&&e.plan->a==k.first&&e.plan->b==k.second,"checkpoint entry incidence");
  u32(out,k.first);u32(out,k.second);plan(out,e.plan);
  integer(out,e.value->x.p);integer(out,e.value->x.q);integer(out,e.value->x.t);
 }
 static void write(std::ostream& out,const StableForest& f){
  require(canWrite(f),"checkpoint retained cutoff");
  require(f.cache.size()<=UINT32_MAX,"checkpoint entry count");
  size_t remaining=f.budget;
  auto charge=[&](const StableForest::Entry& e){auto cost=StableForest::payload(e);
   require(cost<=remaining,"checkpoint aggregate payload");remaining-=cost;};
  charge(f.last);for(const auto& v:f.cache)charge(v.second);
  blob(out,forestSchema);u32(out,f.lastN);u32(out,static_cast<uint32_t>(f.cache.size()));
  // Canonical order: shorter aligned intervals before their ancestors.
  std::vector<StableForest::Key> keys;for(const auto& v:f.cache)keys.push_back(v.first);
  std::sort(keys.begin(),keys.end(),[](auto a,auto b){auto x=a.second-a.first,y=b.second-b.first;return x!=y?x<y:a<b;});
  for(auto k:keys)writeEntry(out,k,f.cache.at(k));
  writeEntry(out,{0,f.lastN},f.last);require(bool(out),"checkpoint write");
 }
 // Exact independent GMP GCD arithmetic on a stable-address partition.
 // The ONLY terminals supplied by the snapshot are entries already
 // checked against literal source in this restoration transaction.
 // Nonretained intermediates are released as recursion unwinds.
 static Node sourceRange(unsigned a,unsigned b,const StableForest& checked,RestoreStats& stats){
  auto hit=checked.cache.find({a,b});
  if(hit!=checked.cache.end()){stats.reusedJoins+=b-a-1;return *hit->second.value;}
  if(b-a<=StableForest::tile){
   stats.freshJoins+=b-a-1;
   auto ledger=checked.ledgerRange(a,b);
   return {split(a,b,2),std::move(ledger.p),std::move(ledger.q)};
  }
  auto m=StableForest::boundary(a,b);
  auto l=sourceRange(a,m,checked,stats),r=sourceRange(m,b,checked,stats);
  auto cut=ledgerJoin(std::move(l.p),l.q,r.p,std::move(r.q));
  Z g;mpz_gcd(g.get_mpz_t(),l.x.p.get_mpz_t(),r.x.q.get_mpz_t());
  divide(l.x.p,g);divide(r.x.q,g);++stats.freshJoins;
  return {merge(std::move(l.x),std::move(r.x)),std::move(cut.p),std::move(cut.q)};
 }
 enum class ReplayMode { rootAndLedger, fullTree };
 static void restoreForest(std::istream& in,StableForest& dest,size_t encodedBytes,
                           unsigned replayLimit,ReplayMode mode,RestoreStats* result){
  const unsigned n=u32(in),count=u32(in);
  require(n&&n<=maxCutoff&&n<=replayLimit,"checkpoint cutoff/replay allowance");
  require(count<=dest.budget/sizeof(StableForest::Entry)&&count<=encodedBytes/20,"checkpoint entry count");
  StableForest staging(dest.budget,dest.retentionPolicy);RestoreStats stats;
  size_t remaining=dest.budget;StableForest::Key previous{};bool havePrevious=false;
  auto read=[&](bool last)->StableForest::Entry{
   auto a=u32(in),b=u32(in);StableForest::Key key{a,b};
   require(a<b&&b<=maxCutoff&&b<=replayLimit,"checkpoint interval bound");
   if(last)require(a==0&&b==n,"checkpoint last interval");
   else{
    require(b-a>=StableForest::tile&&StableForest::aligned(a,b),"checkpoint cache alignment");
    if(havePrevious){auto x=previous.second-previous.first,y=b-a;
     require(x<y||(x==y&&previous<key),"checkpoint entry order/duplicate");}
    previous=key;havePrevious=true;
   }
   size_t nodes=0;auto p=plan(in,a,b,nodes,remaining/sizeof(StableForest::Plan));
   Triple supplied{integer(in,encodedBytes),integer(in,encodedBytes),integer(in,encodedBytes)};
   staging.atlas.extend(6*b);
   const auto before=stats.freshJoins+stats.reusedJoins;
   auto value=sourceRange(a,b,staging,stats);
   require(stats.freshJoins+stats.reusedJoins-before==b-a-1,"checkpoint source accounting");
   require(same(value.x,supplied),"checkpoint poisoned retained interval");
   Z absP=value.x.p;if(absP<0)absP=-absP;
   require(product(value.p,0,value.p.size())==absP&&
           product(value.q,0,value.q.size())==value.x.q,"checkpoint retained ledger");
   if(mode==ReplayMode::fullTree){
    auto full=staging.reopen(p);
    require(same(full.x,value.x),"checkpoint association replay");
    auto equal=[](const Factors& l,const Factors& r){return l.size()==r.size()&&
     std::equal(l.begin(),l.end(),r.begin(),[](auto x,auto y){return x.p==y.p&&x.e==y.e;});};
    require(equal(full.p,value.p)&&equal(full.q,value.q),"checkpoint association ledger");
   }
   StableForest::Entry e{std::make_shared<Node>(std::move(value)),p,nodes*sizeof(StableForest::Plan)};
   const auto cost=StableForest::payload(e);require(cost<=remaining,"checkpoint aggregate retained allowance");
   remaining-=cost;++stats.entries;
   if(!last){require(staging.cache.emplace(key,e).second,"checkpoint duplicate interval");staging.stableBytes+=cost;}
   return e;
  };
  for(unsigned i=0;i<count;++i)read(false);
  staging.last=read(true);staging.lastN=n;
  require(in.peek()==EOF&&!in.bad(),"checkpoint trailing bytes");
  staging.peakStableBytes=dest.budget-remaining;
  dest=std::move(staging);if(result)*result=stats;
 }
 static void restore(std::istream& in,StableForest& dest,size_t encodedBytes,unsigned replayLimit=defaultReplayLimit,
                     ReplayMode mode=ReplayMode::rootAndLedger,RestoreStats* result=nullptr){
  require(!dest.last.value&&dest.cache.empty(),"restore into nonempty forest");
  // Encoded hex may use two bytes per GMP byte; allowance is deliberately
  // conservative and independent of process RSS. No oversized allocations.
  require(dest.budget>0&&dest.budget<=SIZE_MAX/4&&encodedBytes<=4*dest.budget,"checkpoint byte allowance");
  auto version=blob(in,256);
  if(version==forestSchema){restoreForest(in,dest,encodedBytes,replayLimit,mode,result);return;}
  require(version==schema,"checkpoint source/version/codec");
  unsigned n=u32(in);require(n&&n<=maxCutoff&&n<=replayLimit,"checkpoint cutoff/replay allowance");
  size_t nodes=0;auto p=plan(in,0,n,nodes,dest.budget/sizeof(StableForest::Plan));
  Triple supplied{integer(in,encodedBytes),integer(in,encodedBytes),integer(in,encodedBytes)};
  require(in.peek()==EOF&&!in.bad(),"checkpoint trailing bytes");
  StableForest staging(dest.budget,dest.retentionPolicy);staging.atlas.extend(6*n);
  // Literal midpoint source binds all signed coordinates. Plan parsing
  // binds ordered leaves; Paper9StablePrefixTreeExact supplies the
  // association theorem (kernel acceptance remains pending).
  require(same(split(0,n,2),supplied),"checkpoint independent source replay");
  Node rebuilt;
  if(mode==ReplayMode::fullTree){
   rebuilt=staging.reopen(p);
   require(same(rebuilt.x,supplied),"checkpoint poisoned root");
  }else{
   auto ledger=staging.reopenLedger(p);
   Z absoluteP=supplied.p;if(absoluteP<0)absoluteP=-absoluteP;
   require(product(ledger.p,0,ledger.p.size())==absoluteP&&
           product(ledger.q,0,ledger.q.size())==supplied.q,
           "checkpoint factor ledger mismatch");
   rebuilt={std::move(supplied),std::move(ledger.p),std::move(ledger.q)};
  }
  StableForest::Entry e{std::make_shared<Node>(std::move(rebuilt)),p,nodes*sizeof(StableForest::Plan)};
  auto cost=StableForest::payload(e);require(cost<=dest.budget,"checkpoint retained allowance");
  staging.last=std::move(e);staging.lastN=n;staging.peakStableBytes=cost;
  dest=std::move(staging);if(result)*result=RestoreStats{n-1,0,1};
 }
};
} // namespace paper9_valuation
