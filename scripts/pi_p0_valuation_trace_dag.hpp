#pragma once
// Canonical midpoint cache over the COMP6o shared valuation kernel.
// Prior owner: paper9_gmp_native_certificate.cpp::PrefixDAG; unchanged gauge.
#include "pi_p0_valuation_midpoint.hpp"
#include <map>
#include <set>
#include <sstream>
#include <limits>
#include <tuple>
namespace paper9_valuation {
using Key=std::pair<unsigned,unsigned>;
using Writer=void(*)(std::ostream&,const Z&);
using Canonical=bool(*)(unsigned,unsigned,unsigned);
struct TraceDAG {
 struct Entry {Node value;std::string trace;};
 using Frontier=std::map<Key,Entry>;
 struct Work {
  Frontier next;uint64_t hits=0,reused=0,computed=0,reopened=0;
  void absorb(Work&& w){hits+=w.hits;reused+=w.reused;computed+=w.computed;reopened+=w.reopened;next.merge(w.next);if(!w.next.empty())throw std::logic_error("overlapping cache ownership");}
 };
 Frontier old,next;
 static constexpr size_t cap=4096;
 uint64_t hits=0,reusedMerges=0,computedMerges=0,retainedNodes=0,reopenedBytes=0;
 size_t peakEntries=0;
 // Stable retained payload, not a process RSS or transient allocation cap.
 size_t payloadBudget=64u*1024u*1024u, retainedPayload=0, peakRetainedPayload=0;
 uint64_t evictedEntries=0;
 Atlas residentAtlas{0};
 bool retainAtlas=true;
 uint64_t atlasNewSlots=0;
 double atlasMs=0;
 Writer writer;Canonical canonical;
 explicit TraceDAG(Writer w,Canonical c,size_t budget=64u*1024u*1024u,bool keepAtlas=true):payloadBudget(budget),retainAtlas(keepAtlas),writer(w),canonical(c){}
 static size_t payload(const Entry& e){
  // Logical used magnitude limbs, capacity of native sparse vectors and
  // trace string. Map allocator overhead/GMP spare capacity are not known.
  return sizeof(Key)+sizeof(Entry)+
   sizeof(mp_limb_t)*(mpz_size(e.value.x.p.get_mpz_t())+mpz_size(e.value.x.q.get_mpz_t())+mpz_size(e.value.x.t.get_mpz_t()))+
   sizeof(Factor)*(e.value.p.capacity()+e.value.q.capacity())+e.trace.capacity();
 }
 static size_t payload(const Frontier& f){size_t n=0;for(const auto& e:f)n+=payload(e.second);return n;}
 void trim(Frontier& f,size_t limit){
  // Prefer large source subtrees, stable tie order by exact interval.
  std::vector<Key> keys;for(const auto& e:f)keys.push_back(e.first);
  std::sort(keys.begin(),keys.end(),[](Key a,Key b){auto wa=a.second-a.first,wb=b.second-b.first;return wa!=wb?wa>wb:a<b;});
  size_t used=0;for(const auto& k:keys){auto it=f.find(k);auto n=payload(it->second);if(n>limit-used){f.erase(it);++evictedEntries;}else used+=n;}
 }
 void boundFrontiers(){
  trim(next,payloadBudget);auto n=payload(next);trim(old,payloadBudget-n);
  retainedPayload=n+payload(old);peakRetainedPayload=std::max(peakRetainedPayload,retainedPayload);
 }
 void select(unsigned a,unsigned b,unsigned root,std::set<Key>& selected)const{
  if(b-a<4||selected.size()>=cap)return;
  if(canonical(root,a,b)){selected.emplace(a,b);return;}
  unsigned m=a+(b-a)/2;select(a,m,root,selected);select(m,b,root,selected);
 }
 static void append(std::ostream& out,const std::string& bytes){out.write(bytes.data(),static_cast<std::streamsize>(bytes.size()));if(!out)throw std::runtime_error("trace write failed");}
 Node evaluate(unsigned a,unsigned b,const Atlas& atlas,unsigned threads,const std::set<Key>& selected,std::ostream& out,Work& w)const{
  if(b-a==1)return leaf(a,&atlas);
  auto hit=old.find({a,b});
  if(hit!=old.end()){append(out,hit->second.trace);++w.hits;w.reused+=b-a-1;w.reopened+=hit->second.trace.size();return hit->second.value;}
  unsigned m=a+(b-a)/2;Node l,r;
  if(threads>1&&b-a>=1024){
   auto task=std::async(std::launch::async,[&]{std::ostringstream o(std::ios::binary);Work v;auto n=walk(a,m,atlas,threads/2,selected,o,v);return std::make_tuple(std::move(n),o.str(),std::move(v));});
   std::ostringstream right(std::ios::binary);r=walk(m,b,atlas,threads-threads/2,selected,right,w);
   auto result=task.get();l=std::move(std::get<0>(result));append(out,std::get<1>(result));append(out,right.str());w.absorb(std::move(std::get<2>(result)));
  }else{l=walk(a,m,atlas,1,selected,out,w);r=walk(m,b,atlas,1,selected,out,w);}
  Z g;auto n=valuationJoin(std::move(l),std::move(r),&g);writer(out,g);++w.computed;return n;
 }
 Node walk(unsigned a,unsigned b,const Atlas& atlas,unsigned threads,const std::set<Key>& selected,std::ostream& out,Work& w)const{
  if(!selected.count({a,b}))return evaluate(a,b,atlas,threads,selected,out,w);
  std::ostringstream local(std::ios::binary);auto n=evaluate(a,b,atlas,threads,selected,local,w);auto bytes=local.str();append(out,bytes);
  if(!w.next.emplace(Key{a,b},Entry{n,std::move(bytes)}).second)throw std::logic_error("duplicate cache owner");
  return n;
 }
 Triple run(unsigned n,unsigned nextRoot,std::ostream& out,unsigned threads=4){
  if(!n||n>10000000u||!threads||threads>4)throw std::invalid_argument("valuation trace bounds");
  std::set<Key> selected;if(nextRoot)select(0,n,nextRoot,selected);
  Atlas scratch(0);auto& atlas=retainAtlas?residentAtlas:scratch;
  const auto before=atlas.spf.size();auto atlasStart=Clock::now();atlas.extend(6*n);atlasMs+=elapsed(atlasStart);atlasNewSlots+=atlas.spf.size()-before;
  Work w;auto result=walk(0,n,atlas,threads,selected,out,w);
  if(w.reused+w.computed!=n-1||w.next.size()>cap)throw std::logic_error("valuation trace accounting");
  hits+=w.hits;reusedMerges+=w.reused;computedMerges+=w.computed;reopenedBytes+=w.reopened;retainedNodes+=w.next.size();peakEntries=std::max(peakEntries,old.size()+w.next.size());next=std::move(w.next);boundFrontiers();return std::move(result.x);
 }
 void retry(){old=std::move(next);next.clear();retainedPayload=payload(old);}
};
} // namespace paper9_valuation
