// Exact native test of the same missing-frontier adapter used by Vulkan.
// CPU NTT is a semantic referee, not device execution or a speed claim.
#define PAPER9_TRACE_DAG_NO_MAIN
#include "check_pi_valuation_trace_dag.cpp"
#undef PAPER9_TRACE_DAG_NO_MAIN
#define main paper9_integer_model_main
#include "pi_gpu/check_pi_gpu_integer_fibres.cpp"
#undef main
#include "pi_gpu/pi_gpu_ntt_exact.hpp"
#include "pi_p0_checked_batch_join.hpp"
#include "pi_p0_canonical_trace_cache.hpp"
namespace PV=paper9_valuation;
static bool samePlan(const PV::StableForest::PlanPtr& a,const PV::StableForest::PlanPtr& b){
 if(!a||!b)return !a&&!b;
 return a->a==b->a&&a->b==b->b&&samePlan(a->l,b->l)&&samePlan(a->r,b->r);
}
int main(){try{
 uint64_t roots=0,traces=0,reused=0,products=0,batches=0,upper=0,refused=0;
 for(size_t budget:{size_t(0),size_t(65536),size_t(16*1024*1024)})for(bool append:{false,true}){
  PV::SharedPrefixSession session(budget);PV::StableForest recursive(session.arithmetic.budget);
  std::vector<unsigned> depths{513,1024,1089,1089,1025,2049,4097};
  for(unsigned n:depths){
   auto& forest=session.arithmetic;
   auto batch=[&](const std::vector<PV::StableForest::JoinOperands>& input){
    ++batches;upper+=input.size();
    auto r=PV::checkedJoinBatch(input,PV::hostCuts(input),[&](const std::vector<PV::WordProduct>& words){
     std::vector<PV::WordVector> out;
     for(const auto& xy:words){out.push_back(paper9_ntt::product(xy.first,xy.second));++products;}
     return out;
    });return std::move(r.nodes);
   };
   auto old=recursive.request(n,append,1);auto now=forest.requestBatched(n,append,4,batch);
   std::ostringstream out,ref;auto exact=reference(0,n,ref);
   check(same(now.value->x,exact)&&same(now.value->x,old.value->x)&&samePlan(now.plan,old.plan),"root or association");
   check(forest.stats.joins==recursive.stats.joins&&forest.stats.reused==recursive.stats.reused&&forest.stats.leaves==recursive.stats.leaves,"occurrence accounting");
   check(forest.stats.operandBits==recursive.stats.operandBits,"operand bits");
   check(same(now.value->x,forest.reopen(now.plan).x),"actual plan reopen");
   session.canonical(n,now,out,factorBytes);check(out.str()==ref.str()&&session.retained()<=budget,"canonical trace or budget");
   ++roots;++traces;reused+=forest.stats.reused;
  }
 }
 // A failed upper frontier must not install its candidate history.
 PV::StableForest f(16*1024*1024);auto original=f.request(513,true,1);
 auto prior=f.cache;auto last=f.last;auto bytes=f.stableBytes;
 auto reject=[&](auto mul){
  bool fail=false;try{(void)f.requestBatched(4097,true,4,[&](const auto& input){
   return PV::checkedJoinBatch(input,PV::hostCuts(input),mul).nodes;
  });}catch(const std::logic_error&){fail=true;}
  check(fail&&f.lastN==513&&f.last.value==last.value&&f.stableBytes==bytes&&f.cache.size()==prior.size(),"failure committed history");
  for(auto& kv:prior)check(f.cache.at(kv.first).value==kv.second.value,"changed retained interval");
  ++refused;
 };
 reject([](const auto&){return std::vector<PV::WordVector>{};});
 reject([](const auto& words){return std::vector<PV::WordVector>(words.size(),PV::WordVector{0});});
 auto repeat=f.requestBatched(513,true,4,[](const auto&)->std::vector<PV::Node>{throw std::logic_error("repeat dispatched");});
 check(repeat.value==original.value&&f.stats.reused==512,"repeat not free");
 check(products==4*upper,"product incidence");
 std::cout<<"FRONTIER_PASS roots="<<roots<<" traces="<<traces<<" reused="<<reused<<" upper_joins="<<upper<<" products="<<products<<" batches="<<batches<<" refusals="<<refused<<"\n";
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
