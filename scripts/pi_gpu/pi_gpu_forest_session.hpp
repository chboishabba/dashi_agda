#pragma once
// Persistent source-specific arithmetic + source-independent GPU atlas.
// Include after pi_gpu_source_tree and selected backend. The CPU tile
// owner is explicit; all missing upper joins use the checked device path.
#include "../pi_p0_checked_batch_join.hpp"
#include "../pi_p0_canonical_trace_cache.hpp"
namespace paper9_gpu_tree {
template<class Backend>
struct ForestSession {
 Host& host;Backend& backend;const char* valuation;
 ResidentValuation valuationPool;
 P9::SharedPrefixSession geometry;
 P9::StableForest::Entry current{};
 size_t upperJoins=0,valuationSubmissions=0,requests=0;
 uint64_t reused=0;
 bool append=true;
 GPUAdmission admission;
 ForestSession(Host& h,Backend& b,const char* v,size_t budget,GPUAdmission policy=GPUAdmission::exhaustive):
  host(h),backend(b),valuation(v),valuationPool(h,v),geometry(budget),admission(policy){}
 P9::StableForest::Entry request(unsigned n){
  auto e=geometry.arithmetic.requestBatched(n,append,Backend::batchCap/4,[&](const auto& in){
   std::vector<std::pair<const P9::Node*,const P9::Node*>> children;
   for(const auto& xy:in)children.emplace_back(xy.first.get(),xy.second.get());
   auto cuts=batchDeviceCuts(host,valuation,children,valuationSubmissions,[&](const Words& w){return valuationPool.run(w);});
   auto result=P9::checkedJoinBatch(in,std::move(cuts),[&](const auto& words){return backend.run(words);},admission==GPUAdmission::exhaustive);
   upperJoins+=in.size();return std::move(result.nodes);
  });
  current=e;++requests;reused+=geometry.arithmetic.stats.reused;
  return e;
 }
 void trace(unsigned n,std::ostream& out){
  out.write("P9GCD1\n",7);paper9_receipt::writeU32(out,n);
  geometry.canonical(n,current,out,paper9_receipt::writeFactor);
 }
 void certify(unsigned digits,const char* receipt=nullptr,const char* factors=nullptr,unsigned cap=4096){
  certifySource([&](unsigned n){return request(n).value->x;},
   [&](unsigned n,std::ostream& out){trace(n,out);},digits,receipt,factors,cap,admission);
 }
};
}
