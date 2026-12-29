#pragma once
// Explicit independently owned queue lanes. Distinct VkQueue handles,
// buffers, allocations, descriptors, commands, fences and atlas copies.
// No promised physical overlap: hardware scheduling is measured later.
// The existing ResidentNTT is the only arithmetic backend.
#include "pi_gpu_ntt_resident.hpp"
#include <future>
#include <memory>
struct ResidentNTTGroups {
 using Operand=ResidentNTT::Operand;
 static constexpr size_t batchCap=ResidentNTT::batchCap;
 std::vector<std::unique_ptr<ResidentNTT>> lanes;
 U cap;
 bool blocked=false,fusedStages=false;
 GPUAdmission admission=GPUAdmission::exhaustive;
 size_t waves=0,activeGroups=0,blockedPartials=0,blockedBatches=0;
 explicit ResidentNTTGroups(Host& h,U capacity,const std::array<const char*,3>& spv,unsigned count):cap(capacity){
  need(count>=1&&count<=4&&count<=h.computeQueues.size());
  for(unsigned i=0;i<count;++i)lanes.emplace_back(std::make_unique<ResidentNTT>(h,cap,spv,i));
 }
 void enableDeviceCRT(const std::array<const char*,5>& spv){
  for(auto& l:lanes)l->enableDeviceCRT(spv);
 }
 void enableHierarchicalCarry(const std::array<const char*,2>& spv){
  for(auto& l:lanes)l->enableHierarchicalCarry(spv);
 }
 void enableFusedCarry(const char* spv){for(auto& l:lanes)l->enableFusedCarry(spv);}
 size_t fusedCarryProducts()const{size_t n=0;for(const auto& l:lanes)n+=l->fusedCarryProducts;return n;}
 // All shapes admitted before starting the first lane. Preserve original
 // output slots even when lane completion order differs.
 std::vector<Words> runBounded(const std::vector<Operand>& in){
  using namespace paper9_ntt;
  need(!in.empty()&&in.size()<=batchCap);
  std::vector<Shape> shapes;
  for(const auto& xy:in){auto s=shape(xy.first,xy.second);need(s.n<=cap);shapes.push_back(s);}
  std::vector<std::vector<size_t>> slots(lanes.size());
  std::vector<uint64_t> costs(lanes.size(),0);
  // Greedy assignment by transform work; deterministic lowest-index ties.
  // Distinct products may execute in parallel, never distinct pieces of
  // the same transform or the same mutable staging region.
  for(size_t i=0;i<in.size();++i){
   auto j=size_t(std::min_element(costs.begin(),costs.end())-costs.begin());
   slots[j].push_back(i);unsigned levels=0;for(U n=shapes[i].n;n>1;n>>=1)++levels;
   costs[j]+=uint64_t(shapes[i].n)*levels;
  }
  std::vector<std::vector<Operand>> batches(lanes.size());
  for(size_t j=0;j<lanes.size();++j)for(size_t i:slots[j])batches[j].push_back(in[i]);
  std::vector<std::future<std::vector<Words>>> futures(lanes.size());
  size_t active=0;
  for(size_t j=0;j<lanes.size();++j)if(!batches[j].empty()){
   lanes[j]->admission=admission;lanes[j]->fusedStages=fusedStages;
   futures[j]=std::async(std::launch::async,[&,j]{return lanes[j]->runBounded(batches[j]);});
   ++active;
  }
  std::vector<Words> out(in.size());
  // Future destruction joins outstanding workers on any exception.
  for(size_t j=0;j<lanes.size();++j)if(futures[j].valid()){
   auto result=futures[j].get();need(result.size()==slots[j].size());
   for(size_t k=0;k<result.size();++k)out[slots[j][k]]=std::move(result[k]);
  }
  ++waves;activeGroups+=active;return out;
 }
 std::vector<Words> run(const std::vector<Operand>& in){
  if(!blocked)return runBounded(in);
  bool split=false;
  for(const auto& xy:in){
   need(!xy.first.empty()&&!xy.second.empty());
   if(xy.first.size()>cap/2||xy.second.size()>cap/2||xy.first.size()+xy.second.size()>cap/2)split=true;
  }
  if(!split)return runBounded(in);
  paper9_ntt::BlockStats stats;
  auto out=paper9_ntt::blockedProducts(in,cap,batchCap,
   [&](const auto& batch){return runBounded(batch);},stats);
  if(admission==GPUAdmission::exhaustive)
   for(size_t i=0;i<in.size();++i)
    need(readWords(out[i].data(),out[i].size())==
         readWords(in[i].first.data(),in[i].first.size())*readWords(in[i].second.data(),in[i].second.size()));
  blockedPartials+=stats.partials;blockedBatches+=stats.batches;return out;
 }
 size_t fusedDispatches()const{size_t n=0;for(const auto& l:lanes)n+=l->fusedDispatches;return n;}
 size_t submissions()const{size_t n=0;for(const auto& l:lanes)n+=l->gpu.submissions;return n;}
 size_t deviceCRTProducts()const{size_t n=0;for(const auto& l:lanes)n+=l->deviceCRTProducts;return n;}
 size_t carryPrefixDispatches()const{size_t n=0;for(const auto& l:lanes)n+=l->carryPrefixDispatches;return n;}
 size_t storageBytes()const{size_t n=0;for(const auto& l:lanes)n+=l->storageBytes;return n;}
};
