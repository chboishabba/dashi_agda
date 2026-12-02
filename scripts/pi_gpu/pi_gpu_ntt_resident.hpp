#pragma once
// Full device NTT on the existing pooled Vulkan storage/pipeline owner.
// Two exact prime lanes are evaluated serially, one submission per lane.
// Host Montgomery encoding, twiddle tables and exact CRT/carry are explicit
// costs. No software fallback or correctness promotion from timing.
#include "pi_gpu_ntt_exact.hpp"
struct ResidentNTT {
 using Pool=ResidentProducts;
 using Operand=Pool::Operand;
 static constexpr size_t batchCap=Pool::batchCap;
 Pool gpu;
 U cap;
 size_t products=0,transforms=0,dispatches=0,storageBytes=0;
 double atlasSetupMs=0,encodeMs=0,transferSubmitMs=0,crtMs=0;
 explicit ResidentNTT(Host& h,U capacity,const std::array<const char*,3>& spv):gpu(h),cap(capacity){
  using namespace paper9_ntt;
  need(cap>=4&&cap<=maxN&&(cap&(cap-1))==0);
  checkPrime(p0);checkPrime(p1);
  const auto& lim=h.props.limits;
  need(lim.maxComputeWorkGroupSize[0]>=64&&lim.maxComputeWorkGroupInvocations>=64&&lim.maxComputeWorkGroupCount[0]>=(cap+63)/64&&lim.maxPushConstantsSize>=20&&lim.maxPerStageDescriptorStorageBuffers>=2&&lim.maxDescriptorSetStorageBuffers>=2);
  // A and B are in-place transform fibres; Partial is only a twiddle
  // atlas, not the quadratic schoolbook partial matrix.
  gpu.buffer(Pool::A,cap);gpu.buffer(Pool::Boperand,cap);gpu.buffer(Pool::Partial,size_t(4)*cap);
  gpu.buffer(Pool::Upload,size_t(4)*cap,true);gpu.buffer(Pool::Download,cap,true);
  for(auto& b:gpu.b)storageBytes+=b.bytes;
  auto d=h.device;
  VkDescriptorPoolSize ps{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,8};
  VkDescriptorPoolCreateInfo dp{VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO};dp.maxSets=5;dp.poolSizeCount=1;dp.pPoolSizes=&ps;
  vkcheck(vkCreateDescriptorPool(d,&dp,nullptr,&gpu.pool),"NTT descriptor pool");
  gpu.pipeline(0,spv[0],{Pool::A},2);
  gpu.pipeline(1,spv[0],{Pool::Boperand},2);
  gpu.pipeline(2,spv[1],{Pool::A,Pool::Partial},5);
  gpu.pipeline(3,spv[1],{Pool::Boperand,Pool::Partial},5);
  gpu.pipeline(4,spv[2],{Pool::A,Pool::Boperand},5);
  VkCommandPoolCreateInfo pci{VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO};pci.queueFamilyIndex=h.family;pci.flags=VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT;
  vkcheck(vkCreateCommandPool(d,&pci,nullptr,&gpu.commands),"NTT commands");
  VkCommandBufferAllocateInfo ca{VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO};ca.commandPool=gpu.commands;ca.level=VK_COMMAND_BUFFER_LEVEL_PRIMARY;ca.commandBufferCount=1;
  vkcheck(vkAllocateCommandBuffers(d,&ca,&gpu.cb),"NTT command buffer");
  VkFenceCreateInfo fi{VK_STRUCTURE_TYPE_FENCE_CREATE_INFO};vkcheck(vkCreateFence(d,&fi,nullptr,&gpu.fence),"NTT fence");installAtlas();
 }
 // Immutable atlas is initialized once, before any product request.
 void installAtlas(){
  auto start=std::chrono::steady_clock::now();auto table=paper9_ntt::twiddleAtlas(cap);
  auto d=gpu.h.device;void* mapped=nullptr;
  vkcheck(vkMapMemory(d,gpu.b[Pool::Upload].m,0,table.size()*4,0,&mapped),"NTT atlas map");
  std::memcpy(mapped,table.data(),table.size()*4);vkUnmapMemory(d,gpu.b[Pool::Upload].m);
  vkcheck(vkResetFences(d,1,&gpu.fence),"NTT atlas fence reset");
  VkCommandBufferBeginInfo bi{VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};bi.flags=VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;vkcheck(vkBeginCommandBuffer(gpu.cb,&bi),"NTT atlas begin");
  gpu.barrier(VK_PIPELINE_STAGE_HOST_BIT,VK_PIPELINE_STAGE_TRANSFER_BIT,VK_ACCESS_HOST_WRITE_BIT,VK_ACCESS_TRANSFER_READ_BIT);
  gpu.copy(Pool::Upload,Pool::Partial,0,0,table.size());gpu.between();
  vkcheck(vkEndCommandBuffer(gpu.cb),"NTT atlas end");
  VkSubmitInfo si{VK_STRUCTURE_TYPE_SUBMIT_INFO};si.commandBufferCount=1;si.pCommandBuffers=&gpu.cb;
  vkcheck(vkQueueSubmit(gpu.h.queue,1,&si,gpu.fence),"NTT atlas submit");++gpu.submissions;
  if(vkWaitForFences(d,1,&gpu.fence,VK_TRUE,30000000000ULL)!=VK_SUCCESS){std::cerr<<"NTT atlas fence failure\n";std::_Exit(3);}
  atlasSetupMs=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count();
 }
 Words residue(const Words& a,const Words& b,U n,U p){
  using namespace paper9_ntt;
  need(n>=4&&n<=cap&&(n&(n-1))==0&&2*a.size()<=n&&2*b.size()<=n&&(p==p0||p==p1));
  auto start=std::chrono::steady_clock::now();Montgomery m(p);
  auto d=gpu.h.device;void* mapped=nullptr;
  // Only the two encoded operands are uploaded per prime lane.
  Words upload(size_t(2)*n);
  for(size_t i=0;i<a.size();++i){upload[2*i]=m.encode(a[i]&65535u);upload[2*i+1]=m.encode(a[i]>>16);}
  for(size_t i=0;i<b.size();++i){upload[n+2*i]=m.encode(b[i]&65535u);upload[n+2*i+1]=m.encode(b[i]>>16);}
  encodeMs+=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count();
  start=std::chrono::steady_clock::now();
  vkcheck(vkMapMemory(d,gpu.b[Pool::Upload].m,0,upload.size()*4,0,&mapped),"NTT upload");
  std::memcpy(mapped,upload.data(),upload.size()*4);vkUnmapMemory(d,gpu.b[Pool::Upload].m);
  vkcheck(vkResetFences(d,1,&gpu.fence),"NTT fence reset");vkcheck(vkResetCommandBuffer(gpu.cb,0),"NTT reset");
  VkCommandBufferBeginInfo bi{VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};bi.flags=VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;vkcheck(vkBeginCommandBuffer(gpu.cb,&bi),"NTT begin");
  gpu.barrier(VK_PIPELINE_STAGE_HOST_BIT,VK_PIPELINE_STAGE_TRANSFER_BIT,VK_ACCESS_HOST_WRITE_BIT,VK_ACCESS_TRANSFER_READ_BIT);
  gpu.copy(Pool::Upload,Pool::A,0,0,n);gpu.copy(Pool::Upload,Pool::Boperand,n,0,n);gpu.between();
  U bits=0;for(U v=n;v>1;v>>=1)++bits;
  auto dispatch=[&](size_t idx,std::initializer_list<U> pc,U gx){gpu.dispatch(idx,pc,gx);++dispatches;};
  dispatch(0,{n,bits},(n+63)/64);dispatch(1,{n,bits},(n+63)/64);
  for(U half=1;half<n;half*=2){
   U base=twiddleBase(cap,p,false,half);
   dispatch(2,{n,half,p,m.negativeInverse,base},(n/2+63)/64);dispatch(3,{n,half,p,m.negativeInverse,base},(n/2+63)/64);
  }
  dispatch(4,{n,p,m.negativeInverse,0,0},(n+63)/64);
  dispatch(0,{n,bits},(n+63)/64);
  for(U half=1;half<n;half*=2){
   U base=twiddleBase(cap,p,true,half);
   dispatch(2,{n,half,p,m.negativeInverse,base},(n/2+63)/64);
  }
  // Ordinary inverse length both normalizes and decodes Montgomery words.
  dispatch(4,{n,p,m.negativeInverse,1,powmod(n,p-2,p)},(n+63)/64);
  gpu.copy(Pool::A,Pool::Download,0,0,n);
  gpu.barrier(VK_PIPELINE_STAGE_TRANSFER_BIT,VK_PIPELINE_STAGE_HOST_BIT,VK_ACCESS_TRANSFER_WRITE_BIT,VK_ACCESS_HOST_READ_BIT);
  vkcheck(vkEndCommandBuffer(gpu.cb),"NTT end");
  VkSubmitInfo si{VK_STRUCTURE_TYPE_SUBMIT_INFO};si.commandBufferCount=1;si.pCommandBuffers=&gpu.cb;
  vkcheck(vkQueueSubmit(gpu.h.queue,1,&si,gpu.fence),"NTT submit");++gpu.submissions;
  if(vkWaitForFences(d,1,&gpu.fence,VK_TRUE,30000000000ULL)!=VK_SUCCESS){std::cerr<<"NTT fence failure\n";std::_Exit(3);}
  Words result(n);vkcheck(vkMapMemory(d,gpu.b[Pool::Download].m,0,size_t(n)*4,0,&mapped),"NTT read");
  std::memcpy(result.data(),mapped,size_t(n)*4);vkUnmapMemory(d,gpu.b[Pool::Download].m);
  transferSubmitMs+=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count();
  transforms+=3;return result;
 }
 std::vector<Words> run(const std::vector<Operand>& in){
  using namespace paper9_ntt;
  need(!in.empty()&&in.size()<=batchCap);
  for(const auto& x:in)need(shape(x.first,x.second).n<=cap);
  std::vector<Words> out;
  for(const auto& x:in){
   auto s=shape(x.first,x.second);
   auto a=residue(x.first,x.second,s.n,p0),b=residue(x.first,x.second,s.n,p1);
   auto start=std::chrono::steady_clock::now();
   auto w=reconstruct(s,a,b);
   crtMs+=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count();
   // Admission checks actual device residues against the exact native
   // transform, and complete product against independent GMP.
   need(a==paper9_ntt::residue(x.first,x.second,s.n,p0)&&b==paper9_ntt::residue(x.first,x.second,s.n,p1));
   need(readWords(w.data(),w.size())==readWords(x.first.data(),x.first.size())*readWords(x.second.data(),x.second.size()));
   out.push_back(std::move(w));++products;
  }
  return out;
 }
};
