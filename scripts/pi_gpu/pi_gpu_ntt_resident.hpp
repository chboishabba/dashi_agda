#pragma once
// Full device NTT on the existing pooled Vulkan storage/pipeline owner.
// Both prime lanes of each bounded staging chunk share one submission.
// Host Montgomery encoding, twiddle tables and exact CRT/carry are explicit
// costs. No software fallback or correctness promotion from timing.
#include "pi_gpu_ntt_exact.hpp"
#include "pi_gpu_ntt_batch.hpp"
#include "pi_gpu_ntt_blocked.hpp"
#include "pi_gpu_admission.hpp"
struct ResidentNTT {
 using Pool=ResidentProducts;
 using Operand=Pool::Operand;
 static constexpr size_t batchCap=Pool::batchCap;
 Pool gpu;
 VkQueue queue;
 U cap;
 GPUAdmission admission=GPUAdmission::exhaustive;
 bool deviceCRT=false,hierarchicalCarry=false,blocked=false,fusedStages=false,fusedCarry=false;
 size_t fusedCarryProducts=0;
 size_t fusedDispatches=0;
 size_t blockedPartials=0,blockedBatches=0;
 size_t carryPrefixDispatches=0;
 size_t deviceCRTProducts=0;
 size_t products=0,transforms=0,dispatches=0,storageBytes=0,chunks=0;
 double atlasSetupMs=0,encodeMs=0,transferSubmitMs=0,crtMs=0;
 explicit ResidentNTT(Host& h,U capacity,const std::array<const char*,3>& spv,unsigned queueIndex=0):gpu(h),queue(h.computeQueues.at(queueIndex)),cap(capacity){
  using namespace paper9_ntt;
  need(cap>=4&&cap<=maxN&&(cap&(cap-1))==0);
  checkPrime(p0);checkPrime(p1);
  const auto& lim=h.props.limits;
  need(lim.maxComputeWorkGroupSize[0]>=64&&lim.maxComputeWorkGroupInvocations>=64&&lim.maxComputeWorkGroupCount[0]>=(cap+63)/64&&lim.maxPushConstantsSize>=20&&lim.maxPerStageDescriptorStorageBuffers>=2&&lim.maxDescriptorSetStorageBuffers>=2);
  // A and B are in-place transform fibres; Partial is only a twiddle
  // atlas, not the quadratic schoolbook partial matrix.
  gpu.buffer(Pool::A,cap);gpu.buffer(Pool::Boperand,cap);gpu.buffer(Pool::Partial,size_t(4)*cap);
  gpu.buffer(Pool::Upload,size_t(4)*cap,true);gpu.buffer(Pool::Download,size_t(2)*cap,true);
  for(auto& b:gpu.b)storageBytes+=b.bytes;
  auto d=h.device;
  VkDescriptorPoolSize ps{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,54};
  VkDescriptorPoolCreateInfo dp{VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO};dp.maxSets=20;dp.poolSizeCount=1;dp.pPoolSizes=&ps;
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
 // Optional device-side CRT reuses the existing three-state carry chain.
 // No extra buffers or pipelines for the original residue referee.
 void enableDeviceCRT(const std::array<const char*,5>& spv){
  need(!deviceCRT);const auto& lim=gpu.h.props.limits;
  need(lim.maxPushConstantsSize>=24&&lim.maxPerStageDescriptorStorageBuffers>=3&&lim.maxDescriptorSetStorageBuffers>=3&&lim.maxComputeWorkGroupCount[0]>=(cap/2+65)/64);
  gpu.buffer(Pool::Spare,cap);gpu.buffer(Pool::Coeff,size_t(4)*(cap/2));
  gpu.buffer(Pool::Init,size_t(4)*(cap/2+2));gpu.buffer(Pool::Local,size_t(4)*(cap/2+2));
  gpu.buffer(Pool::Result,cap/2+3);gpu.buffer(Pool::Status,1);
  gpu.pipeline(5,spv[0],{Pool::Spare,Pool::A,Pool::Coeff},6);
  gpu.pipeline(6,spv[1],{Pool::Coeff,Pool::Status},1);
  gpu.pipeline(7,spv[2],{Pool::Coeff,Pool::Init},1);
  gpu.pipeline(8,spv[3],{Pool::Init,Pool::Local},2);
  gpu.pipeline(9,spv[3],{Pool::Local,Pool::Init},2);
  gpu.pipeline(10,spv[4],{Pool::Init,Pool::Result},1);
  gpu.pipeline(11,spv[4],{Pool::Local,Pool::Result},1);
  storageBytes=0;for(auto& b:gpu.b)storageBytes+=b.bytes;
  deviceCRT=true;
 }
 // Existing block scan and offset owners, recursively composed over
 // a second block level. At maxN the super-summary fits one workgroup.
 void enableHierarchicalCarry(const std::array<const char*,2>& spv){
  need(deviceCRT&&!hierarchicalCarry);const auto& lim=gpu.h.props.limits;
  U blocks=(cap/2+2+255)/256,supers=(blocks+255)/256;
  need(supers<=256&&size_t(4)*supers<=cap&&lim.maxComputeWorkGroupSize[0]>=256&&lim.maxComputeWorkGroupInvocations>=256&&lim.maxComputeSharedMemorySize>=4096&&lim.maxComputeWorkGroupCount[0]>=blocks);
  gpu.buffer(Pool::Summary,size_t(4)*blocks);gpu.buffer(Pool::Prefix,size_t(4)*blocks);
  // After CRT consumes both residue lanes, Spare and Boperand are dead.
  // Coeff is dead after carry-init and refusal reduction.
  gpu.pipeline(12,spv[0],{Pool::Init,Pool::Local,Pool::Summary},1);
  gpu.pipeline(13,spv[0],{Pool::Summary,Pool::Prefix,Pool::Spare},1);
  gpu.pipeline(14,spv[0],{Pool::Spare,Pool::Boperand,Pool::Coeff},1);
  gpu.pipeline(15,spv[1],{Pool::Prefix,Pool::Boperand,Pool::Summary},1);
  gpu.pipeline(16,spv[1],{Pool::Local,Pool::Summary,Pool::Init},1);
  gpu.pipeline(17,spv[1],{Pool::Local,Pool::Prefix,Pool::Init},1);
  storageBytes=0;for(auto& b:gpu.b)storageBytes+=b.bytes;
  hierarchicalCarry=true;
 }
 // The final full-width offset is not needed by the original digit consumer.
 void enableFusedCarry(const char* spv){
  need(hierarchicalCarry&&!fusedCarry);
  gpu.pipeline(18,spv,{Pool::Local,Pool::Summary,Pool::Result},1);
  gpu.pipeline(19,spv,{Pool::Local,Pool::Prefix,Pool::Result},1);
  fusedCarry=true;
 }
 void recordCRT(const paper9_ntt::Shape& s,size_t base,bool injectRefusal=false){
  using namespace paper9_ntt;
  U words=static_cast<U>(s.words),cols=words+2;
  need(words<=s.n/2&&size_t(words)+4<=size_t(2)*s.n);
  Montgomery m(p1);U inv=powmod(p0,p1-2,p1);need(mul(p0,inv,p1)==1);
  vkCmdFillBuffer(gpu.cb,gpu.b[Pool::Status].b,0,4,0);gpu.between();
  gpu.dispatch(5,{s.n,static_cast<U>(s.coeff),U(s.bound),U(s.bound>>32),m.negativeInverse,m.encode(inv)},(s.n/2+63)/64);++dispatches;
  if(injectRefusal){vkCmdFillBuffer(gpu.cb,gpu.b[Pool::Coeff].b,12,4,8);gpu.between();}
  gpu.dispatch(6,{s.n/2},(s.n/2+63)/64);++dispatches;
  gpu.dispatch(7,{words},(cols+63)/64);++dispatches;
  bool local=false,emitted=false;
  if(hierarchicalCarry){
   U blocks=(cols+255)/256,supers=(blocks+255)/256;
   auto prefix=[&](size_t idx,U count,U groups){gpu.dispatch(idx,{count},groups);++dispatches;++carryPrefixDispatches;};
   prefix(12,cols,blocks);local=true;
   if(blocks>1){
    prefix(13,blocks,supers);
    if(supers>1){
     prefix(14,supers,1);
     prefix(15,blocks,(blocks+63)/64);
    }
    if(fusedCarry){
     gpu.dispatch(supers>1?18:19,{cols},(cols+63)/64);++dispatches;++fusedCarryProducts;
     emitted=true;
    }else prefix(supers>1?16:17,cols,(cols+63)/64);
    local=false;
   }
  }else{
   for(U stride=1;stride<cols;stride*=2){
    gpu.dispatch(local?9:8,{cols,stride},(cols+63)/64);++dispatches;++carryPrefixDispatches;local=!local;
   }
  }
  if(!emitted){gpu.dispatch(local?11:10,{cols},(cols+63)/64);++dispatches;}
  gpu.copy(Pool::Result,Pool::Download,0,base,words+3);
  gpu.copy(Pool::Status,Pool::Download,0,base+words+3,1);gpu.between();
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
  vkcheck(vkQueueSubmit(queue,1,&si,gpu.fence),"NTT atlas submit");++gpu.submissions;
  if(vkWaitForFences(d,1,&gpu.fence,VK_TRUE,30000000000ULL)!=VK_SUCCESS){std::cerr<<"NTT atlas fence failure\n";std::_Exit(3);}
  atlasSetupMs=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count();
 }
 // Records one prime lane; all buffers remain owned by this executor.
 void recordLane(U n,U p,size_t uploadBase,size_t downloadBase){
  using namespace paper9_ntt;
  Montgomery m(p);
  gpu.copy(Pool::Upload,Pool::A,uploadBase,0,n);
  gpu.copy(Pool::Upload,Pool::Boperand,uploadBase+n,0,n);gpu.between();
  U bits=0;for(U v=n;v>1;v>>=1)++bits;
  auto dispatch=[&](size_t idx,std::initializer_list<U> pc,U gx){gpu.dispatch(idx,pc,gx);++dispatches;};
  dispatch(0,{n,bits},(n+63)/64);dispatch(1,{n,bits},(n+63)/64);
  auto stages=[&](bool inverse){
   for(U half=1;half<n;){
    U base=twiddleBase(cap,p,inverse,half);
    bool fused=fusedStages&&half<=n/4;
    U word=half|(fused?0x80000000u:0u);
    U gx=((fused?n/4:n/2)+63)/64;
    if(fused)need(twiddleBase(cap,p,inverse,2*half)==base+half);
    dispatch(2,{n,word,p,m.negativeInverse,base},gx);
    if(!inverse)dispatch(3,{n,word,p,m.negativeInverse,base},gx);
    if(fused)fusedDispatches+=inverse?1:2;
    half*=fused?4:2;
   }
  };
  stages(false);
  dispatch(4,{n,p,m.negativeInverse,0,0},(n+63)/64);
  dispatch(0,{n,bits},(n+63)/64);
  stages(true);
  // Ordinary inverse length both normalizes and decodes Montgomery words.
  dispatch(4,{n,p,m.negativeInverse,1,powmod(n,p-2,p)},(n+63)/64);
  if(deviceCRT){if(p==p0){gpu.copy(Pool::A,Pool::Spare,0,0,n);gpu.between();}}
  else{gpu.copy(Pool::A,Pool::Download,0,downloadBase,n);gpu.between();}
  transforms+=3;
 }
 std::vector<Words> run(const std::vector<Operand>& in,bool injectRefusal=false){
  if(!blocked||injectRefusal)return runBounded(in,injectRefusal);
  bool split=false;
  for(const auto& xy:in){
   need(!xy.first.empty()&&!xy.second.empty());
   if(xy.first.size()>cap/2||xy.second.size()>cap/2||
      xy.first.size()+xy.second.size()>cap/2)split=true;
  }
  if(!split)return runBounded(in);
  paper9_ntt::BlockStats stats;
  auto out=paper9_ntt::blockedProducts(in,cap,batchCap,
    [&](const auto& partial){return runBounded(partial);},stats);
  if(admission==GPUAdmission::exhaustive)
   for(size_t i=0;i<in.size();++i)
    need(readWords(out[i].data(),out[i].size())==
         readWords(in[i].first.data(),in[i].first.size())*readWords(in[i].second.data(),in[i].second.size()));
  blockedPartials+=stats.partials;blockedBatches+=stats.batches;
  return out;
 }
 std::vector<Words> runBounded(const std::vector<Operand>& in,bool injectRefusal=false){
  using namespace paper9_ntt;
  need(!in.empty()&&in.size()<=batchCap&&(!injectRefusal||deviceCRT));
  std::vector<Shape> shapes;for(const auto& x:in)shapes.push_back(shape(x.first,x.second));
  auto schedule=packShapes(shapes,cap);
  std::vector<Words> out;out.reserve(in.size());
  auto d=gpu.h.device;
  for(const auto& chunk:schedule){
   size_t used=chunk.back().offset+chunk.back().n;
   auto start=std::chrono::steady_clock::now();
   Words upload(4*used),download(2*used);
   for(const auto& slot:chunk){
    const auto& xy=in[slot.index];size_t n=slot.n;
    for(U lane=0;lane<2;++lane){
     Montgomery m(lane?p1:p0);size_t base=4*slot.offset+2*lane*n;
     for(size_t i=0;i<xy.first.size();++i){
      upload[base+2*i]=m.encode(xy.first[i]&65535u);
      upload[base+2*i+1]=m.encode(xy.first[i]>>16);
     }
     for(size_t i=0;i<xy.second.size();++i){
      upload[base+n+2*i]=m.encode(xy.second[i]&65535u);
      upload[base+n+2*i+1]=m.encode(xy.second[i]>>16);
     }
    }
   }
   encodeMs+=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count();
   start=std::chrono::steady_clock::now();void* mapped=nullptr;
   vkcheck(vkMapMemory(d,gpu.b[Pool::Upload].m,0,upload.size()*4,0,&mapped),"NTT chunk upload");
   std::memcpy(mapped,upload.data(),upload.size()*4);vkUnmapMemory(d,gpu.b[Pool::Upload].m);
   vkcheck(vkResetFences(d,1,&gpu.fence),"NTT fence reset");
   vkcheck(vkResetCommandBuffer(gpu.cb,0),"NTT reset");
   VkCommandBufferBeginInfo bi{VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};bi.flags=VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;
   vkcheck(vkBeginCommandBuffer(gpu.cb,&bi),"NTT chunk begin");
   gpu.barrier(VK_PIPELINE_STAGE_HOST_BIT,VK_PIPELINE_STAGE_TRANSFER_BIT,VK_ACCESS_HOST_WRITE_BIT,VK_ACCESS_TRANSFER_READ_BIT);
   for(const auto& slot:chunk){
    for(U lane=0;lane<2;++lane)recordLane(slot.n,lane?p1:p0,4*slot.offset+2*lane*slot.n,2*slot.offset+lane*slot.n);
    if(deviceCRT)recordCRT(shapes[slot.index],2*slot.offset,injectRefusal&&slot.index+1==in.size());
   }
   gpu.barrier(VK_PIPELINE_STAGE_TRANSFER_BIT,VK_PIPELINE_STAGE_HOST_BIT,VK_ACCESS_TRANSFER_WRITE_BIT,VK_ACCESS_HOST_READ_BIT);
   vkcheck(vkEndCommandBuffer(gpu.cb),"NTT chunk end");
   VkSubmitInfo si{VK_STRUCTURE_TYPE_SUBMIT_INFO};si.commandBufferCount=1;si.pCommandBuffers=&gpu.cb;
   vkcheck(vkQueueSubmit(queue,1,&si,gpu.fence),"NTT chunk submit");++gpu.submissions;
   if(vkWaitForFences(d,1,&gpu.fence,VK_TRUE,30000000000ULL)!=VK_SUCCESS){std::cerr<<"NTT fence failure\n";std::_Exit(3);}
   vkcheck(vkMapMemory(d,gpu.b[Pool::Download].m,0,download.size()*4,0,&mapped),"NTT chunk read");
   std::memcpy(download.data(),mapped,download.size()*4);vkUnmapMemory(d,gpu.b[Pool::Download].m);
   transferSubmitMs+=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count();
   for(const auto& slot:chunk){
    const auto& x=in[slot.index];const auto& sh=shapes[slot.index];size_t base=2*slot.offset;
    if(deviceCRT){
     if(download[base+sh.words+3])throw std::runtime_error("resident CRT coefficient refusal");
     need(download[base+sh.words]==0&&download[base+sh.words+1]==0&&download[base+sh.words+2]==0);
     Words w(download.begin()+base,download.begin()+base+sh.words);
     if(admission==GPUAdmission::exhaustive){
      need(w==paper9_ntt::product(x.first,x.second));
      need(readWords(w.data(),w.size())==readWords(x.first.data(),x.first.size())*readWords(x.second.data(),x.second.size()));
     }
     out.push_back(std::move(w));++products;++deviceCRTProducts;continue;
    }
    Words a(download.begin()+base,download.begin()+base+slot.n);
    Words b(download.begin()+base+slot.n,download.begin()+base+2*slot.n);
    start=std::chrono::steady_clock::now();auto w=reconstruct(sh,a,b);
    crtMs+=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count();
    // Exact independent residues and integer parity remain mandatory.
    if(admission==GPUAdmission::exhaustive){
    need(a==paper9_ntt::residue(x.first,x.second,sh.n,p0)&&b==paper9_ntt::residue(x.first,x.second,sh.n,p1));
    need(readWords(w.data(),w.size())==readWords(x.first.data(),x.first.size())*readWords(x.second.data(),x.second.size()));
    }
    out.push_back(std::move(w));++products;
   }
   ++chunks;
  }
  return out;
 }
};
