#pragma once
// Include after the existing hardware-only Vulkan referee. Reuse Host,
// Job::buffer and its resource ownership. All carry stages share storage
// on the selected GPU; one submission/fence per complete product.
// Correctness-first resident chain; no measured device performance yet.
struct ResidentProduct {
 Host& h;
 struct Stage {
  VkDevice d;VkShaderModule shader{};VkDescriptorSetLayout layout{};VkPipelineLayout pl{};VkPipeline pipe{};
  explicit Stage(VkDevice device):d(device){}
  ~Stage(){if(pipe)vkDestroyPipeline(d,pipe,nullptr);if(pl)vkDestroyPipelineLayout(d,pl,nullptr);if(layout)vkDestroyDescriptorSetLayout(d,layout,nullptr);if(shader)vkDestroyShaderModule(d,shader,nullptr);}
  Stage(const Stage&)=delete;Stage& operator=(const Stage&)=delete;
  void init(const char* spv,U count,U pushWords){
   std::ifstream f(spv,std::ios::binary|std::ios::ate);need(bool(f));auto n=static_cast<std::streamoff>(f.tellg());
   need(n>0&&n%4==0&&n<=16*1024*1024);Words code(static_cast<size_t>(n)/4);f.seekg(0);f.read(reinterpret_cast<char*>(code.data()),n);need(bool(f)&&code[0]==0x07230203u);
   VkShaderModuleCreateInfo sm{VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO};sm.codeSize=code.size()*4;sm.pCode=code.data();vkcheck(vkCreateShaderModule(d,&sm,nullptr,&shader),"resident shader");
   std::vector<VkDescriptorSetLayoutBinding> binding(count);
   for(U i=0;i<count;++i){binding[i].binding=i;binding[i].descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;binding[i].descriptorCount=1;binding[i].stageFlags=VK_SHADER_STAGE_COMPUTE_BIT;}
   VkDescriptorSetLayoutCreateInfo li{VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO};li.bindingCount=count;li.pBindings=binding.data();vkcheck(vkCreateDescriptorSetLayout(d,&li,nullptr,&layout),"resident layout");
   VkPushConstantRange range{VK_SHADER_STAGE_COMPUTE_BIT,0,4*pushWords};
   VkPipelineLayoutCreateInfo pi{VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO};pi.setLayoutCount=1;pi.pSetLayouts=&layout;pi.pushConstantRangeCount=1;pi.pPushConstantRanges=&range;
   vkcheck(vkCreatePipelineLayout(d,&pi,nullptr,&pl),"resident pipeline layout");
   VkComputePipelineCreateInfo cp{VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO};cp.layout=pl;cp.stage.sType=VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO;cp.stage.stage=VK_SHADER_STAGE_COMPUTE_BIT;cp.stage.module=shader;cp.stage.pName="main";
   vkcheck(vkCreateComputePipelines(d,VK_NULL_HANDLE,1,&cp,nullptr,&pipe),"resident pipeline");
  }
 };
 Stage partial,reduce,init,scan,emit;
 explicit ResidentProduct(Host& host,const std::array<const char*,6>& spv):
 h(host),partial(h.device),reduce(h.device),init(h.device),scan(h.device),emit(h.device){
  need(h.props.limits.maxComputeWorkGroupSize[0]>=64&&h.props.limits.maxComputeWorkGroupInvocations>=64&&h.props.limits.maxPushConstantsSize>=16);
  partial.init(spv[1],3,4);reduce.init(spv[2],2,2);init.init(spv[3],2,1);scan.init(spv[4],2,2);emit.init(spv[5],2,1);
 }
 // Buffers are host-visible/coherent as in the existing owner. No host
 // access to intermediate data until the single completion fence.
 static Words read(Host& h,Job::Buffer& b){
  Words result(b.bytes/sizeof(U));void* src=nullptr;vkcheck(vkMapMemory(h.device,b.m,0,b.bytes,0,&src),"resident read");
  std::memcpy(result.data(),src,b.bytes);vkUnmapMemory(h.device,b.m);return result;
 }
 struct Result {Z value;size_t dispatches,storageBytes;};
 Result run(const Words& a,const Words& b){
  need(!a.empty()&&!b.empty()&&a.size()<=4096&&b.size()<=4096);
  U na=a.size(),nb=b.size(),coeff=na+nb-1,tiles=(na+255)/256,cols=coeff+2;
  U gx=(cols+63)/64;
  need(gx<=h.props.limits.maxComputeWorkGroupCount[0]&&tiles<=h.props.limits.maxComputeWorkGroupCount[1]);
  Job storage(h); // reuses allocation/destruction and fence ownership
  storage.buffer(a);storage.buffer(b);
  storage.buffer(Words(size_t(coeff)*tiles*4,0xdeadbeefu));
  storage.buffer(Words(size_t(coeff)*4,0xdeadbeefu));
  storage.buffer(Words(size_t(cols)*4,0xdeadbeefu));
  storage.buffer(Words(size_t(cols)*4,0xdeadbeefu));
  storage.buffer(Words(size_t(cols)+1,0xdeadbeefu));
  auto d=h.device;
  U rounds=0;for(U s=1;s<cols;s*=2)++rounds;
  U sets=4+rounds;
  VkDescriptorPoolSize ps{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,2*sets+1};
  VkDescriptorPoolCreateInfo dp{VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO};dp.maxSets=sets;dp.poolSizeCount=1;dp.pPoolSizes=&ps;
  vkcheck(vkCreateDescriptorPool(d,&dp,nullptr,&storage.pool),"resident pool");
  VkCommandPoolCreateInfo pc{VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO};pc.queueFamilyIndex=h.family;
  vkcheck(vkCreateCommandPool(d,&pc,nullptr,&storage.commands),"resident commands");
  VkCommandBufferAllocateInfo ca{VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO};ca.commandPool=storage.commands;ca.level=VK_COMMAND_BUFFER_LEVEL_PRIMARY;ca.commandBufferCount=1;VkCommandBuffer cb{};
  vkcheck(vkAllocateCommandBuffers(d,&ca,&cb),"resident command buffer");
  VkCommandBufferBeginInfo begin{VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};begin.flags=VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;
  vkcheck(vkBeginCommandBuffer(cb,&begin),"resident begin");
  auto barrier=[&](VkPipelineStageFlags src,VkPipelineStageFlags dst,VkAccessFlags a,VkAccessFlags b){
   VkMemoryBarrier mb{VK_STRUCTURE_TYPE_MEMORY_BARRIER};mb.srcAccessMask=a;mb.dstAccessMask=b;vkCmdPipelineBarrier(cb,src,dst,0,1,&mb,0,nullptr,0,nullptr);
  };
  barrier(VK_PIPELINE_STAGE_HOST_BIT,VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,VK_ACCESS_HOST_WRITE_BIT,VK_ACCESS_SHADER_READ_BIT|VK_ACCESS_SHADER_WRITE_BIT);
  auto dispatch=[&](Stage& stage,std::vector<U> ids,const Words& push,U x,U y){
   VkDescriptorSetAllocateInfo ai{VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO};ai.descriptorPool=storage.pool;ai.descriptorSetCount=1;ai.pSetLayouts=&stage.layout;
   VkDescriptorSet set{};vkcheck(vkAllocateDescriptorSets(d,&ai,&set),"resident descriptor");
   std::vector<VkDescriptorBufferInfo> info(ids.size());std::vector<VkWriteDescriptorSet> writes(ids.size());
   for(U i=0;i<ids.size();++i){auto& buf=storage.buffers.at(ids[i]);info[i]={buf.b,0,buf.bytes};writes[i].sType=VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET;writes[i].dstSet=set;writes[i].dstBinding=i;writes[i].descriptorCount=1;writes[i].descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;writes[i].pBufferInfo=&info[i];}
   vkUpdateDescriptorSets(d,writes.size(),writes.data(),0,nullptr);
   vkCmdBindPipeline(cb,VK_PIPELINE_BIND_POINT_COMPUTE,stage.pipe);vkCmdBindDescriptorSets(cb,VK_PIPELINE_BIND_POINT_COMPUTE,stage.pl,0,1,&set,0,nullptr);
   vkCmdPushConstants(cb,stage.pl,VK_SHADER_STAGE_COMPUTE_BIT,0,push.size()*4,push.data());vkCmdDispatch(cb,x,y,1);
   // Read/write -> read/write is required for ping-pong WAR/WAW too.
   barrier(VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,VK_ACCESS_SHADER_READ_BIT|VK_ACCESS_SHADER_WRITE_BIT,VK_ACCESS_SHADER_READ_BIT|VK_ACCESS_SHADER_WRITE_BIT);
  };
  dispatch(partial,{0,1,2},{na,nb,coeff,tiles},(coeff+63)/64,tiles);
  dispatch(reduce,{2,3},{coeff,tiles},(coeff+63)/64,1);
  dispatch(init,{3,4},{coeff},gx,1);
  U cur=4,next=5;
  for(U stride=1;stride<cols;stride*=2){dispatch(scan,{cur,next},{cols,stride},gx,1);std::swap(cur,next);}
  dispatch(emit,{cur,6},{cols},gx,1);
  barrier(VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,VK_PIPELINE_STAGE_HOST_BIT,VK_ACCESS_SHADER_WRITE_BIT,VK_ACCESS_HOST_READ_BIT);
  vkcheck(vkEndCommandBuffer(cb),"resident end");
  VkFenceCreateInfo fi{VK_STRUCTURE_TYPE_FENCE_CREATE_INFO};vkcheck(vkCreateFence(d,&fi,nullptr,&storage.fence),"resident fence");
  VkSubmitInfo si{VK_STRUCTURE_TYPE_SUBMIT_INFO};si.commandBufferCount=1;si.pCommandBuffers=&cb;vkcheck(vkQueueSubmit(h.queue,1,&si,storage.fence),"resident submit");
  if(vkWaitForFences(d,1,&storage.fence,VK_TRUE,30000000000ULL)!=VK_SUCCESS){std::cerr<<"resident completion failed\n";std::_Exit(3);}
  // Only status-bearing coefficients and final words cross the host
  // boundary. Validation never uses the device result as its own oracle.
  auto c=read(h,storage.buffers[3]),out=read(h,storage.buffers[6]);
  for(U i=0;i<coeff;++i)need(c[4*i+3]==0);
  need(out[na+nb]==0&&out[na+nb+1]==0);
  Z result=readWords(out.data(),out.size());need(result==readWords(a.data(),a.size())*readWords(b.data(),b.size()));
  size_t bytes=0;for(auto& buf:storage.buffers)bytes+=buf.bytes;
  return {std::move(result),sets,bytes};
 }
};
