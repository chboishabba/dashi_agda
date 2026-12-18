#pragma once
// Include after original Vulkan referee. Native adaptation of dashiCORE
// device-local staging, persistent VkFFT plans and block-prefix geometry.
// Domain arithmetic remains the original Paper 9 shader chain.
struct ResidentProducts {
 static constexpr U cap=4096, coeffCap=2*cap-1, colCap=coeffCap+2,
   tilesCap=(cap+255)/256, blockCap=(colCap+255)/256, batchCap=16;
 enum B { A, Boperand, Partial, Coeff, Init, Local, Summary, Prefix,
          Spare, Result, Status, Upload, Download, BufferCount };
 struct Buffer {VkBuffer b{};VkDeviceMemory m{};VkDeviceSize bytes{};};
 struct Pipeline {VkShaderModule shader{};VkDescriptorSetLayout layout{};
   VkPipelineLayout pl{};VkPipeline pipe{};VkDescriptorSet set{};};
 Host& h; std::array<Buffer,BufferCount> b{};std::array<Pipeline,20> stages{};
 VkDescriptorPool pool{};VkCommandPool commands{};VkCommandBuffer cb{};VkFence fence{};
 bool ready=false; size_t submissions=0;double submitMs=0;
 explicit ResidentProducts(Host& host):h(host){}
 ResidentProducts(const ResidentProducts&)=delete;
 ResidentProducts& operator=(const ResidentProducts&)=delete;
 ~ResidentProducts(){
  auto d=h.device;
  if(fence)vkDestroyFence(d,fence,nullptr);
  if(commands)vkDestroyCommandPool(d,commands,nullptr);
  if(pool)vkDestroyDescriptorPool(d,pool,nullptr);
  for(auto& x:stages){if(x.pipe)vkDestroyPipeline(d,x.pipe,nullptr);if(x.pl)vkDestroyPipelineLayout(d,x.pl,nullptr);if(x.layout)vkDestroyDescriptorSetLayout(d,x.layout,nullptr);if(x.shader)vkDestroyShaderModule(d,x.shader,nullptr);}
  for(auto& x:b){if(x.b)vkDestroyBuffer(d,x.b,nullptr);if(x.m)vkFreeMemory(d,x.m,nullptr);}
 }
 uint32_t memoryType(uint32_t bits,VkMemoryPropertyFlags flags){
  for(U i=0;i<h.memory.memoryTypeCount;++i)if((bits&(1u<<i))&&(h.memory.memoryTypes[i].propertyFlags&flags)==flags)return i;
  throw std::runtime_error("resident memory type unavailable");
 }
 void buffer(B idx,size_t words,bool staging=false){
  auto& x=b[idx];auto d=h.device;x.bytes=words*4;
  if(!staging)need(x.bytes<=h.props.limits.maxStorageBufferRange);
  VkBufferCreateInfo ci{VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO};ci.size=x.bytes;ci.usage=VK_BUFFER_USAGE_TRANSFER_SRC_BIT|VK_BUFFER_USAGE_TRANSFER_DST_BIT;
  if(!staging)ci.usage|=VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
  ci.sharingMode=VK_SHARING_MODE_EXCLUSIVE;vkcheck(vkCreateBuffer(d,&ci,nullptr,&x.b),"resident buffer");
  VkMemoryRequirements mr{};vkGetBufferMemoryRequirements(d,x.b,&mr);
  VkMemoryAllocateInfo ai{VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO};ai.allocationSize=mr.size;
  ai.memoryTypeIndex=memoryType(mr.memoryTypeBits,staging?VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT|VK_MEMORY_PROPERTY_HOST_COHERENT_BIT:VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
  vkcheck(vkAllocateMemory(d,&ai,nullptr,&x.m),"resident memory");vkcheck(vkBindBufferMemory(d,x.b,x.m,0),"resident bind");
 }
 void pipeline(size_t idx,const char* path,std::initializer_list<B> buffers,U pushWords){
  auto d=h.device;auto& x=stages[idx];U n=static_cast<U>(buffers.size());
  std::ifstream f(path,std::ios::binary|std::ios::ate);need(bool(f));auto len=static_cast<std::streamoff>(f.tellg());
  need(len>0&&len%4==0&&len<=16*1024*1024);Words code(static_cast<size_t>(len)/4);f.seekg(0);f.read(reinterpret_cast<char*>(code.data()),len);need(bool(f)&&code[0]==0x07230203u);
  VkShaderModuleCreateInfo sm{VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO};sm.codeSize=code.size()*4;sm.pCode=code.data();vkcheck(vkCreateShaderModule(d,&sm,nullptr,&x.shader),"resident shader");
  std::vector<VkDescriptorSetLayoutBinding> bs(n);
  for(U i=0;i<n;++i){bs[i].binding=i;bs[i].descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;bs[i].descriptorCount=1;bs[i].stageFlags=VK_SHADER_STAGE_COMPUTE_BIT;}
  VkDescriptorSetLayoutCreateInfo li{VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO};li.bindingCount=n;li.pBindings=bs.data();vkcheck(vkCreateDescriptorSetLayout(d,&li,nullptr,&x.layout),"resident layout");
  VkPushConstantRange range{VK_SHADER_STAGE_COMPUTE_BIT,0,4*pushWords};
  VkPipelineLayoutCreateInfo pi{VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO};pi.setLayoutCount=1;pi.pSetLayouts=&x.layout;pi.pushConstantRangeCount=1;pi.pPushConstantRanges=&range;vkcheck(vkCreatePipelineLayout(d,&pi,nullptr,&x.pl),"resident pipeline layout");
  VkComputePipelineCreateInfo cp{VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO};cp.layout=x.pl;cp.stage.sType=VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO;cp.stage.stage=VK_SHADER_STAGE_COMPUTE_BIT;cp.stage.module=x.shader;cp.stage.pName="main";
  vkcheck(vkCreateComputePipelines(d,VK_NULL_HANDLE,1,&cp,nullptr,&x.pipe),"resident pipeline");
  VkDescriptorSetAllocateInfo da{VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO};da.descriptorPool=pool;da.descriptorSetCount=1;da.pSetLayouts=&x.layout;vkcheck(vkAllocateDescriptorSets(d,&da,&x.set),"resident descriptors");
  std::vector<VkDescriptorBufferInfo> infos(n);std::vector<VkWriteDescriptorSet> writes(n);U i=0;
  for(auto id:buffers){infos[i]={b[id].b,0,b[id].bytes};writes[i].sType=VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET;writes[i].dstSet=x.set;writes[i].dstBinding=i;writes[i].descriptorCount=1;writes[i].descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;writes[i].pBufferInfo=&infos[i];++i;}
  vkUpdateDescriptorSets(d,n,writes.data(),0,nullptr);
 }
 void setup(const std::array<const char*,9>& spv){
  need(!ready);auto d=h.device;const auto& lim=h.props.limits;
  need(lim.maxComputeWorkGroupInvocations>=256&&lim.maxComputeWorkGroupSize[0]>=256&&lim.maxComputeSharedMemorySize>=4096&&lim.maxPushConstantsSize>=16&&lim.maxComputeWorkGroupCount[0]>=(colCap+63)/64&&lim.maxComputeWorkGroupCount[1]>=tilesCap&&lim.maxPerStageDescriptorStorageBuffers>=3&&lim.maxDescriptorSetStorageBuffers>=3);
  buffer(A,cap);buffer(Boperand,cap);buffer(Partial,size_t(coeffCap)*tilesCap*4);
  buffer(Coeff,4*coeffCap);buffer(Init,4*colCap);buffer(Local,4*colCap);
  buffer(Summary,4*blockCap);buffer(Prefix,4*blockCap);buffer(Spare,4);
  buffer(Result,colCap+1);buffer(Status,1);
  buffer(Upload,batchCap*2*cap,true);buffer(Download,batchCap*(colCap+2),true);
  VkDescriptorPoolSize ps{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,24};
  VkDescriptorPoolCreateInfo dp{VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO};dp.maxSets=8;dp.poolSizeCount=1;dp.pPoolSizes=&ps;vkcheck(vkCreateDescriptorPool(d,&dp,nullptr,&pool),"resident pool");
  pipeline(0,spv[1],{A,Boperand,Partial},4);
  pipeline(1,spv[2],{Partial,Coeff},2);
  pipeline(2,spv[8],{Coeff,Status},1);
  pipeline(3,spv[3],{Coeff,Init},1);
  pipeline(4,spv[6],{Init,Local,Summary},1);
  pipeline(5,spv[6],{Summary,Prefix,Spare},1);
  pipeline(6,spv[7],{Local,Prefix,Init},1);
  pipeline(7,spv[5],{Init,Result},1);
  VkCommandPoolCreateInfo pci{VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO};pci.queueFamilyIndex=h.family;pci.flags=VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT;vkcheck(vkCreateCommandPool(d,&pci,nullptr,&commands),"resident commands");
  VkCommandBufferAllocateInfo ca{VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO};ca.commandPool=commands;ca.level=VK_COMMAND_BUFFER_LEVEL_PRIMARY;ca.commandBufferCount=1;vkcheck(vkAllocateCommandBuffers(d,&ca,&cb),"resident command");
  VkFenceCreateInfo fi{VK_STRUCTURE_TYPE_FENCE_CREATE_INFO};vkcheck(vkCreateFence(d,&fi,nullptr,&fence),"resident fence");ready=true;
 }
 void barrier(VkPipelineStageFlags src,VkPipelineStageFlags dst,VkAccessFlags a,VkAccessFlags z){
  VkMemoryBarrier mb{VK_STRUCTURE_TYPE_MEMORY_BARRIER};mb.srcAccessMask=a;mb.dstAccessMask=z;
  vkCmdPipelineBarrier(cb,src,dst,0,1,&mb,0,nullptr,0,nullptr);
 }
 void between(){barrier(VK_PIPELINE_STAGE_ALL_COMMANDS_BIT,VK_PIPELINE_STAGE_ALL_COMMANDS_BIT,VK_ACCESS_MEMORY_READ_BIT|VK_ACCESS_MEMORY_WRITE_BIT,VK_ACCESS_MEMORY_READ_BIT|VK_ACCESS_MEMORY_WRITE_BIT);}
 void copy(B src,B dst,size_t offSrc,size_t offDst,size_t words){
  need(words&&offSrc*4+words*4<=b[src].bytes&&offDst*4+words*4<=b[dst].bytes);
  VkBufferCopy region{offSrc*4,offDst*4,words*4};vkCmdCopyBuffer(cb,b[src].b,b[dst].b,1,&region);
 }
 void dispatch(size_t idx,std::initializer_list<U> pc,U gx,U gy=1){
  const auto& x=stages[idx];vkCmdBindPipeline(cb,VK_PIPELINE_BIND_POINT_COMPUTE,x.pipe);
  vkCmdBindDescriptorSets(cb,VK_PIPELINE_BIND_POINT_COMPUTE,x.pl,0,1,&x.set,0,nullptr);
  vkCmdPushConstants(cb,x.pl,VK_SHADER_STAGE_COMPUTE_BIT,0,static_cast<U>(pc.size()*4),pc.begin());
  vkCmdDispatch(cb,gx,gy,1);between();
 }
 using Operand=std::pair<Words,Words>;
 // Bounded batch of independent products; scratch reused serially within
 // one submission, no per-stage host I/O. Returns nothing on any refusal.
 std::vector<Words> run(const std::vector<Operand>& in,bool injectRefusal=false){
  need(ready&&!in.empty()&&in.size()<=batchCap);auto d=h.device;
  for(auto& x:in)need(!x.first.empty()&&!x.second.empty()&&x.first.size()<=cap&&x.second.size()<=cap);
  void* mapped=nullptr;vkcheck(vkMapMemory(d,b[Upload].m,0,b[Upload].bytes,0,&mapped),"resident upload");
  auto* up=static_cast<U*>(mapped);
  for(size_t j=0;j<in.size();++j){std::copy(in[j].first.begin(),in[j].first.end(),up+2*cap*j);std::copy(in[j].second.begin(),in[j].second.end(),up+2*cap*j+cap);}
  vkUnmapMemory(d,b[Upload].m);
  vkcheck(vkResetFences(d,1,&fence),"resident reset fence");vkcheck(vkResetCommandBuffer(cb,0),"resident reset command");
  VkCommandBufferBeginInfo bi{VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};bi.flags=VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;vkcheck(vkBeginCommandBuffer(cb,&bi),"resident begin");
  barrier(VK_PIPELINE_STAGE_HOST_BIT,VK_PIPELINE_STAGE_TRANSFER_BIT,VK_ACCESS_HOST_WRITE_BIT,VK_ACCESS_TRANSFER_READ_BIT);
  for(size_t j=0;j<in.size();++j){
   U n=static_cast<U>(in[j].first.size()),m=static_cast<U>(in[j].second.size()),c=n+m-1,cols=c+2,tiles=(n+255)/256,blocks=(cols+255)/256;
   need(blocks<=256);copy(Upload,A,2*cap*j,0,n);copy(Upload,Boperand,2*cap*j+cap,0,m);
   vkCmdFillBuffer(cb,b[Status].b,0,4,0);between();
   dispatch(0,{n,m,c,tiles},(c+63)/64,tiles);
   dispatch(1,{c,tiles},(c+63)/64);
   if(injectRefusal&&j+1==in.size()){vkCmdFillBuffer(cb,b[Coeff].b,12,4,1);between();}
   dispatch(2,{c},(c+63)/64);
   dispatch(3,{c},(cols+63)/64);
   dispatch(4,{cols},blocks);
   dispatch(5,{blocks},1);
   dispatch(6,{cols},(cols+63)/64);
   dispatch(7,{cols},(cols+63)/64);
   copy(Result,Download,0,j*(colCap+2),cols+1);copy(Status,Download,0,j*(colCap+2)+colCap+1,1);between();
  }
  barrier(VK_PIPELINE_STAGE_TRANSFER_BIT,VK_PIPELINE_STAGE_HOST_BIT,VK_ACCESS_TRANSFER_WRITE_BIT,VK_ACCESS_HOST_READ_BIT);
  vkcheck(vkEndCommandBuffer(cb),"resident end");VkSubmitInfo si{VK_STRUCTURE_TYPE_SUBMIT_INFO};si.commandBufferCount=1;si.pCommandBuffers=&cb;
  auto start=std::chrono::steady_clock::now();vkcheck(vkQueueSubmit(h.queue,1,&si,fence),"resident submit");++submissions;
  auto status=vkWaitForFences(d,1,&fence,VK_TRUE,30000000000ULL);
  if(status!=VK_SUCCESS){std::cerr<<"resident fence failure "<<status<<std::endl;std::_Exit(3);}
  submitMs+=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count();
  // Allocate before mapping; unmap before validating to preserve RAII.
  std::vector<Words> out;for(auto& x:in)out.emplace_back(x.first.size()+x.second.size()+2);
  std::array<U,batchCap> flags{};
  vkcheck(vkMapMemory(d,b[Download].m,0,b[Download].bytes,0,&mapped),"resident read");
  auto* down=static_cast<const U*>(mapped);
  for(size_t j=0;j<in.size();++j){auto off=j*(colCap+2);std::copy_n(down+off,out[j].size(),out[j].begin());flags[j]=down[off+colCap+1];}
  vkUnmapMemory(d,b[Download].m);
  for(size_t j=0;j<in.size();++j){
   if(flags[j])throw std::runtime_error("resident coefficient refusal");
   auto& w=out[j];need(w[w.size()-1]==0&&w[w.size()-2]==0);
  }
  return out;
 }
};
