// Native Vulkan integer-fibre acceptance. Reuses the dashiCORE convention
// of explicit device/queue selection, coherent host buffers, fence and readback.
// Source only until the real device runner is executed. No CPU fallback.
#define main paper9_cpu_fibre_referee_main
#include "check_pi_gpu_integer_fibres.cpp"
#undef main
#include "pi_carry_prefix_model.hpp"
#include <vulkan/vulkan.h>
#include <fstream>
#include <cstring>
#include <cstdlib>
#include <chrono>
static void vkcheck(VkResult r,const char* msg){if(r!=VK_SUCCESS)throw std::runtime_error(std::string(msg)+": "+std::to_string(r));}
using Words=std::vector<U>;
struct Host {
 VkInstance instance{};VkPhysicalDevice physical{};VkDevice device{};VkQueue queue{};uint32_t family=0;std::vector<VkQueue> computeQueues;
 VkPhysicalDeviceProperties props{};VkPhysicalDeviceMemoryProperties memory{};
 explicit Host(unsigned index,unsigned queues=1){
  need(queues>=1&&queues<=4);
  VkApplicationInfo ai{VK_STRUCTURE_TYPE_APPLICATION_INFO};ai.pApplicationName="Paper9 exact integer fibres";ai.apiVersion=VK_API_VERSION_1_1;
  VkInstanceCreateInfo ci{VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO};ci.pApplicationInfo=&ai;
  vkcheck(vkCreateInstance(&ci,nullptr,&instance),"instance");
  uint32_t n=0;vkcheck(vkEnumeratePhysicalDevices(instance,&n,nullptr),"devices");std::vector<VkPhysicalDevice> p(n);
  vkcheck(vkEnumeratePhysicalDevices(instance,&n,p.data()),"devices");need(index<n);physical=p[index];vkGetPhysicalDeviceProperties(physical,&props);
  need(props.deviceType==VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU||props.deviceType==VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU);
  vkGetPhysicalDeviceMemoryProperties(physical,&memory);uint32_t count=0;vkGetPhysicalDeviceQueueFamilyProperties(physical,&count,nullptr);std::vector<VkQueueFamilyProperties> families(count);vkGetPhysicalDeviceQueueFamilyProperties(physical,&count,families.data());
  while(family<count&&(!(families[family].queueFlags&VK_QUEUE_COMPUTE_BIT)||families[family].queueCount<queues))++family;
  need(family<count);
  std::vector<float> priorities(queues,1.0f);VkDeviceQueueCreateInfo qi{VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO};
  qi.queueFamilyIndex=family;qi.queueCount=queues;qi.pQueuePriorities=priorities.data();
  VkDeviceCreateInfo di{VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO};di.queueCreateInfoCount=1;di.pQueueCreateInfos=&qi;vkcheck(vkCreateDevice(physical,&di,nullptr,&device),"device");computeQueues.resize(queues);for(unsigned i=0;i<queues;++i)vkGetDeviceQueue(device,family,i,&computeQueues[i]);queue=computeQueues.front();
  std::cout<<"device="<<props.deviceName<<" vendor="<<props.vendorID<<" device_id="<<props.deviceID<<" driver="<<props.driverVersion<<"\n";
 }
 ~Host(){if(device)vkDestroyDevice(device,nullptr);if(instance)vkDestroyInstance(instance,nullptr);}
 Host(const Host&)=delete;Host& operator=(const Host&)=delete;
 uint32_t type(uint32_t bits)const{
  for(uint32_t i=0;i<memory.memoryTypeCount;++i)if((bits&(1u<<i))&&(memory.memoryTypes[i].propertyFlags&(VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT|VK_MEMORY_PROPERTY_HOST_COHERENT_BIT))==(VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT|VK_MEMORY_PROPERTY_HOST_COHERENT_BIT))return i;
  throw std::runtime_error("no coherent storage memory");
 }
};
struct Job {
 Host& h;struct Buffer{VkBuffer b{};VkDeviceMemory m{};VkDeviceSize bytes{};};std::vector<Buffer> buffers;
 VkShaderModule shader{};VkDescriptorSetLayout layout{};VkPipelineLayout pipeLayout{};VkPipeline pipe{};VkDescriptorPool pool{};VkCommandPool commands{};VkFence fence{};
 explicit Job(Host& host):h(host){}
 ~Job(){
  auto d=h.device;if(fence)vkDestroyFence(d,fence,nullptr);if(commands)vkDestroyCommandPool(d,commands,nullptr);
  if(pipe)vkDestroyPipeline(d,pipe,nullptr);if(pool)vkDestroyDescriptorPool(d,pool,nullptr);if(pipeLayout)vkDestroyPipelineLayout(d,pipeLayout,nullptr);if(layout)vkDestroyDescriptorSetLayout(d,layout,nullptr);if(shader)vkDestroyShaderModule(d,shader,nullptr);
  for(auto& b:buffers){if(b.b)vkDestroyBuffer(d,b.b,nullptr);if(b.m)vkFreeMemory(d,b.m,nullptr);}
 }
 void buffer(const Words& words){
  need(!words.empty()&&words.size()<=h.props.limits.maxStorageBufferRange/sizeof(U));
  buffers.emplace_back();auto& b=buffers.back();b.bytes=words.size()*sizeof(U);
  VkBufferCreateInfo ci{VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO};ci.size=b.bytes;ci.usage=VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;ci.sharingMode=VK_SHARING_MODE_EXCLUSIVE;
  vkcheck(vkCreateBuffer(h.device,&ci,nullptr,&b.b),"buffer");VkMemoryRequirements req{};vkGetBufferMemoryRequirements(h.device,b.b,&req);
  VkMemoryAllocateInfo ai{VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO};ai.allocationSize=req.size;ai.memoryTypeIndex=h.type(req.memoryTypeBits);
  vkcheck(vkAllocateMemory(h.device,&ai,nullptr,&b.m),"memory");vkcheck(vkBindBufferMemory(h.device,b.b,b.m,0),"bind");
  void* dst=nullptr;vkcheck(vkMapMemory(h.device,b.m,0,b.bytes,0,&dst),"map input");std::memcpy(dst,words.data(),b.bytes);vkUnmapMemory(h.device,b.m);
 }
 Words run(const char* spv,const std::vector<Words>& input,size_t outputWords,const Words& push,uint32_t gx,uint32_t gy,uint32_t localX){
  auto d=h.device;need(gx&&gy&&gx<=h.props.limits.maxComputeWorkGroupCount[0]&&gy<=h.props.limits.maxComputeWorkGroupCount[1]);
  need(localX<=h.props.limits.maxComputeWorkGroupSize[0]&&localX<=h.props.limits.maxComputeWorkGroupInvocations&&push.size()*4<=h.props.limits.maxPushConstantsSize);
  need(outputWords&&outputWords<=h.props.limits.maxStorageBufferRange/4);
  for(const auto& in:input)buffer(in);buffer(Words(outputWords,0xdeadbeefu));
  std::ifstream f(spv,std::ios::binary|std::ios::ate);need(bool(f));auto length=static_cast<std::streamoff>(f.tellg());need(length>0&&length%4==0&&length<=16*1024*1024);Words code(static_cast<size_t>(length)/4);f.seekg(0);f.read(reinterpret_cast<char*>(code.data()),length);need(bool(f)&&code[0]==0x07230203u);
  VkShaderModuleCreateInfo sm{VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO};sm.codeSize=code.size()*4;sm.pCode=code.data();vkcheck(vkCreateShaderModule(d,&sm,nullptr,&shader),"shader");
  uint32_t n=static_cast<uint32_t>(buffers.size());std::vector<VkDescriptorSetLayoutBinding> bindings(n);
  for(uint32_t i=0;i<n;++i){bindings[i].binding=i;bindings[i].descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;bindings[i].descriptorCount=1;bindings[i].stageFlags=VK_SHADER_STAGE_COMPUTE_BIT;}
  VkDescriptorSetLayoutCreateInfo li{VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO};li.bindingCount=n;li.pBindings=bindings.data();vkcheck(vkCreateDescriptorSetLayout(d,&li,nullptr,&layout),"descriptor layout");
  VkPushConstantRange range{VK_SHADER_STAGE_COMPUTE_BIT,0,static_cast<uint32_t>(push.size()*4)};
  VkPipelineLayoutCreateInfo pi{VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO};pi.setLayoutCount=1;pi.pSetLayouts=&layout;pi.pushConstantRangeCount=1;pi.pPushConstantRanges=&range;
  vkcheck(vkCreatePipelineLayout(d,&pi,nullptr,&pipeLayout),"pipeline layout");
  VkComputePipelineCreateInfo cp{VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO};cp.layout=pipeLayout;cp.stage.sType=VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO;cp.stage.stage=VK_SHADER_STAGE_COMPUTE_BIT;cp.stage.module=shader;cp.stage.pName="main";vkcheck(vkCreateComputePipelines(d,VK_NULL_HANDLE,1,&cp,nullptr,&pipe),"pipeline");
  VkDescriptorPoolSize ps{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,n};VkDescriptorPoolCreateInfo dp{VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO};dp.maxSets=1;dp.poolSizeCount=1;dp.pPoolSizes=&ps;vkcheck(vkCreateDescriptorPool(d,&dp,nullptr,&pool),"pool");
  VkDescriptorSetAllocateInfo da{VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO};da.descriptorPool=pool;da.descriptorSetCount=1;da.pSetLayouts=&layout;VkDescriptorSet set{};vkcheck(vkAllocateDescriptorSets(d,&da,&set),"descriptor set");
  std::vector<VkDescriptorBufferInfo> infos(n);std::vector<VkWriteDescriptorSet> writes(n);
  for(uint32_t i=0;i<n;++i){infos[i]={buffers[i].b,0,buffers[i].bytes};writes[i].sType=VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET;writes[i].dstSet=set;writes[i].dstBinding=i;writes[i].descriptorCount=1;writes[i].descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;writes[i].pBufferInfo=&infos[i];}
  vkUpdateDescriptorSets(d,n,writes.data(),0,nullptr);
  VkCommandPoolCreateInfo pci{VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO};pci.queueFamilyIndex=h.family;vkcheck(vkCreateCommandPool(d,&pci,nullptr,&commands),"command pool");
  VkCommandBufferAllocateInfo ca{VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO};ca.commandPool=commands;ca.level=VK_COMMAND_BUFFER_LEVEL_PRIMARY;ca.commandBufferCount=1;VkCommandBuffer cb{};vkcheck(vkAllocateCommandBuffers(d,&ca,&cb),"command buffer");
  VkCommandBufferBeginInfo begin{VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};begin.flags=VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;vkcheck(vkBeginCommandBuffer(cb,&begin),"begin");
  VkMemoryBarrier before{VK_STRUCTURE_TYPE_MEMORY_BARRIER};before.srcAccessMask=VK_ACCESS_HOST_WRITE_BIT;before.dstAccessMask=VK_ACCESS_SHADER_READ_BIT|VK_ACCESS_SHADER_WRITE_BIT;
  vkCmdPipelineBarrier(cb,VK_PIPELINE_STAGE_HOST_BIT,VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,0,1,&before,0,nullptr,0,nullptr);
  vkCmdBindPipeline(cb,VK_PIPELINE_BIND_POINT_COMPUTE,pipe);vkCmdBindDescriptorSets(cb,VK_PIPELINE_BIND_POINT_COMPUTE,pipeLayout,0,1,&set,0,nullptr);
  vkCmdPushConstants(cb,pipeLayout,VK_SHADER_STAGE_COMPUTE_BIT,0,range.size,push.data());vkCmdDispatch(cb,gx,gy,1);
  VkMemoryBarrier after{VK_STRUCTURE_TYPE_MEMORY_BARRIER};after.srcAccessMask=VK_ACCESS_SHADER_WRITE_BIT;after.dstAccessMask=VK_ACCESS_HOST_READ_BIT;
  vkCmdPipelineBarrier(cb,VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,VK_PIPELINE_STAGE_HOST_BIT,0,1,&after,0,nullptr,0,nullptr);vkcheck(vkEndCommandBuffer(cb),"end");
  VkFenceCreateInfo fi{VK_STRUCTURE_TYPE_FENCE_CREATE_INFO};vkcheck(vkCreateFence(d,&fi,nullptr,&fence),"fence");VkSubmitInfo submit{VK_STRUCTURE_TYPE_SUBMIT_INFO};submit.commandBufferCount=1;submit.pCommandBuffers=&cb;vkcheck(vkQueueSubmit(h.queue,1,&submit,fence),"submit");
  auto status=vkWaitForFences(d,1,&fence,VK_TRUE,30000000000ULL);
  if(status!=VK_SUCCESS){std::cerr<<"fence did not establish completion: "<<status<<std::endl;std::_Exit(3);}
  Words result(outputWords);void* src=nullptr;auto& b=buffers.back();vkcheck(vkMapMemory(d,b.m,0,b.bytes,0,&src),"readback");std::memcpy(result.data(),src,b.bytes);vkUnmapMemory(d,b.m);return result;
 }
};

// Reused by the original synthetic referee and literal source joins.
// Bounded correctness-first dispatch, with independent stage readback.
static Z deviceProductWords(Host& h,const std::array<const char*,6>& spv,const Words& a,const Words& b,size_t& partials){
 need(!a.empty()&&!b.empty()&&a.size()<=4096&&b.size()<=4096);
 U n=static_cast<U>(a.size()),m=static_cast<U>(b.size());
  U coeff=n+m-1,tiles=(n+255)/256;auto out=Job(h).run(spv[1],{a,b},size_t(coeff)*tiles*4,{n,m,coeff,tiles},(coeff+63)/64,tiles,64);
  Z z=0;for(U k=0;k<coeff;++k){Z c=0;for(U t=0;t<tiles;++t){auto p=partial(a,b,k,t);auto at=(size_t(k)*tiles+t)*4;need(std::equal(p.begin(),p.end(),out.begin()+at)&&out[at+2]<256&&out[at+3]==0);c+=readWords(out.data()+at,3);++partials;}z+=c<<(32*k);}
  need(z==readWords(a.data(),n)*readWords(b.data(),m));
  auto coefficients=Job(h).run(spv[2],{out},size_t(coeff)*4,{coeff,tiles},(coeff+63)/64,1,64);
  for(U k=0;k<coeff;++k){auto v=paper9_carry::reduce(out,k,tiles);need(v[3]==0&&std::equal(v.begin(),v.end(),coefficients.begin()+4*k));}
  U columns=coeff+2;
  auto scanned=Job(h).run(spv[3],{coefficients},size_t(columns)*4,{coeff},(columns+63)/64,1,64);
  std::vector<V> expected(columns),next(columns);
  for(U i=0;i<columns;++i){expected[i]=paper9_carry::init(coefficients,i);need(std::equal(expected[i].begin(),expected[i].end(),scanned.begin()+4*i));}
  for(U stride=1;stride<columns;stride*=2){
   scanned=Job(h).run(spv[4],{scanned},size_t(columns)*4,{columns,stride},(columns+63)/64,1,64);
   for(U i=0;i<columns;++i){next[i]=i<stride?expected[i]:paper9_carry::compose(expected[i],expected[i-stride]);need(std::equal(next[i].begin(),next[i].end(),scanned.begin()+4*i));}
   expected.swap(next);
  }
  auto words=Job(h).run(spv[5],{scanned},size_t(columns)+1,{columns},(columns+63)/64,1,64);
  need(words==paper9_carry::carry(coefficients)&&words[n+m]==0&&words[n+m+1]==0&&readWords(words.data(),words.size())==z);

 return readWords(words.data(),words.size());
}

int main(int argc,char** argv){try{
 if(argc!=8){std::cerr<<"usage: gpu_referee valuation.spv limb.spv reduce.spv init.spv scan.spv emit.spv device_index\n";return 2;}
 std::array<const char*,6> spv{argv[1],argv[2],argv[3],argv[4],argv[5],argv[6]};
 Host h(std::stoul(argv[7]));std::mt19937 rng(369);constexpr U count=100000;Words exponents(count*4);for(auto& x:exponents)x=rng();
 auto start=std::chrono::steady_clock::now();auto result=Job(h).run(argv[1],{exponents},exponents.size(),{count},(count+255)/256,1,256);size_t over=0;
 for(U i=0;i<count;++i){V x;std::copy_n(exponents.begin()+4*i,4,x.begin());auto y=valuation(x);need(std::equal(y.begin(),y.end(),result.begin()+4*i));over+=y[3];}
 size_t products=0,partials=0;
 for(U n:{1u,255u,256u,257u,513u})for(U m:{1u,257u})for(unsigned mode=0;mode<3;++mode){
  Words a(n),b(m);for(auto& x:a)x=mode==0?0u:mode==1?UINT32_MAX:U(rng());for(auto& x:b)x=mode==0?0u:mode==1?UINT32_MAX:U(rng());
  (void)deviceProductWords(h,spv,a,b,partials);
  ++products;
 }
 std::cout<<"GPU_PASS valuation_checks="<<count<<" overflow_refusals="<<over<<" partial_checks="<<partials<<" exact_products="<<products<<" wall_seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 1;}}
