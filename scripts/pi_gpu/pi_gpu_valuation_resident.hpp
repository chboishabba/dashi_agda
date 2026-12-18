#pragma once
// Reuse the original resident pool; grow only when the ordered support
// exceeds the current capacity. Never replace a live submission.
#include <memory>
struct ResidentValuation {
 Host& h;std::string shader;std::unique_ptr<ResidentProducts> pool;
 size_t capacity=0,allocations=0,submissions=0;
 ResidentValuation(Host& host,const char* path):h(host),shader(path){}
 void reserve(size_t rows){
  if(rows<=capacity)return;
  const auto& lim=h.props.limits;
  size_t limit=std::min<size_t>(lim.maxStorageBufferRange/16,size_t(lim.maxComputeWorkGroupCount[0])*256);
  limit=std::min<size_t>(limit,UINT32_MAX/4);
  need(rows<=limit&&lim.maxComputeWorkGroupSize[0]>=256&&lim.maxComputeWorkGroupInvocations>=256&&lim.maxPushConstantsSize>=4&&lim.maxPerStageDescriptorStorageBuffers>=2&&lim.maxDescriptorSetStorageBuffers>=2);
  size_t next=std::max<size_t>(1,capacity);
  while(next<rows)next=next>limit/2?limit:next*2;
  auto p=std::make_unique<ResidentProducts>(h);auto d=h.device;
  p->buffer(ResidentProducts::A,4*next);p->buffer(ResidentProducts::Result,4*next);
  p->buffer(ResidentProducts::Upload,4*next,true);p->buffer(ResidentProducts::Download,4*next,true);
  VkDescriptorPoolSize ps{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,2};
  VkDescriptorPoolCreateInfo dp{VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO};dp.maxSets=1;dp.poolSizeCount=1;dp.pPoolSizes=&ps;
  vkcheck(vkCreateDescriptorPool(d,&dp,nullptr,&p->pool),"valuation pool");
  p->pipeline(0,shader.c_str(),{ResidentProducts::A,ResidentProducts::Result},1);
  VkCommandPoolCreateInfo ci{VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO};ci.queueFamilyIndex=h.family;ci.flags=VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT;
  vkcheck(vkCreateCommandPool(d,&ci,nullptr,&p->commands),"valuation commands");
  VkCommandBufferAllocateInfo ca{VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO};ca.commandPool=p->commands;ca.level=VK_COMMAND_BUFFER_LEVEL_PRIMARY;ca.commandBufferCount=1;
  vkcheck(vkAllocateCommandBuffers(d,&ca,&p->cb),"valuation command buffer");
  VkFenceCreateInfo fi{VK_STRUCTURE_TYPE_FENCE_CREATE_INFO};vkcheck(vkCreateFence(d,&fi,nullptr,&p->fence),"valuation fence");
  pool=std::move(p);capacity=next;++allocations;
 }
 Words run(const Words& input){
  need(!input.empty()&&input.size()%4==0);reserve(input.size()/4);
  auto& p=*pool;auto d=h.device;U rows=static_cast<U>(input.size()/4);void* m=nullptr;
  Words out(input.size());auto bytes=input.size()*sizeof(U);
  vkcheck(vkMapMemory(d,p.b[ResidentProducts::Upload].m,0,bytes,0,&m),"valuation upload");
  std::memcpy(m,input.data(),bytes);vkUnmapMemory(d,p.b[ResidentProducts::Upload].m);
  vkcheck(vkResetFences(d,1,&p.fence),"valuation reset fence");
  vkcheck(vkResetCommandBuffer(p.cb,0),"valuation reset command");
  VkCommandBufferBeginInfo bi{VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};bi.flags=VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;
  vkcheck(vkBeginCommandBuffer(p.cb,&bi),"valuation begin");
  p.barrier(VK_PIPELINE_STAGE_HOST_BIT,VK_PIPELINE_STAGE_TRANSFER_BIT,VK_ACCESS_HOST_WRITE_BIT,VK_ACCESS_TRANSFER_READ_BIT);
  p.copy(ResidentProducts::Upload,ResidentProducts::A,0,0,input.size());p.between();
  p.dispatch(0,{rows},(rows+255)/256);
  p.copy(ResidentProducts::Result,ResidentProducts::Download,0,0,out.size());
  p.barrier(VK_PIPELINE_STAGE_TRANSFER_BIT,VK_PIPELINE_STAGE_HOST_BIT,VK_ACCESS_TRANSFER_WRITE_BIT,VK_ACCESS_HOST_READ_BIT);
  vkcheck(vkEndCommandBuffer(p.cb),"valuation end");VkSubmitInfo si{VK_STRUCTURE_TYPE_SUBMIT_INFO};si.commandBufferCount=1;si.pCommandBuffers=&p.cb;
  vkcheck(vkQueueSubmit(h.queue,1,&si,p.fence),"valuation submit");++submissions;
  if(vkWaitForFences(d,1,&p.fence,VK_TRUE,30000000000ULL)!=VK_SUCCESS)std::_Exit(3);
  vkcheck(vkMapMemory(d,p.b[ResidentProducts::Download].m,0,bytes,0,&m),"valuation read");
  std::memcpy(out.data(),m,bytes);vkUnmapMemory(d,p.b[ResidentProducts::Download].m);
  return out;
 }
};
