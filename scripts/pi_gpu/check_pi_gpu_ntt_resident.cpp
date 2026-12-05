// Hardware-only full-transform acceptance, using original signed tree.
#define PAPER9_LITERAL_NO_MAIN
#include "check_pi_gpu_literal_joins.cpp"
#include "pi_gpu_resident.hpp"
#include "pi_gpu_ntt_resident.hpp"
#include "pi_gpu_ntt_groups.hpp"
#include <cstdlib>
#include "pi_gpu_source_tree.hpp"
int main(int argc,char** argv){try{
 if(argc!=7&&argc!=12&&argc!=14&&argc!=15){std::cerr<<"usage: ntt valuation reverse butterfly product device maxWords [crt refusal init scan emit [block offset]]\n";return 2;}
 unsigned groups=1;if(const char* raw=std::getenv("PAPER9_GPU_NTT_GROUPS"))groups=std::stoul(raw);
 need(groups>=1&&groups<=4);
 Host h(std::stoul(argv[5]),groups);auto maxWords=std::stoul(argv[6]);need(maxWords>=1&&maxWords<=paper9_ntt::maxN/4);
 U cap=4;while(cap<4*maxWords)cap*=2;
 std::array<const char*,3> spv{argv[2],argv[3],argv[4]};
 ResidentNTT gpu(h,cap,spv);
 if(argc>=12)gpu.enableDeviceCRT({argv[7],argv[8],argv[9],argv[10],argv[11]});
 if(argc>=14)gpu.enableHierarchicalCarry({argv[12],argv[13]});
 std::mt19937 rng(369);
 size_t count=0,words=0,joins=0;
 for(size_t n:{size_t(1),size_t(31),size_t(256),size_t(257),size_t(4096),size_t(maxWords)}){
  if(n>maxWords)continue;
  size_t m=std::min(n+1,maxWords);
  std::vector<ResidentNTT::Operand> inputs;
  for(unsigned mode=0;mode<3;++mode){
   Words a(n),b(m);for(auto& v:a)v=mode==0?0u:mode==1?UINT32_MAX:U(rng());
   for(auto& v:b)v=mode==0?0u:mode==1?UINT32_MAX:U(rng());
   inputs.emplace_back(std::move(a),std::move(b));
  }
  auto beforeBatch=gpu.gpu.submissions;
  std::vector<paper9_ntt::Shape> shapes;for(const auto& xy:inputs)shapes.push_back(paper9_ntt::shape(xy.first,xy.second));
  auto expected=paper9_ntt::packShapes(shapes,cap).size();
  auto out=gpu.run(inputs);
  need(gpu.gpu.submissions-beforeBatch==expected);
  gpu.fusedStages=true;auto fused=gpu.run(inputs);need(fused==out&&gpu.fusedDispatches>0);gpu.fusedStages=false;
  for(size_t i=0;i<inputs.size();++i){
   auto& xy=inputs[i];auto& w=out[i];need(w==paper9_ntt::product(xy.first,xy.second));words+=w.size();++count;
  }
  std::cout<<"NTT_DEVICE_STAGE n="<<n<<" products="<<count<<" submissions="<<gpu.gpu.submissions<<"\n"<<std::flush;
 }
 // Force a blocked product past the device's bounded transform capacity.
 // Include a second ordered result and all-max overlap carries.
 gpu.blocked=true;gpu.fusedStages=true;
 if(argc==15)gpu.enableFusedCarry(argv[14]);
 std::vector<ResidentNTT::Operand> blockedInputs{{Words(cap/2+1,UINT32_MAX),Words(3,UINT32_MAX)},{{7},{9}}};
 auto blockOut=gpu.run(blockedInputs);
 if(argc==15){
  auto count=gpu.fusedCarryProducts;
  std::vector<ResidentNTT::Operand> pair{{Words(std::min<size_t>(257,maxWords),UINT32_MAX),Words(std::min<size_t>(258,maxWords),UINT32_MAX)}};
  auto fused=gpu.run(pair);gpu.fusedCarry=false;auto plain=gpu.run(pair);gpu.fusedCarry=true;
  need(fused==plain);if(maxWords>=257)need(gpu.fusedCarryProducts>count);
 }
 for(size_t i=0;i<blockOut.size();++i)need(readWords(blockOut[i].data(),blockOut[i].size())==
  readWords(blockedInputs[i].first.data(),blockedInputs[i].first.size())*readWords(blockedInputs[i].second.data(),blockedInputs[i].second.size()));
 need(gpu.blockedPartials>=3);gpu.blocked=false;
 if(groups>1){
  ResidentNTTGroups parallel(h,cap,spv,groups);
  if(argc>=12)parallel.enableDeviceCRT({argv[7],argv[8],argv[9],argv[10],argv[11]});
  if(argc>=14)parallel.enableHierarchicalCarry({argv[12],argv[13]});
  if(argc==15)parallel.enableFusedCarry(argv[14]);
  parallel.blocked=true;parallel.fusedStages=true;
  auto outputs=parallel.run(blockedInputs);need(outputs==blockOut);
  need(parallel.activeGroups>parallel.waves);
  auto before=parallel.submissions();bool invalid=false;
  try{(void)parallel.run({{{1},{2}},{{},{3}}});}catch(const std::runtime_error&){invalid=true;}
  need(invalid&&before==parallel.submissions()&&parallel.run({{{7},{9}}})[0][0]==63);
  std::cout<<"NTT_GROUP_PASS groups="<<groups<<" waves="<<parallel.waves<<" active_groups="<<parallel.activeGroups<<" payload_bytes="<<parallel.storageBytes()<<"\n"<<std::flush;
 }
 // Empty and unsupported shape fail before any dispatch, then recover.
 auto before=gpu.gpu.submissions;bool refused=false;
 try{(void)gpu.run({{{7},{9}},{{},{1}}});}catch(const std::runtime_error&){refused=true;}
 need(refused&&gpu.gpu.submissions==before);auto r=gpu.run({{{7},{9}}});need(r[0][0]==63);
 if(gpu.deviceCRT){
  bool bad=false;try{(void)gpu.run({{{7},{9}},{{2},{3}}},true);}catch(const std::runtime_error& e){if(std::string(e.what())!="resident CRT coefficient refusal")throw;bad=true;}
  need(bad&&gpu.run({{{7},{9}}})[0][0]==63);
 }
 // Persistent valuation: compare with the original independent device Job.
 ResidentValuation v(h,argv[1]);
 for(U rows:{1u,257u,17u,257u}){
  Words input(size_t(rows)*4);for(auto& x:input)x=rng()%1024;
  auto out=v.run(input);auto oracle=Job(h).run(argv[1],{input},input.size(),{rows},(rows+255)/256,1,256);
  need(out==oracle);
 }
 need(v.allocations==2&&v.submissions==4);
 if(maxWords>=256){
  (void)paper9_gpu_tree::run(h,gpu,argv[1],3,19,joins);
  for(unsigned d:{32u,128u,512u})paper9_gpu_tree::certifyDigits(h,gpu,argv[1],d,joins);
 }
 std::cout<<"NTT_DEVICE_PASS products="<<count<<" words="<<words<<" joins="<<joins<<" submissions="<<gpu.gpu.submissions
 <<" fused_dispatches="<<gpu.fusedDispatches<<" fused_carry_products="<<gpu.fusedCarryProducts<<" hierarchical_carry="<<gpu.hierarchicalCarry<<" carry_prefix_dispatches="<<gpu.carryPrefixDispatches<<" device_crt="<<gpu.deviceCRT<<" device_crt_products="<<gpu.deviceCRTProducts<<" valuation_pool_allocations="<<v.allocations<<" chunks="<<gpu.chunks<<" transforms="<<gpu.transforms<<" dispatches="<<gpu.dispatches<<" allocated_payload="<<gpu.storageBytes
 <<" atlas_setup_ms="<<gpu.atlasSetupMs<<" encode_ms="<<gpu.encodeMs<<" transfer_submit_ms="<<gpu.transferSubmitMs<<" crt_ms="<<gpu.crtMs<<" refusal=1 recovery=1\n";
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
