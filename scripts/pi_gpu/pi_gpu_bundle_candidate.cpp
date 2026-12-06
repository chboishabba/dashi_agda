// Bounded hardware candidate with the original immutable bundle CLI contract.
// No CPU fallback. Both GPU modes retain their existing independent referees.
#define PAPER9_LITERAL_NO_MAIN
#include "check_pi_gpu_literal_joins.cpp"
#include "pi_gpu_resident.hpp"
#include "pi_gpu_ntt_resident.hpp"
#include "pi_gpu_ntt_groups.hpp"
#include "pi_gpu_source_tree.hpp"
#include "pi_gpu_forest_session.hpp"
#include "../pi_p0_prefix_checkpoint.hpp"
#include <fcntl.h>
#include <unistd.h>
#include <filesystem>
#include <cstdlib>
static unsigned gpuNumber(const char* raw,unsigned max){
 need(raw&&*raw);std::string s(raw);need(s.find_first_not_of("0123456789")==std::string::npos);
 auto n=std::stoul(s);need(n<=max);return static_cast<unsigned>(n);
}
template<class Backend>
static void produceForest(Host& h,Backend& gpu,const char* valuation,unsigned cutoffCap,size_t budget,
 const std::vector<unsigned>& depths,const std::filesystem::path& directory,const char* receipt,const char* trace,GPUAdmission admission,bool resume,const char* checkpoint){
 paper9_gpu_tree::ForestSession<Backend> session(h,gpu,valuation,budget,admission);
 using CP=P9::PrefixCheckpoint;
 if(resume&&checkpoint&&std::string(checkpoint)!="-"){
  auto start=std::chrono::steady_clock::now();std::filesystem::path p(checkpoint);
  need(std::filesystem::is_regular_file(std::filesystem::symlink_status(p)));
  auto bytes=std::filesystem::file_size(p);need(bytes<=SIZE_MAX);
  std::ifstream in(p,std::ios::binary);need(bool(in));CP::RestoreStats stats;
  CP::restore(in,session.geometry.arithmetic,size_t(bytes),CP::defaultReplayLimit,CP::ReplayMode::rootAndLedger,&stats);
  std::cout<<"CHECKPOINT_RESTORE cutoff="<<session.geometry.arithmetic.lastN<<" bytes="<<bytes
   <<" entries="<<stats.entries<<" fresh_joins="<<stats.freshJoins<<" reused_joins="<<stats.reusedJoins
   <<" elapsed_ms="<<std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count()
   <<" authority=exact_replay\n"<<std::flush;
 }
 auto syncPath=[](const std::filesystem::path& p,int flags){
  int fd=::open(p.c_str(),flags|O_CLOEXEC);need(fd>=0);
  int ok=::fsync(fd),closed=::close(fd);need(ok==0&&closed==0);
 };
 for(size_t i=0;i<depths.size();++i){
  auto stem=directory/("candidate-"+std::to_string(i));
  auto rp=receipt?std::string(receipt):stem.string()+".receipt";
  auto tp=trace?std::string(trace):stem.string()+".trace";
  auto requests=session.requests,joins=session.upperJoins;auto reused=session.reused;
  auto submissions=session.valuationSubmissions;
  auto t=std::chrono::steady_clock::now();
  session.certify(depths[i],rp.c_str(),tp.c_str(),cutoffCap);
  const auto& a=session.geometry.arithmetic;const auto& c=session.geometry.trace;
  // All snapshots are PRIVATE UNTRUSTED candidates, including exhaustive
  // mode. The publisher copies them only after independent bundle replay.
  if(resume&&CP::canWrite(a)&&a.lastN==session.current.plan->b){
   auto tmp=stem.string()+".checkpoint.tmp",final=stem.string()+".checkpoint";
   {std::ofstream out(tmp,std::ios::binary|std::ios::trunc);need(bool(out));
    CP::write(out,a);out.close();need(bool(out));}
   syncPath(tmp,O_RDONLY);need(!std::filesystem::exists(final));
   std::filesystem::rename(tmp,final);syncPath(directory,O_RDONLY|O_DIRECTORY);
   std::cout<<"CHECKPOINT_SAVED index="<<i<<" cutoff="<<a.lastN<<" bytes="<<std::filesystem::file_size(final)
    <<" independent_replay=pending\n"<<std::flush;
  }
  std::cout<<"GPU_FOREST_SUMMARY index="<<i<<" digits="<<depths[i]<<" cutoff="<<session.current.plan->b
   <<" root_requests="<<session.requests-requests<<" upper_joins="<<session.upperJoins-joins
   <<" reused_merges="<<session.reused-reused<<" valuation_submissions="<<session.valuationSubmissions-submissions
   <<" final_computed="<<a.stats.joins<<" final_reused="<<a.stats.reused
   <<" trace_computed="<<c.computed<<" trace_reused="<<c.reused
   <<" retained="<<session.geometry.retained()<<" budget="<<budget
   <<" elapsed_ms="<<std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-t).count()<<"\n"<<std::flush;
 }
}
int main(int argc,char** argv){try{
 std::string arg=argc>1?argv[1]:"";
 const std::string suffix="-resume";
 bool resume=arg.rfind("--session-",0)==0&&arg.size()>suffix.size()&&arg.compare(arg.size()-suffix.size(),suffix.size(),suffix)==0;
 if(resume)arg.resize(arg.size()-suffix.size());
 const bool session=argc>=(resume?6:5)&&(arg=="--session-gpu-ntt-forest"||arg=="--session-gpu-schoolbook-forest"||
  arg=="--session-gpu-ntt-device-forest-replay"||arg=="--session-gpu-ntt-forest-replay"||arg=="--session-gpu-schoolbook-forest-replay");
 if((resume&&!session)||(!session&&argc!=5)){std::cerr<<"usage: gpu_candidate digits receipt trace --compact-trace-gpu-ntt|--compact-trace-gpu-schoolbook|--compact-trace-gpu-ntt-forest|--compact-trace-gpu-schoolbook-forest|--compact-trace-gpu-ntt-device|--compact-trace-gpu-ntt-replay|--compact-trace-gpu-schoolbook-replay|--compact-trace-gpu-ntt-device-replay; --session-gpu-{ntt,schoolbook}-forest NEW_DIRECTORY RETAINED_BYTES digits...\n";return 2;}
 const char* cutoff=std::getenv("PAPER9_GPU_MAX_CUTOFF");
 unsigned cutoffCap=cutoff?gpuNumber(cutoff,1u<<20):256;
 need(cutoffCap>=2);
 unsigned digitLimit=14*(cutoffCap-1)-1;
 std::string mode=session?std::string("--compact-trace-")+arg.substr(10):argv[4];
 // The session flag prefix is "--session-" (10 bytes).
 bool deviceCRT=mode=="--compact-trace-gpu-ntt-device"||mode=="--compact-trace-gpu-ntt-device-replay"||mode=="--compact-trace-gpu-ntt-device-forest-replay";
 bool forestReplay=mode=="--compact-trace-gpu-ntt-device-forest-replay"||mode=="--compact-trace-gpu-ntt-forest-replay"||mode=="--compact-trace-gpu-schoolbook-forest-replay";
 bool replay=forestReplay||mode=="--compact-trace-gpu-ntt-device-replay"||mode=="--compact-trace-gpu-ntt-replay"||mode=="--compact-trace-gpu-schoolbook-replay";
 auto admission=replay?GPUAdmission::independentReplay:GPUAdmission::exhaustive;
 bool forest=forestReplay||mode=="--compact-trace-gpu-ntt-forest"||mode=="--compact-trace-gpu-schoolbook-forest";
 bool ntt=deviceCRT||mode=="--compact-trace-gpu-ntt-forest-replay"||mode=="--compact-trace-gpu-ntt-replay"||mode=="--compact-trace-gpu-ntt"||mode=="--compact-trace-gpu-ntt-forest";
 need(deviceCRT||replay||forest||mode=="--compact-trace-gpu-ntt"||mode=="--compact-trace-gpu-schoolbook");
 std::vector<unsigned> depths;std::filesystem::path directory;
 size_t budget=64u*1024u*1024u;
 if(session){
  need(forest);budget=gpuNumber(argv[3],UINT32_MAX);
  for(int i=resume?5:4;i<argc;++i)depths.push_back(gpuNumber(argv[i],digitLimit));
  directory=argv[2];need(std::filesystem::create_directory(directory));
 }else depths.push_back(gpuNumber(argv[1],digitLimit));
 unsigned digits=depths.front();
 const char* dir=std::getenv("PAPER9_GPU_SHADER_DIR");need(dir&&*dir);
 const char* index=std::getenv("PAPER9_GPU_DEVICE");need(index);
 unsigned groups=1;
 if(ntt)if(const char* raw=std::getenv("PAPER9_GPU_NTT_GROUPS"))groups=gpuNumber(raw,4);
 need(groups>=1);
 Host h(gpuNumber(index,UINT32_MAX),groups);
 std::string prefix=std::string(dir)+"/";
 auto path=[&](const char* name){return prefix+name+".spv";};
 auto valuation=path("valuation_join_u32");size_t joins=0;
 if(ntt){
  const char* max=std::getenv("PAPER9_GPU_MAX_WORDS");unsigned words=max?gpuNumber(max,paper9_ntt::maxN/4):4096;
  need(words>=1);U cap=4;while(cap<4*words)cap*=2;
  std::array<std::string,3> names{path("limb_ntt_reverse_u32"),path("limb_ntt_butterfly_u32"),path("limb_ntt_product_u32")};
  std::array<const char*,3> shaders{names[0].c_str(),names[1].c_str(),names[2].c_str()};
  // Keep the single-lane original path by default; opt-in queues use
  // the same source recurrence and blocked product chart.
  auto execute=[&](auto& gpu){gpu.admission=admission;
  if(const char* raw=std::getenv("PAPER9_GPU_FUSED_NTT")){need(std::string(raw)=="0"||std::string(raw)=="1");gpu.fusedStages=std::string(raw)=="1";}
  const char* blockMode=std::getenv("PAPER9_GPU_BLOCKED_NTT");
  if(blockMode){need(std::string(blockMode)=="0"||std::string(blockMode)=="1");gpu.blocked=std::string(blockMode)=="1";}
  if(deviceCRT){
   std::array<std::string,5> crt{path("limb_ntt_crt_group_u32"),path("limb_refusal_u32"),path("limb_carry_init_u32"),path("limb_carry_scan_u32"),path("limb_carry_emit_u32")};
   std::array<const char*,5> shaderPaths{};for(size_t i=0;i<crt.size();++i)shaderPaths[i]=crt[i].c_str();
   gpu.enableDeviceCRT(shaderPaths);
   auto block=path("limb_carry_block_u32"),offset=path("limb_carry_offset_u32");
   gpu.enableHierarchicalCarry({block.c_str(),offset.c_str()});
   if(const char* raw=std::getenv("PAPER9_GPU_FUSED_CARRY")){
    need(std::string(raw)=="0"||std::string(raw)=="1");
    if(std::string(raw)=="1"){auto emit=path("limb_carry_emit_blocks_u32");gpu.enableFusedCarry(emit.c_str());}
   }
  }
  if(forest)produceForest(h,gpu,valuation.c_str(),cutoffCap,budget,depths,directory,session?nullptr:argv[2],session?nullptr:argv[3],admission,resume,resume?argv[4]:nullptr);
  else paper9_gpu_tree::certifyDigits(h,gpu,valuation.c_str(),digits,joins,argv[2],argv[3],cutoffCap,admission);
  };
  if(groups==1){
   ResidentNTT gpu(h,cap,shaders);execute(gpu);
   std::cout<<"GPU_CANDIDATE backend=ntt joins="<<joins<<" submissions="<<gpu.gpu.submissions<<" fused_dispatches="<<gpu.fusedDispatches<<" fused_carry_products="<<gpu.fusedCarryProducts<<" device_crt_products="<<gpu.deviceCRTProducts<<" carry_prefix_dispatches="<<gpu.carryPrefixDispatches<<" blocked_partials="<<gpu.blockedPartials<<" blocked_batches="<<gpu.blockedBatches<<" payload_bytes="<<gpu.storageBytes<<" groups=1\n";
  }else{
   ResidentNTTGroups gpu(h,cap,shaders,groups);execute(gpu);
   std::cout<<"GPU_CANDIDATE backend=ntt joins="<<joins<<" submissions="<<gpu.submissions()<<" fused_dispatches="<<gpu.fusedDispatches()<<" fused_carry_products="<<gpu.fusedCarryProducts()<<" device_crt_products="<<gpu.deviceCRTProducts()<<" carry_prefix_dispatches="<<gpu.carryPrefixDispatches()<<" blocked_partials="<<gpu.blockedPartials<<" blocked_batches="<<gpu.blockedBatches<<" payload_bytes="<<gpu.storageBytes()<<" groups="<<groups<<" group_waves="<<gpu.waves<<" active_groups="<<gpu.activeGroups<<"\n";
  }
 }else{
  std::array<std::string,9> names{valuation,path("limb_partial_u32"),path("limb_reduce_u32"),path("limb_carry_init_u32"),path("limb_carry_scan_u32"),path("limb_carry_emit_u32"),path("limb_carry_block_u32"),path("limb_carry_offset_u32"),path("limb_refusal_u32")};
  std::array<const char*,9> shaders{};for(size_t i=0;i<names.size();++i)shaders[i]=names[i].c_str();
  ResidentProducts gpu(h);gpu.setup(shaders);
  if(forest)produceForest(h,gpu,valuation.c_str(),cutoffCap,budget,depths,directory,session?nullptr:argv[2],session?nullptr:argv[3],admission,resume,resume?argv[4]:nullptr);
  else paper9_gpu_tree::certifyDigits(h,gpu,valuation.c_str(),digits,joins,argv[2],argv[3],cutoffCap,admission);
  std::cout<<"GPU_CANDIDATE backend=schoolbook joins="<<joins<<" submissions="<<gpu.submissions<<"\n";
 }
 if(replay)std::cout<<"GPU_ADMISSION policy=independent_replay_pending\n";
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
