// Bounded hardware candidate with the original immutable bundle CLI contract.
// No CPU fallback. Both GPU modes retain their existing independent referees.
#define PAPER9_LITERAL_NO_MAIN
#include "check_pi_gpu_literal_joins.cpp"
#include "pi_gpu_resident.hpp"
#include "pi_gpu_ntt_resident.hpp"
#include "pi_gpu_source_tree.hpp"
#include <cstdlib>
static unsigned gpuNumber(const char* raw,unsigned max){
 need(raw&&*raw);std::string s(raw);need(s.find_first_not_of("0123456789")==std::string::npos);
 auto n=std::stoul(s);need(n<=max);return static_cast<unsigned>(n);
}
int main(int argc,char** argv){try{
 if(argc!=5){std::cerr<<"usage: gpu_candidate digits receipt trace --compact-trace-gpu-ntt|--compact-trace-gpu-schoolbook\n";return 2;}
 const char* cutoff=std::getenv("PAPER9_GPU_MAX_CUTOFF");
 unsigned cutoffCap=cutoff?gpuNumber(cutoff,1u<<20):256;
 need(cutoffCap>=2);
 unsigned digits=gpuNumber(argv[1],14*(cutoffCap-1)-1);
 std::string mode=argv[4];need(mode=="--compact-trace-gpu-ntt"||mode=="--compact-trace-gpu-schoolbook");
 const char* dir=std::getenv("PAPER9_GPU_SHADER_DIR");need(dir&&*dir);
 const char* index=std::getenv("PAPER9_GPU_DEVICE");need(index);
 Host h(gpuNumber(index,UINT32_MAX));
 std::string prefix=std::string(dir)+"/";
 auto path=[&](const char* name){return prefix+name+".spv";};
 auto valuation=path("valuation_join_u32");size_t joins=0;
 if(mode=="--compact-trace-gpu-ntt"){
  const char* max=std::getenv("PAPER9_GPU_MAX_WORDS");unsigned words=max?gpuNumber(max,paper9_ntt::maxN/4):4096;
  need(words>=1);U cap=4;while(cap<4*words)cap*=2;
  std::array<std::string,3> names{path("limb_ntt_reverse_u32"),path("limb_ntt_butterfly_u32"),path("limb_ntt_product_u32")};
  std::array<const char*,3> shaders{names[0].c_str(),names[1].c_str(),names[2].c_str()};
  ResidentNTT gpu(h,cap,shaders);
  paper9_gpu_tree::certifyDigits(h,gpu,valuation.c_str(),digits,joins,argv[2],argv[3],cutoffCap);
  std::cout<<"GPU_CANDIDATE backend=ntt joins="<<joins<<" submissions="<<gpu.gpu.submissions<<" payload_bytes="<<gpu.storageBytes<<"\n";
 }else{
  std::array<std::string,9> names{valuation,path("limb_partial_u32"),path("limb_reduce_u32"),path("limb_carry_init_u32"),path("limb_carry_scan_u32"),path("limb_carry_emit_u32"),path("limb_carry_block_u32"),path("limb_carry_offset_u32"),path("limb_refusal_u32")};
  std::array<const char*,9> shaders{};for(size_t i=0;i<names.size();++i)shaders[i]=names[i].c_str();
  ResidentProducts gpu(h);gpu.setup(shaders);
  paper9_gpu_tree::certifyDigits(h,gpu,valuation.c_str(),digits,joins,argv[2],argv[3],cutoffCap);
  std::cout<<"GPU_CANDIDATE backend=schoolbook joins="<<joins<<" submissions="<<gpu.submissions<<"\n";
 }
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
