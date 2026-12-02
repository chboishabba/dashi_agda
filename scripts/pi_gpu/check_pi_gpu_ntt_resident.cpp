// Hardware-only full-transform acceptance, using original signed tree.
#define PAPER9_LITERAL_NO_MAIN
#include "check_pi_gpu_literal_joins.cpp"
#include "pi_gpu_resident.hpp"
#include "pi_gpu_ntt_resident.hpp"
#include "pi_gpu_source_tree.hpp"
int main(int argc,char** argv){try{
 if(argc!=7){std::cerr<<"usage: ntt valuation reverse butterfly product device maxWords\n";return 2;}
 Host h(std::stoul(argv[5]));auto maxWords=std::stoul(argv[6]);need(maxWords>=1&&maxWords<=paper9_ntt::maxN/4);
 U cap=4;while(cap<4*maxWords)cap*=2;
 std::array<const char*,3> spv{argv[2],argv[3],argv[4]};
 ResidentNTT gpu(h,cap,spv);std::mt19937 rng(369);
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
  for(size_t i=0;i<inputs.size();++i){
   auto& xy=inputs[i];auto& w=out[i];need(w==paper9_ntt::product(xy.first,xy.second));words+=w.size();++count;
  }
  std::cout<<"NTT_DEVICE_STAGE n="<<n<<" products="<<count<<" submissions="<<gpu.gpu.submissions<<"\n"<<std::flush;
 }
 // Empty and unsupported shape fail before any dispatch, then recover.
 auto before=gpu.gpu.submissions;bool refused=false;
 try{(void)gpu.run({{{7},{9}},{{},{1}}});}catch(const std::runtime_error&){refused=true;}
 need(refused&&gpu.gpu.submissions==before);auto r=gpu.run({{{7},{9}}});need(r[0][0]==63);
 if(maxWords>=256){
  (void)paper9_gpu_tree::run(h,gpu,argv[1],3,19,joins);
  for(unsigned d:{32u,128u,512u})paper9_gpu_tree::certifyDigits(h,gpu,argv[1],d,joins);
 }
 std::cout<<"NTT_DEVICE_PASS products="<<count<<" words="<<words<<" joins="<<joins<<" submissions="<<gpu.gpu.submissions
 <<" chunks="<<gpu.chunks<<" transforms="<<gpu.transforms<<" dispatches="<<gpu.dispatches<<" allocated_payload="<<gpu.storageBytes
 <<" atlas_setup_ms="<<gpu.atlasSetupMs<<" encode_ms="<<gpu.encodeMs<<" transfer_submit_ms="<<gpu.transferSubmitMs<<" crt_ms="<<gpu.crtMs<<" refusal=1 recovery=1\n";
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
