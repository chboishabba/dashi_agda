// Exact staging geometry, not device execution.
#define main paper9_integer_model_main
#include "check_pi_gpu_integer_fibres.cpp"
#undef main
#include "pi_gpu_ntt_exact.hpp"
#include "pi_gpu_ntt_batch.hpp"
using namespace paper9_ntt;
int main(){try{
 std::mt19937 rng(9369);size_t checks=0,slots=0,refusals=0;
 for(U cap:{4u,16u,256u,4096u,131072u}){
  for(unsigned trial=0;trial<1000;++trial){
   std::vector<Shape> shapes;
   for(unsigned i=0,n=1+rng()%16;i<n;++i){
    U length=4;while(length<cap&&rng()%2)length*=2;
    shapes.push_back(shape(W(length/4),W(length/4)));
   }
   auto chunks=packShapes(shapes,cap);size_t index=0;
   for(size_t j=0;j<chunks.size();++j){
    size_t off=0;need(!chunks[j].empty());
    for(auto s:chunks[j]){
     need(s.index==index&&s.n==shapes.at(index).n&&s.offset==off);
     need(4*off+2*s.n<=4*(off+s.n)&&2*off+s.n<=2*(off+s.n));
     off+=s.n;need(off<=cap);++index;++slots;
    }
    if(j+1<chunks.size())need(off+chunks[j+1][0].n>cap);
   }
   need(index==shapes.size());++checks;
  }
 }
 auto reject=[&](auto test){bool failed=false;try{test();}catch(const std::runtime_error&){failed=true;}need(failed);++refusals;};
 reject([&]{packShapes({},16);});
 reject([&]{packShapes({shape(W(1),W(1))},3);});
 reject([&]{packShapes({shape(W(8),W(8))},16);});
 std::cout<<"NTT_BATCH_PASS schedules="<<checks<<" slots="<<slots<<" refusals="<<refusals<<"\n";return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
