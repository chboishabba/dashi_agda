// Exact NTT/CRT native reference; no GPU or performance promotion.
#define main paper9_integer_model_main
#include "check_pi_gpu_integer_fibres.cpp"
#undef main
#include "pi_gpu_ntt_exact.hpp"
int main(){try{
 using namespace paper9_ntt;checkPrime(p0);checkPrime(p1);
 std::mt19937 rng(369);size_t mont=0,products=0,words=0;
 for(U p:{p0,p1}){Montgomery m(p);
  for(unsigned i=0;i<100000;++i){U a=rng()%p,b=rng()%p;
   need(m.decode(m.product(m.encode(a),m.encode(b)))==mul(a,b,p));++mont;}
 }
 for(size_t n:{1,2,31,255,256,257,513,4096,32768}){
  for(unsigned mode=0;mode<3;++mode){
   size_t m=n==32768?16385:n==4096?4096:257;W a(n),b(m);
   for(auto& v:a)v=mode==0?0u:mode==1?UINT32_MAX:U(rng());
   for(auto& v:b)v=mode==0?0u:mode==1?UINT32_MAX:U(rng());
   auto out=product(a,b);need(readWords(out.data(),out.size())==readWords(a.data(),a.size())*readWords(b.data(),b.size()));
   ++products;words+=out.size();
  }
 }
 bool refused=false;try{(void)product({}, {1});}catch(const std::runtime_error&){refused=true;}need(refused);
 std::cout<<"NTT_CPU_PASS montgomery="<<mont<<" products="<<products<<" words="<<words<<" refusal=1\n";
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
