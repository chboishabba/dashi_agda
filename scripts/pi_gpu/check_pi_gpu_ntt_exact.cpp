// Exact NTT/CRT native reference; no GPU or performance promotion.
#define main paper9_integer_model_main
#include "check_pi_gpu_integer_fibres.cpp"
#undef main
#include "pi_gpu_ntt_exact.hpp"
#include "pi_gpu_ntt_batch.hpp"
#include "pi_gpu_ntt_blocked.hpp"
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
 size_t blockedCount=0,blockedTiles=0;
 for(U cap:{4u,16u,64u,256u})for(size_t n:{1,7,31,65})for(size_t m:{1,9,33,67}){
  std::vector<BlockOperand> inputs;
  for(unsigned mode=0;mode<3;++mode){
   W a(n),b(m);for(auto& v:a)v=mode==0?0u:mode==1?UINT32_MAX:U(rng());
   for(auto& v:b)v=mode==0?0u:mode==1?UINT32_MAX:U(rng());
   inputs.emplace_back(std::move(a),std::move(b));
  }
  BlockStats stats;auto out=blockedProducts(inputs,cap,7,[&](const auto& pairs){
   std::vector<W> res;for(const auto& p:pairs){need(shape(p.first,p.second).n<=cap);res.push_back(product(p.first,p.second));}
   return res;},stats);
  for(size_t i=0;i<out.size();++i){
   need(readWords(out[i].data(),out[i].size())==readWords(inputs[i].first.data(),n)*readWords(inputs[i].second.data(),m));++blockedCount;
  }
  blockedTiles+=stats.partials;
 }
 bool badBlock=false;size_t calls=0;BlockStats blockedStats;
 try{(void)blockedProducts({{{1},{2}},{{},{3}}},16,7,[&](const auto&){++calls;return std::vector<W>{};},blockedStats);}catch(const std::runtime_error&){badBlock=true;}
 need(badBlock&&!calls);
 std::cout<<"NTT_BLOCKED_CPU_PASS products="<<blockedCount<<" partials="<<blockedTiles<<" refusal=1\n";
 // Test the exact production chart with mixed and maximum shapes.
 size_t slots=0,chunkCount=0;
 for(U cap=4;cap<=maxN;cap*=2)for(unsigned trial=0;trial<256;++trial){
  std::vector<Shape> shapes;for(unsigned j=0;j<1+trial%16;++j){
   U n=4;while(n<cap&&(rng()&1u))n*=2;
   if(trial%7==0)n=cap;
   shapes.push_back({0,0,n,0});
  }
  auto chunks=packShapes(shapes,cap);size_t index=0;
  for(const auto& chunk:chunks){
   size_t used=0;need(!chunk.empty());
   for(const auto& slot:chunk){
    need(slot.index==index&&slot.offset==used&&slot.n==shapes[index].n);
    used+=slot.n;need(used<=cap);++index;++slots;
   }
   if(index<shapes.size())need(shapes[index].n>cap-used);
   ++chunkCount;
  }
  need(index==shapes.size());
 }
 bool invalid=false;try{(void)packShapes({{0,0,4,0},{0,0,8,0}},4);}catch(const std::runtime_error&){invalid=true;}need(invalid);
 std::cout<<"NTT_BATCH_CPU_PASS slots="<<slots<<" chunks="<<chunkCount<<" refusal=1\n";
 bool refused=false;try{(void)product({}, {1});}catch(const std::runtime_error&){refused=true;}need(refused);
 std::cout<<"NTT_CPU_PASS montgomery="<<mont<<" products="<<products<<" words="<<words<<" refusal=1\n";
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
