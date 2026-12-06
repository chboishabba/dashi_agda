// CPU-only proof regression of hierarchical ordered scan, not device acceptance.
#define main paper9_integer_model_main
#include "check_pi_gpu_integer_fibres.cpp"
#undef main
#include "pi_carry_prefix_model.hpp"
static std::vector<V> blockScan(const std::vector<V>& in,std::vector<V>& sums){
 std::vector<V> out(in.size());sums.clear();
 for(size_t b=0;b<in.size();b+=256){
  std::array<V,256> a{},next{};
  size_t count=std::min(size_t(256),in.size()-b);
  for(size_t i=0;i<256;++i)a[i]=i<count?in[b+i]:V{0,0,1,2};
  for(size_t s=1;s<256;s*=2){
   for(size_t i=0;i<256;++i)next[i]=i<s?a[i]:paper9_carry::compose(a[i],a[i-s]);
   a.swap(next);
  }
  std::copy_n(a.begin(),count,out.begin()+b);sums.push_back(a[count-1]);
 }
 return out;
}
int main(){try{
 std::mt19937 rng(369);size_t columns=0,cases=0;
 for(size_t n:{1,2,63,64,255,256,257,511,512,513,4095,4096,8193}){
  for(int mode=0;mode<8;++mode){
   std::vector<V> in(n);
   for(auto& f:in)f={U(rng()),U(rng()%3),U(rng()%3),U(rng()%3)};
   if(mode==0)for(size_t i=0;i<n;++i)in[i]={U(i),U(i%3),U(i%3),U(i%3)};
   std::vector<V> sums,ignored;auto local=blockScan(in,sums);
   need(sums.size()<=256);auto prefix=blockScan(sums,ignored);
   V running{0,0,1,2};
   for(size_t i=0;i<n;++i){
    running=paper9_carry::compose(in[i],running);
    V actual=i<256?local[i]:paper9_carry::compose(local[i],prefix[i/256-1]);
    need(actual==running);++columns;
   }++cases;
  }
 }
 for(size_t n:{1,255,256,257,4096,8191}){
  std::vector<U> coeff(n*4);Z ref=0;
  for(size_t i=0;i<n;++i){for(size_t j=0;j<3;++j)coeff[4*i+j]=rng();ref+=readWords(coeff.data()+4*i,3)<<(32*i);}
  auto baseline=paper9_carry::carry(coeff);
  std::vector<V> in(n+2),sums,ignored;for(size_t i=0;i<in.size();++i)in[i]=paper9_carry::init(coeff,i);
  auto local=blockScan(in,sums),prefix=blockScan(sums,ignored);
  for(size_t i=256;i<local.size();++i)local[i]=paper9_carry::compose(local[i],prefix[i/256-1]);
  std::vector<U> words(in.size()+1);for(size_t i=0;i<in.size();++i)words[i]=local[i][0]+(i?local[i-1][1]:0);
  words.back()=local.back()[1];need(words==baseline&&readWords(words.data(),words.size())==ref);
  columns+=in.size();++cases;
 }
 std::cout<<"BLOCK_SCAN_CPU_PASS cases="<<cases<<" columns="<<columns<<"\n";
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
