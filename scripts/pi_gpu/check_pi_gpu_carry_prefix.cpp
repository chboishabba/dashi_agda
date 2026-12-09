#define main paper9_original_fibre_main
#include "check_pi_gpu_integer_fibres.cpp"
#undef main
#include "pi_carry_prefix_model.hpp"
int main(){try{
 std::mt19937 rng(9369);size_t products=0,coefficients=0,partials=0,columns=0,arbitrary=0;
 using paper9_carry::Words;
 for(size_t n:{1,2,31,255,256,257,513})for(size_t m:{1,3,63,255,257})for(int mode=0;mode<3;++mode){
  Words a(n),b(m),in,coeff;
  for(auto& x:a)x=mode==0?0u:mode==1?UINT32_MAX:U(rng());
  for(auto& x:b)x=mode==0?0u:mode==1?UINT32_MAX:U(rng());
  size_t count=n+m-1,tiles=(n+255)/256;
  for(size_t k=0;k<count;++k)for(size_t t=0;t<tiles;++t){auto v=partial(a,b,k,t);in.insert(in.end(),v.begin(),v.end());++partials;}
  for(size_t k=0;k<count;++k){auto v=paper9_carry::reduce(in,k,tiles);need(v[3]==0);Z reference=0;for(size_t t=0;t<tiles;++t)reference+=readWords(in.data()+(k*tiles+t)*4,3);need(readWords(v.data(),3)==reference);coeff.insert(coeff.end(),v.begin(),v.end());++coefficients;}
  auto out=paper9_carry::carry(coeff);need(out.size()==n+m+2&&out[n+m]==0&&out[n+m+1]==0);
  need(readWords(out.data(),out.size())==readWords(a.data(),n)*readWords(b.data(),m));++products;columns+=count+2;
 }
 // Dense arbitrary coefficient streams stress every carry state, not just
 // actual schoolbook coefficients. Exact independent shifted sum oracle.
 for(size_t n:{1,2,3,31,64,65,257,1025})for(unsigned trial=0;trial<24;++trial){
  Words c(n*4);Z exact=0;
  for(size_t i=0;i<n;++i){for(unsigned j=0;j<3;++j)c[4*i+j]=trial==0?UINT32_MAX:U(rng());exact+=readWords(c.data()+4*i,3)<<(32*i);}
  auto out=paper9_carry::carry(c);need(readWords(out.data(),out.size())==exact);++arbitrary;columns+=n+2;
 }
 Words invalid{0,0,256,0};need(paper9_carry::reduce(invalid,0,1)[3]!=0);
 invalid={0,0,0,1};bool refused=false;try{paper9_carry::carry(invalid);}catch(const std::runtime_error&){refused=true;}need(refused);
 std::cout<<"products="<<products<<" partials="<<partials<<" coefficients="<<coefficients<<" arbitrary="<<arbitrary<<" columns="<<columns<<" negative_controls=2\n";return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
