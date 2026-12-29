// CPU semantic referee for the SPIR-V integer fibres; NOT GPU execution.
#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>
#include <algorithm>
using U=uint32_t; using V=std::array<U,4>; using Z=mpz_class;
static void need(bool b){if(!b)throw std::runtime_error("integer fibre mismatch");}
static U add(U a,U b,U& c){U r=a+b;c=r<a;return r;}
static V valuation(V x){U g=std::min(x[0],x[3]),cp,cq;U p=add(x[0]-g,x[2],cp),q=add(x[1],x[3]-g,cq);return {g,p,q,cp|cq};}
static V partial(const std::vector<U>& a,const std::vector<U>& b,size_t k,size_t tile){
 U lo=0,mid=0,hi=0;
 for(size_t i=tile*256;i<std::min(a.size(),(tile+1)*256);++i){if(i>k)break;size_t j=k-i;if(j>=b.size())continue;
  uint64_t prod=uint64_t(a[i])*b[j];U pl=U(prod),ph=U(prod>>32),c0,c1,c2;
  lo=add(lo,pl,c0);mid=add(mid,ph,c1);mid=add(mid,c0,c2);hi+=c1+c2;
 }return {lo,mid,hi,0};
}
static Z readWords(const U* p,size_t n){Z z;mpz_import(z.get_mpz_t(),n,-1,sizeof(U),0,0,p);return z;}
int main(){try{
 std::mt19937 rng(369);size_t val=0,over=0,tiles=0,products=0;
 for(unsigned i=0;i<100000;++i){V x{U(rng()),U(rng()),U(rng()),U(rng())};auto y=valuation(x);uint64_t p=uint64_t(x[0])-y[0]+x[2],q=uint64_t(x[1])+x[3]-y[0];need(y[0]==std::min(x[0],x[3])&&y[1]==U(p)&&y[2]==U(q)&&y[3]==((p>>32)|(q>>32)));++val;over+=y[3];}
 for(size_t n:{1,2,31,255,256,257,513})for(size_t m:{1,3,63,255,257})for(int mode=0;mode<3;++mode){std::vector<U>a(n),b(m);for(auto& v:a)v=mode==0?0u:mode==1?UINT32_MAX:U(rng());for(auto& v:b)v=mode==0?0u:mode==1?UINT32_MAX:U(rng());Z z=0;
  for(size_t k=0;k<n+m-1;++k){Z coefficient=0;for(size_t t=0;t<(n+255)/256;++t){auto v=partial(a,b,k,t);Z ref=0;for(size_t i=t*256;i<std::min(n,(t+1)*256);++i)if(i<=k&&k-i<m)ref+=Z(a[i])*b[k-i];need(v[2]<256&&v[3]==0&&readWords(v.data(),3)==ref);coefficient+=ref;++tiles;}z+=coefficient<<(32*k);}
  need(z==readWords(a.data(),n)*readWords(b.data(),m));++products;
 }
 std::cout<<"valuation_checks="<<val<<" overflow_refusals="<<over<<" partial_checks="<<tiles<<" exact_products="<<products<<"\n";
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
