#pragma once
// CPU semantic mirror of the integer reduction/carry shader chain.
// Include after the original integer fibre referee helpers. No fallback
// from a hardware test to this model; it is an independent oracle.
namespace paper9_carry {
using Words=std::vector<U>;
static V reduce(const Words& in,size_t k,size_t tiles){
 U lo=0,mid=0,hi=0,bad=0;
 for(size_t t=0;t<tiles;++t){
  auto i=(k*tiles+t)*4;U c0,c1,c2,c3,c4;
  lo=add(lo,in[i],c0);mid=add(mid,in[i+1],c1);mid=add(mid,c0,c2);
  hi=add(hi,in[i+2],c3);hi=add(hi,c1+c2,c4);
  bad|=in[i+3]|c3|c4|U(in[i+2]>=256);
 }return {lo,mid,hi,bad};
}
static V init(const Words& coeff,size_t i){
 size_t n=coeff.size()/4;
 U a=i<n?coeff[4*i]:0,b=i>=1&&i-1<n?coeff[4*(i-1)+1]:0,c=i>=2&&i-2<n?coeff[4*(i-2)+2]:0;
 U c0,c1,c2,c3,low=add(a,b,c0);low=add(low,c,c1);
 (void)add(low,1,c2);(void)add(low,2,c3);U q=c0+c1;
 V v{low,q,q+c2,q+c3};need(v[1]<=2&&v[2]<=2&&v[3]<=2);return v;
}
static V compose(V f,V g){return {f[0],f[1+g[1]],f[1+g[2]],f[1+g[3]]};}
static Words carry(const Words& coeff){
 need(!coeff.empty()&&coeff.size()%4==0);
 for(size_t i=3;i<coeff.size();i+=4)need(coeff[i]==0);
 size_t n=coeff.size()/4+2;std::vector<V> old(n),next(n);
 for(size_t i=0;i<n;++i)old[i]=init(coeff,i);
 for(size_t stride=1;stride<n;stride*=2){
  for(size_t i=0;i<n;++i)next[i]=i<stride?old[i]:compose(old[i],old[i-stride]);
  old.swap(next);
 }
 Words out(n+1);
 for(size_t i=0;i<n;++i)out[i]=old[i][0]+(i?old[i-1][1]:0);
 out[n]=old[n-1][1];return out;
}
}
