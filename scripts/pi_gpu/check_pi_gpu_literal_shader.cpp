// Execute the actual scalar shader expressions with explicit uint32
// semantics. No compiler/driver/barrier or physical-device claim.
#include <cstdint>
#include <vector>
#include <algorithm>
#include <random>
#include <iostream>
#include <stdexcept>
#include <gmpxx.h>
using uint=uint32_t;
using W=std::vector<uint>;
using Z=mpz_class;
static void need(bool b){if(!b)throw std::runtime_error("literal shader parity");}
struct uvec2 {uint x,y;explicit uvec2(uint a):x(a),y(a){} uvec2(uint a,uint b):x(a),y(b){}};
struct uvec4 {uint x=0,y=0,z=0,w=0;uvec4()=default;uvec4(uint a,uint b,uint c,uint d):x(a),y(b),z(c),w(d){} uint operator[](uint i)const{need(i<4);return i==0?x:i==1?y:i==2?z:w;}};
struct {uint x;} gl_GlobalInvocationID;
static uint uaddCarry(uint a,uint b,uint& c){uint64_t s=uint64_t(a)+b;c=uint(s>>32);return uint(s);}
static uint atomicOr(uint& a,uint b){uint prior=a;a|=b;return prior;}
static void umulExtended(uint a,uint b,uint& hi,uint& lo){uint64_t v=uint64_t(a)*b;hi=uint(v>>32);lo=uint(v);}
static uint bitfieldReverse(uint a){uint b=0;for(uint i=0;i<32;++i){b=(b<<1)|(a&1);a>>=1;}return b;}
#include "literal_shaders.hpp"
static constexpr uint p0=998244353,p1=1004535809;
static uint mul(uint a,uint b,uint p){return uint(uint64_t(a)*b%p);}
static uint powmod(uint a,uint n,uint p){uint z=1;for(;n;n>>=1,a=mul(a,a,p))if(n&1)z=mul(z,a,p);return z;}
static uint ni(uint p){uint x=1;for(int i=0;i<5;++i)x*=2-p*x;need(p*x==1);return 0-x;}
static uint enc(uint a,uint p){return uint((uint64_t(a)<<32)%p);}
static void dispatch(uint n,void(*invoke)()){
 for(uint i=0;i<((n+63)/64)*64;++i){gl_GlobalInvocationID.x=i;invoke();}
}
static uint bits(uint n){uint b=0;for(;n>1;n>>=1)++b;return b;}
static uint rev(uint a,uint b){return b?bitfieldReverse(a)>>(32-b):0;}
static size_t coordinates=0,fusedCoordinates=0;
static bool fusedMode=false;
static W transform(W v,uint p,bool inv){
 using namespace limb_ntt_reverse_u32;
 uint n=uint(v.size());W original=v;a=v;pc={n,bits(n)};dispatch(n,invoke);v=a;
 for(uint i=0;i<n;++i)need(v[i]==original[rev(i,bits(n))]);
 namespace B=limb_ntt_butterfly_u32;
 for(uint h=1;h<n;){
  bool fused=fusedMode&&h<=n/4;
  uint root=powmod(3,(p-1)/(2*h),p);if(inv)root=powmod(root,p-2,p);
  B::a=v;B::w.assign((fused?3*h:h)+7,0);for(uint j=0;j<h;++j)B::w[7+j]=enc(powmod(root,j,p),p);
  uint length=2*h;
  if(fused){
   // Match exact consecutive atlas slices, compare literal two original dispatches.
   uint q=powmod(3,(p-1)/(4*h),p);if(inv)q=powmod(q,p-2,p);
   for(uint j=0;j<2*h;++j)B::w[7+h+j]=enc(powmod(q,j,p),p);
   B::pc={n,h,p,ni(p),7};dispatch(n/2,B::invoke);
   B::pc={n,2*h,p,ni(p),7+h};dispatch(n/2,B::invoke);W control=B::a;
   B::a=v;B::pc={n,h|0x80000000u,p,ni(p),7};dispatch(n/4,B::invoke);
   need(B::a==control);fusedCoordinates+=n;root=q;length*=2;
  }else{B::pc={n,h,p,ni(p),7};dispatch(n/2,B::invoke);}
  v=B::a;
  // Independent ordinary modular DFT of original strided input.
  uint stride=n/length;
  for(uint q=0;q<stride;++q)for(uint k=0;k<length;++k){uint z=0,w=1,step=powmod(root,k,p),off=rev(q,bits(stride));
   for(uint j=0;j<length;++j){z=uint((uint64_t(z)+mul(original[off+stride*j],w,p))%p);w=mul(w,step,p);}
   need(v[q*length+k]==z);++coordinates;
  }
  h*=fused?4:2;
 }
 return v;
}
static W lane(const W& a,const W& b,uint n,uint p){
 W x(n),y(n);for(size_t i=0;i<a.size();++i){x[2*i]=enc(a[i]&65535,p);x[2*i+1]=enc(a[i]>>16,p);}for(size_t i=0;i<b.size();++i){y[2*i]=enc(b[i]&65535,p);y[2*i+1]=enc(b[i]>>16,p);}
 namespace P=limb_ntt_product_u32;
 P::x=transform(x,p,false);P::y=transform(y,p,false);P::pc={n,p,ni(p),0,0};dispatch(n,P::invoke);
 P::x=transform(P::x,p,true);P::pc={n,p,ni(p),1,powmod(n,p-2,p)};dispatch(n,P::invoke);return P::x;
}
static Z value(const W& v){Z x=0;for(auto i=v.rbegin();i!=v.rend();++i){x<<=32;x+=*i;}return x;}
static Z value3(uvec4 v){Z x=v.z;x<<=32;x+=v.y;x<<=32;x+=v.x;return x;}
static size_t coeffs=0,carryColumns=0,paddedGroups=0,refusals=0;
static uint status(const std::vector<uvec4>& coeff){namespace R=limb_refusal_u32;R::coefficients=coeff;R::refusal=0;R::pc={uint(coeff.size())};dispatch(R::pc.n,R::invoke);return R::refusal;}
static void product(const W& a,const W& b){
 uint words=uint(a.size()+b.size()),count=2*words-1,n=1;while(n<count)n*=2;
 namespace C=limb_ntt_crt_group_u32;
 C::x=lane(a,b,n,p0);C::y=lane(a,b,n,p1);C::coefficient.assign(n/2,{});
 uint64_t bound=2*std::min(a.size(),b.size())*uint64_t(65535)*65535;
 C::pc={n,count,uint(bound),uint(bound>>32),ni(p1),enc(powmod(p0,p1-2,p1),p1)};
 dispatch(n/2,C::invoke);
 std::vector<uint64_t> expect(n);for(size_t i=0;i<2*a.size();++i)for(size_t j=0;j<2*b.size();++j)expect[i+j]+=uint64_t((a[i/2]>>(16*(i%2)))&65535)*((b[j/2]>>(16*(j%2)))&65535);
 for(uint i=0;i<n/2;++i){Z z=expect[2*i];z+=Z(expect[2*i+1])<<16;need(!C::coefficient[i].w&&value3(C::coefficient[i])==z);coeffs+=2;}
 namespace I=limb_carry_init_u32;namespace S=limb_carry_scan_u32;namespace E=limb_carry_emit_u32;
 need(words<=n/2&&status(C::coefficient)==0);
 for(uint i=words;i<n/2;++i){need(value3(C::coefficient[i])==0);++paddedGroups;}
 // The production host carries only active product-width groups, but
 // refusal reduction still covers every NTT slot, including padding.
 I::coefficient=C::coefficient;I::pc={words};uint cols=words+2;I::transition.assign(cols,{});dispatch(cols,I::invoke);
 S::old=I::transition;S::next.assign(cols,{});
 for(uint stride=1;stride<cols;stride*=2){S::pc={cols,stride};dispatch(cols,S::invoke);S::old.swap(S::next);}
 E::scanned=S::old;E::pc={cols};E::words.assign(cols+1,0);dispatch(cols,E::invoke);
 uint c=0;for(uint i=0;i<cols;++i){uint64_t sum=c;if(i<words)sum+=C::coefficient[i].x;if(i&&i-1<words)sum+=C::coefficient[i-1].y;if(i>=2&&i-2<words)sum+=C::coefficient[i-2].z;need(E::words[i]==uint(sum));c=uint(sum>>32);need(S::old[i].y==c);++carryColumns;}
 need(!c&&!E::words.back());for(uint i=words;i<E::words.size();++i)need(!E::words[i]);need(value(E::words)==value(a)*value(b));
 // All three literal coefficient controls and injected host refusal.
 auto corrupt=[&](uint k,uint a,uint b,uint flag){
  uint oldA=C::x[k],oldB=C::y[k];C::x[k]=a;C::y[k]=b;
  gl_GlobalInvocationID.x=k/2;C::invoke();need(status(C::coefficient)==flag);++refusals;
  C::x[k]=oldA;C::y[k]=oldB;gl_GlobalInvocationID.x=k/2;C::invoke();need(status(C::coefficient)==0);
 };
 corrupt(0,p0,0,1);corrupt(count,1,1,2);
 corrupt(0,uint((bound+1)%p0),uint((bound+1)%p1),4);
 C::coefficient.back().w=8;need(status(C::coefficient)==8);++refusals;
}
int main(){std::mt19937 rng(369);for(uint t=0;t<120;++t){W a(1+rng()%17),b(1+rng()%19);for(auto& x:a)x=t%3==0?UINT32_MAX:t%3==1?0:rng();for(auto& x:b)x=t%3==0?UINT32_MAX:t%3==1?0:rng();fusedMode=false;product(a,b);fusedMode=true;product(a,b);}
 std::cout<<"P9_LITERAL_SHADER_PASS products=240 fused_coordinates="<<fusedCoordinates<<" stage_coordinates="<<coordinates<<" coefficient_slots="<<coeffs<<" carry_columns="<<carryColumns<<" padded_groups="<<paddedGroups<<" refusals="<<refusals<<"\n";}
