#pragma once
// Classical radix-2 NTT / exact two-prime CRT, not floating-point VkFFT.
// Bounded native reference for a future resident GPU transform backend.
// Include after original Paper 9 integer fibre model (U, Z, need, readWords).
namespace paper9_ntt {
using W=std::vector<U>;
constexpr U p0=998244353u,p1=1004535809u,root=3u,maxN=1u<<21;
static U mul(U a,U b,U p){return U(uint64_t(a)*b%p);}
static U powmod(U a,U e,U p){U out=1;while(e){if(e&1)out=mul(out,a,p);a=mul(a,a,p);e>>=1;}return out;}
static void checkPrime(U p){
 for(U i=2;i<=p/i;++i)need(p%i!=0);
 need((p-1)%maxN==0);
 U omega=powmod(root,(p-1)/maxN,p);
 need(powmod(omega,maxN,p)==1&&powmod(omega,maxN/2,p)!=1);
}
struct Montgomery {
 U p,negativeInverse,r2;
 explicit Montgomery(U prime):p(prime){
  U inv=1;for(int i=0;i<5;++i)inv*=2u-p*inv;
  negativeInverse=0u-inv;need(p*negativeInverse==UINT32_MAX);
  U r=U((uint64_t(1)<<32)%p);r2=mul(r,r,p);
 }
 U product(U a,U b)const{
  uint64_t ab=uint64_t(a)*b;U lo=U(ab),hi=U(ab>>32);
  U m=lo*negativeInverse;uint64_t mp=uint64_t(m)*p;
  U carry;U zero=add(lo,U(mp),carry);need(zero==0);
  uint64_t upper=uint64_t(hi)+U(mp>>32)+carry;
  need(upper<2ull*p);U t=U(upper);return t>=p?t-p:t;
 }
 U encode(U x)const{return product(x,r2);}
 U decode(U x)const{return product(x,1);}
};
// Fixed stage address half-1: every smaller transform is a prefix
// of the same prime/direction atlas. Blocks are padded to capacity.
static W twiddleAtlas(U cap){
 need(cap>=4&&cap<=maxN&&(cap&(cap-1))==0);
 W table(size_t(4)*cap);
 for(U lane=0;lane<2;++lane){
  U p=lane?p1:p0;Montgomery m(p);
  for(U dir=0;dir<2;++dir){
   size_t off=size_t(2*lane+dir)*cap;
   for(U half=1;half<cap;half*=2){
    U w=powmod(root,(p-1)/(2*half),p);if(dir)w=powmod(w,p-2,p);
    U step=m.encode(w),v=m.encode(1);
    for(U j=0;j<half;++j){table[off+half-1+j]=v;v=m.product(v,step);}
   }
  }
 }
 return table;
}
static U twiddleBase(U cap,U p,bool inverse,U half){
 need((p==p0||p==p1)&&half&&half<cap&&(half&(half-1))==0);
 return ((p==p1?2u:0u)+U(inverse))*cap+half-1;
}
static void transform(W& a,U p,bool inverse){
 U n=U(a.size());need(n&&n<=maxN&&(n&(n-1))==0&&(p-1)%n==0);
 Montgomery m(p);
 for(U i=1,j=0;i<n;++i){U bit=n>>1;for(;j&bit;bit>>=1)j^=bit;j^=bit;if(i<j)std::swap(a[i],a[j]);}
 for(U len=2;len<=n;len*=2){
  U w=powmod(root,(p-1)/len,p);if(inverse)w=powmod(w,p-2,p);
  U wm=m.encode(w);
  for(U i=0;i<n;i+=len){U v=m.encode(1);
   for(U j=0;j<len/2;++j){
    U x=a[i+j],y=m.product(a[i+j+len/2],v);
    U sum=x+y;a[i+j]=sum>=p?sum-p:sum;
    a[i+j+len/2]=x>=y?x-y:x+p-y;v=m.product(v,wm);
   }
  }
 }
 if(inverse){U inv=m.encode(powmod(n,p-2,p));for(auto& x:a)x=m.product(x,inv);}
}
static W residue(const W& a,const W& b,U n,U p){
 Montgomery m(p);W x(n),y(n);
 for(size_t i=0;i<a.size();++i){x[2*i]=m.encode(a[i]&65535u);x[2*i+1]=m.encode(a[i]>>16);}
 for(size_t i=0;i<b.size();++i){y[2*i]=m.encode(b[i]&65535u);y[2*i+1]=m.encode(b[i]>>16);}
 transform(x,p,false);transform(y,p,false);
 for(U i=0;i<n;++i)x[i]=m.product(x[i],y[i]);
 transform(x,p,true);for(auto& v:x)v=m.decode(v);return x;
}
struct Shape {size_t words,coeff;U n;uint64_t bound;};
static Shape shape(const W& a,const W& b){
 need(!a.empty()&&!b.empty()&&a.size()<=maxN/2&&b.size()<=maxN/2);
 size_t coeff=2*(a.size()+b.size())-1;need(coeff<=maxN);
 U n=1;while(n<coeff)n*=2;
 uint64_t bound=2*std::min(a.size(),b.size())*uint64_t(65535)*65535;
 constexpr uint64_t modulus=uint64_t(p0)*p1;need(bound<modulus);
 return {a.size()+b.size(),coeff,n,bound};
}
// Shared admission/reconstruction boundary for CPU and actual device lanes.
// Bounded coefficients are uniquely determined by the two residues if
// the residues are correct. Full independent GMP parity remains mandatory
// in the hardware referee; the range check alone is NOT proof of residues.
static W reconstruct(const Shape& s,const W& x,const W& y){
 need(x.size()==s.n&&y.size()==s.n);
 for(size_t k=0;k<s.n;++k){
  need(x[k]<p0&&y[k]<p1);
  if(k>=s.coeff)need(x[k]==0&&y[k]==0);
 }
 U inv=powmod(p0,p1-2,p1);need(mul(p0,inv,p1)==1);
 W out(s.words,0);uint64_t carry=0;
 for(size_t k=0;k<2*out.size();++k){
  uint64_t c=0;
  if(k<s.coeff){U diff=y[k]>=x[k]?y[k]-x[k]:y[k]+p1-x[k];c=x[k]+uint64_t(p0)*mul(diff,inv,p1);need(c<=s.bound);}
  uint64_t v=c+carry;out[k/2]|=U(v&65535u)<<(16*(k%2));carry=v>>16;
 }
 need(carry==0);return out;
}
static W product(const W& a,const W& b){
 auto s=shape(a,b);return reconstruct(s,residue(a,b,s.n,p0),residue(a,b,s.n,p1));
}
}
