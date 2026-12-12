#include "paper9_native_replay_residual.hpp"
#include <chrono>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>
using Z=mpz_class;
using Clock=std::chrono::steady_clock;
using paper9_replay_residual::Residuals;
using paper9_replay_residual::shared;
static void need(bool b){if(!b)throw std::runtime_error("residual mismatch");}
static Z pow10(unsigned d){Z v;mpz_ui_pow_ui(v.get_mpz_t(),10,d);return v;}
static Residuals direct(const Z& Q,const Z& T,const Z& q,const Z& delta,const Z& r,const Z& x,unsigned d,unsigned bits){
 Z Q2=q*Q,T2=q*T+delta,ten=pow10(d),s=Z(1)<<bits;
 const Z& Qhi=delta<0?Q:Q2;const Z& Thi=delta<0?T:T2;
 const Z& Qlo=delta<0?Q2:Q;const Z& Tlo=delta<0?T2:T;
 return {ten*426880*r*Qhi-x*s*Thi,(x+1)*s*Tlo-ten*426880*(r+1)*Qlo,s*Thi,0};
}
static void compare(const Residuals& a,const Residuals& b){
 need((a.lower<<a.removedBits)==b.lower&&(a.upper<<a.removedBits)==b.upper&&(a.lowerDen<<a.removedBits)==b.lowerDen);
 need(paper9_replay_residual::admitted(a)==paper9_replay_residual::admitted(b));
}
struct Triple{Z p,q,t;};
static Triple leaf(unsigned n){Z k=n,p=1,q=1;if(n){p=-24*(2*k-1)*(6*k-5)*(6*k-1);q=Z(640320)*640320*640320*k*k*k;}return {p,q,(13591409+Z(545140134)*k)*p};}
static Triple walk(unsigned a,unsigned b,bool cancel){if(b-a==1)return leaf(a);unsigned m=a+(b-a)/2;auto l=walk(a,m,cancel),r=walk(m,b,cancel);if(cancel){Z g;mpz_gcd(g.get_mpz_t(),l.p.get_mpz_t(),r.q.get_mpz_t());l.p/=g;r.q/=g;}return {l.p*r.p,l.q*r.q,l.t*r.q+l.p*r.t};}
static double elapsed(Clock::time_point t){return std::chrono::duration<double>(Clock::now()-t).count();}
int main(){try{
 gmp_randclass rng(gmp_randinit_mt);rng.seed(369);std::mt19937 gen(369);size_t count=0;
 for(unsigned i=0;i<10000;++i){unsigned d=gen()%513,bits=gen()%1025;Z Q=rng.get_z_bits(256)+1,T=rng.get_z_bits(256)+1,q=rng.get_z_bits(32)+1,delta=rng.get_z_bits(200),r=rng.get_z_bits(128),x=rng.get_z_bits(256);if(i%3==0)delta=-delta;else if(i%3==1)delta=0;if(q*T+delta<=0)delta=0;
  compare(shared(Q,T,q,delta,r,x,d,bits),direct(Q,T,q,delta,r,x,d,bits));++count;
 }
 // Boundary decisions: r=0, zero lower, lower==den, upper==0;
 // test the exact scaled residuals even when the interval is inadmissible.
 for(unsigned d:{0u,1u,10u})for(unsigned bits:{0u,1u,10u,40u})for(int delta:{-1,0,1})for(unsigned x:{0u,1u,426880u,426881u}){compare(shared(1,1,2,delta,1,x,d,bits),direct(1,1,2,delta,1,x,d,bits));++count;}
 std::cout<<"RESIDUAL_ALGEBRA_PASS cases="<<count<<'\n';
 for(unsigned d:{16u,128u,1024u,10000u,100000u,1000000u}){
  unsigned n=d/14+2,bits=static_cast<unsigned>(d*3.32192809488736234787)+65;
  auto a=walk(0,n,true),next=leaf(n);Z delta=a.p*next.t,s=Z(1)<<bits,r,target=10005*s*s;
  mpz_sqrt(r.get_mpz_t(),target.get_mpz_t());Z Qhi=delta<0?a.q:a.q*next.q,Thi=delta<0?a.t:a.t*next.q+delta;
  Z x=pow10(d)*426880*r*Qhi/(s*Thi);
  Z Qlo=delta<0?a.q*next.q:a.q,Tlo=delta<0?a.t*next.q+delta:a.t;
  Z ln=426880*r*Qhi,ld=s*Thi,un=426880*(r+1)*Qlo,ud=s*Tlo;
  std::vector<double> times[2];
  for(int rep=0;rep<5;++rep)for(int k=0;k<2;++k){int mode=(rep+k)%2;auto start=Clock::now();Residuals z;if(mode)z=shared(a.q,a.t,next.q,delta,r,x,d,bits);else{Z ten=pow10(d);z={ten*ln-x*ld,(x+1)*ud-ten*un,ld,0};}times[mode].push_back(elapsed(start));need(paper9_replay_residual::admitted(z));compare(shared(a.q,a.t,next.q,delta,r,x,d,bits),direct(a.q,a.t,next.q,delta,r,x,d,bits));}
  for(int k=0;k<2;++k)std::sort(times[k].begin(),times[k].end());
  std::cout<<"RESIDUAL_SOURCE_PASS digits="<<d<<" cutoff="<<n<<" direct_s="<<times[0][2]<<" shared_s="<<times[1][2]<<'\n'<<std::flush;
 }
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
