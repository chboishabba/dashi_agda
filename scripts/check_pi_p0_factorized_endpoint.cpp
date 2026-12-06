#include "pi_p0_factorized_endpoint.hpp"
#include <chrono>
#include <iostream>
#include <random>
#include <vector>
using Z=mpz_class;
using Clock=std::chrono::steady_clock;
namespace F=paper9_factorized_endpoint;
static void need(bool b){if(!b)throw std::runtime_error("factorized endpoint mismatch");}
static Z power(unsigned a,unsigned b){Z z;mpz_ui_pow_ui(z.get_mpz_t(),a,b);return z;}
struct Direct{Z x,gap,upper;};
static Direct direct(const Z& Q,const Z& T,const Z& q,const Z& delta,const Z& r,unsigned d,unsigned bits){
 Z Q2=q*Q,T2=q*T+delta,s=Z(1)<<bits,ten=power(10,d);
 const Z& qh=delta<0?Q:Q2;const Z& th=delta<0?T:T2;
 const Z& ql=delta<0?Q2:Q;const Z& tl=delta<0?T2:T;
 Z num=426880*r*qh*ten,den=s*th,top=426880*(r+1)*ql*ten,bot=s*tl,x;
 mpz_fdiv_q(x.get_mpz_t(),num.get_mpz_t(),den.get_mpz_t());
 return {x,(x+1)*den-num,(x+1)*bot-top};
}
static void compare(const F::Result& a,const Direct& b,const Z& q){
 need(a.floor==b.x&&(a.lowerGap<<a.removedBits)==b.gap);
 Z expected=b.upper;if(a.upperTimesLeaf)expected*=q;
 need((a.upper<<a.removedBits)==expected&&a.admitted()==(b.upper>0));
}
struct Triple{Z p,q,t;};
static Z floor_div(const Z& a,const Z& b){Z x;mpz_fdiv_q(x.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return x;}
#include "pi_p0_peeled_corner.hpp"
static Triple leaf(unsigned n){Z k=n,p=1,q=1;if(n){p=-24*(2*k-1)*(6*k-5)*(6*k-1);q=Z(640320)*640320*640320*k*k*k;}return {p,q,(13591409+Z(545140134)*k)*p};}
static Triple walk(unsigned a,unsigned b){if(b-a==1)return leaf(a);unsigned m=a+(b-a)/2;auto l=walk(a,m),r=walk(m,b);Z g;mpz_gcd(g.get_mpz_t(),l.p.get_mpz_t(),r.q.get_mpz_t());l.p/=g;r.q/=g;return {l.p*r.p,l.q*r.q,l.t*r.q+l.p*r.t};}
static double elapsed(Clock::time_point t){return std::chrono::duration<double>(Clock::now()-t).count();}
int main(){try{
 gmp_randclass rng(gmp_randinit_mt);rng.seed(369);std::mt19937 gen(369);size_t count=0,passed=0,held=0;
 for(unsigned i=0;i<12000;++i){unsigned d=gen()%513,bits=gen()%1025;Z Q=rng.get_z_bits(256)+1,T=(rng.get_z_bits(256)+1)<<(gen()%100),q=rng.get_z_bits(32)+1,delta=rng.get_z_bits(200),r=rng.get_z_bits(128);if(i%3==0)delta=-delta;else if(i%3==1)delta=0;if(q*T+delta<=0)delta=0;
  auto a=F::admit(F::basis(power(5,d),Q),T,q,delta,r,d,bits);compare(a,direct(Q,T,q,delta,r,d,bits),q);++count;a.admitted()?++passed:++held;
 }
 // Explicit strict boundary: 426880/426880 with r=0 has upper=0.
 for(unsigned d:{0u,1u,10u})for(unsigned bits:{0u,1u,10u,40u})for(int delta:{-1,0,1})for(unsigned root:{0u,1u,2u,426880u}){
  Z Q=1,T=426880,q=2;auto a=F::admit(F::basis(power(5,d),Q),T,q,delta,root,d,bits);compare(a,direct(Q,T,q,delta,root,d,bits),q);++count;a.admitted()?++passed:++held;
 }
 std::cout<<"FACTORIZED_PRODUCER_ALGEBRA_PASS cases="<<count<<" admitted="<<passed<<" held="<<held<<'\n';
 for(unsigned d:{0u,16u,128u,1024u,10000u,100000u,1000000u}){
  unsigned n=d/14+2,bits=static_cast<unsigned>(d*3.32192809488736234787)+65;
  auto a=walk(0,n),next=leaf(n);Z delta=a.p*next.t,five=power(5,d),basis=F::basis(five,a.q),r;
  // Actual repair decisions for under-guarded roots, and both source orientations.
  for(unsigned nn:{n,n+1}){auto v=nn==n?a:walk(0,nn),l=leaf(nn);Z dd=v.p*l.t,base=F::basis(five,v.q);
   for(unsigned bb:{1u,bits/2,bits}){Z target=Z(10005)<<(2*bb);mpz_sqrt(r.get_mpz_t(),target.get_mpz_t());compare(F::admit(base,v.t,l.q,dd,r,d,bb),direct(v.q,v.t,l.q,dd,r,d,bb),l.q);}
  }
  Z target=Z(10005)<<(2*bits);mpz_sqrt(r.get_mpz_t(),target.get_mpz_t());
  Triple b{a.p*next.p,a.q*next.q,a.t*next.q+delta};
  std::vector<double> times[3];
  for(int rep=0;rep<5;++rep)for(int k=0;k<3;++k){int mode=(rep+k)%3;auto start=Clock::now();if(mode==1){auto z=F::admit(F::basis(five,a.q),a.t,next.q,delta,r,d,bits);times[mode].push_back(elapsed(start));need(z.admitted());}else if(mode==2){paper9_peeled::Pair pair(a,b,n);auto x=pair.high().bucket(r,five,bits,d);auto ok=pair.low().belowSuccessor(r+1,five,bits,d,x);times[mode].push_back(elapsed(start));need(ok&&x==F::admit(basis,a.t,next.q,delta,r,d,bits).floor);}else{auto z=direct(a.q,a.t,next.q,delta,r,d,bits);times[mode].push_back(elapsed(start));need(z.upper>0);}}
  for(int k=0;k<3;++k)std::sort(times[k].begin(),times[k].end());
  compare(F::admit(basis,a.t,next.q,delta,r,d,bits),direct(a.q,a.t,next.q,delta,r,d,bits),next.q);
  std::cout<<"FACTORIZED_PRODUCER_SOURCE_PASS digits="<<d<<" direct_s="<<times[0][2]<<" factorized_s="<<times[1][2]<<" peeled_s="<<times[2][2]<<'\n'<<std::flush;
 }
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
