// The actual affine retry owner and standalone exact endpoint kernels.
// This tests the schedule, not the full native producer/trace wrapper.
#define main endpoint_regression_main
#include "check_pi_p0_factorized_endpoint.cpp"
#undef main
#include "pi_p0_affine_edge_retry.hpp"
#include <optional>
#include <tuple>
namespace R=paper9_affine_retry;
struct Outcome {
 Z x;unsigned n,bits,attempts,rootRepairs,seriesRepairs,squareSlack,basisBuilds;
};
static Outcome run(unsigned d,unsigned initialN,unsigned initialBits,bool optimized){
 unsigned n=initialN,bits=initialBits,rootRepairs=0,seriesRepairs=0,squareSlack=0,basisBuilds=0;
 Z five=power(5,d),decimal=power(10,d);
 std::optional<Triple> source;Z basis;
 for(unsigned attempt=1;attempt<=128;++attempt){
  if(n>10000)throw std::runtime_error("cutoff cap");
  if(!source){source=walk(0,n);if(optimized){basis=F::basis(five,source->q);++basisBuilds;}}
  const auto& a=*source;auto l=leaf(n);Z delta=a.p*l.t,target=Z(10005)<<(2*bits),r;
  mpz_sqrt(r.get_mpz_t(),target.get_mpz_t());Z x;bool admitted;
  auto b=Triple{a.p*l.p,a.q*l.q,a.t*l.q+delta};
  if(optimized){auto z=F::admit(basis,a.t,l.q,delta,r,d,bits);x=z.floor;admitted=z.admitted();}
  else {auto z=direct(a.q,a.t,l.q,delta,r,d,bits);x=z.x;admitted=z.upper>0;}
  if(admitted)return {x,n,bits,attempt,rootRepairs,seriesRepairs,squareSlack,basisBuilds};
  const auto* lo=&a;const auto* hi=static_cast<const Triple*>(&b);
  if(a.t*b.q>b.t*a.q)std::swap(lo,hi);
  auto repair=R::selectRepair(x,Z(426880)*decimal,lo->t,lo->q,hi->t,hi->q);
  if(repair==R::Repair::ExtendSeries){++seriesRepairs;n+=std::max(1u,n/16);source.reset();}
  else{++rootRepairs;if(repair==R::Repair::AdmitBySquareSlack)++squareSlack;}
  bits+=std::max(32u,bits/16);
 }
 throw std::runtime_error("retry cap");
}
int main(){try{
 unsigned cases=0,root=0,series=0,slack=0,reused=0;
 for(unsigned d:{0u,1u,16u,32u,128u,512u,1024u,3000u}){
  unsigned n=d/14+2,bits=static_cast<unsigned>(d*3.32192809488736234787)+65;
  for(unsigned nn:{std::max(2u,n-std::min(3u,n-2)),n})for(unsigned bb:{bits>80?bits-80:1u,bits>72?bits-72:1u,bits}){
   auto a=run(d,nn,bb,false),b=run(d,nn,bb,true);
   need(std::tie(a.x,a.n,a.bits,a.attempts,a.rootRepairs,a.seriesRepairs,a.squareSlack)==std::tie(b.x,b.n,b.bits,b.attempts,b.rootRepairs,b.seriesRepairs,b.squareSlack));
   need(b.basisBuilds==1+b.seriesRepairs&&b.attempts==1+b.rootRepairs+b.seriesRepairs);
   ++cases;root+=b.rootRepairs;series+=b.seriesRepairs;slack+=b.squareSlack;reused+=b.attempts-b.basisBuilds;
  }
 }
 need(root>0&&series>0&&reused==root);
 std::cout<<"FACTORIZED_RETRY_PASS cases="<<cases<<" root_repairs="<<root<<" series_repairs="<<series<<" square_slack="<<slack<<" reused_basis="<<reused<<'\n';
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
