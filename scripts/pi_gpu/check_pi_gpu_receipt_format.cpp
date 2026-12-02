// Exact shared-format fixture producer. The original source owns all
// Chudnovsky arithmetic; the independent Python receipt reader is the
// authority for the emitted files. No Vulkan dependency.
#define main paper9_original_benchmark_main
#include "../check_pi_gmp_quotient_residual.cpp"
#undef main
#include "../paper9_native_receipt_format.hpp"
#include <fstream>
static Triple fixtureWalk(unsigned a,unsigned b,std::ostream& trace){
 if(b-a==1)return split(a,b,2);
 unsigned m=a+(b-a)/2;auto l=fixtureWalk(a,m,trace),r=fixtureWalk(m,b,trace);
 Z g;mpz_gcd(g.get_mpz_t(),l.p.get_mpz_t(),r.q.get_mpz_t());
 paper9_receipt::require(g>0,"fixture gcd");l.p/=g;r.q/=g;
 paper9_receipt::writeFactor(trace,g);return {l.p*r.p,l.q*r.q,l.t*r.q+l.p*r.t};
}
int main(int argc,char** argv){try{
 paper9_receipt::require(argc==2,"output directory required");
 for(unsigned d:{0u,16u,32u,128u,512u,1024u,3000u}){
  unsigned n=d/14+2,bits=static_cast<unsigned>(ceil(d*log2(10.0)))+64;
  std::string path=std::string(argv[1])+"/"+std::to_string(d);
  std::ofstream trace(path+".trace",std::ios::binary);paper9_receipt::require(bool(trace),"trace");
  trace.write("P9GCD1\n",7);paper9_receipt::writeU32(trace,n);
  auto s=fixtureWalk(0,n,trace),ref=split(0,n,2),leaf=split(n,n+1,2);
  paper9_receipt::require(s.p==ref.p&&s.q==ref.q&&s.t==ref.t,"literal root");
  Triple adjacent{s.p*leaf.p,s.q*leaf.q,s.t*leaf.q+s.p*leaf.t};
  Z scale=Z(1)<<bits,r,radicand=10005*scale*scale,decimal;
  mpz_sqrt(r.get_mpz_t(),radicand.get_mpz_t());mpz_ui_pow_ui(decimal.get_mpz_t(),10,d);
  auto w=paper9_receipt::window(s,adjacent,r,scale);Z x=floor_div(w.lowN*decimal,w.lowD);
  paper9_receipt::require(w.highN*decimal<(x+1)*w.highD,"strict admission");
  paper9_receipt::require(sha(x.get_str())==certify(d,2,true,true).digest,"original output");
  std::ofstream out(path+".receipt");paper9_receipt::require(bool(out),"receipt");
  paper9_receipt::writeReceipt(out,d,n,bits,s,adjacent,r,scale,w,x.get_str());
  out.close();trace.close();paper9_receipt::require(bool(out)&&bool(trace),"write");
 }
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
