#define main paper9_original_benchmark_main
#include "check_pi_gmp_quotient_residual.cpp"
#undef main
#include "pi_p0_valuation_trace_dag.hpp"
#include <iostream>
#include <optional>
using paper9_valuation::TraceDAG;
static void check(bool b,const char* m){if(!b)throw std::runtime_error(m);}
static void factorBytes(std::ostream& out,const Z& g){
 check(g>0,"positive factor");uint32_t n=g==1?0:static_cast<uint32_t>((mpz_sizeinbase(g.get_mpz_t(),2)+7)/8);
 for(int k=24;k>=0;k-=8)out.put(static_cast<char>(n>>k));
 if(!n)return;
 std::vector<unsigned char> bytes(n);size_t count=0;mpz_export(bytes.data(),&count,1,1,1,0,g.get_mpz_t());check(count==n,"factor size");out.write(reinterpret_cast<char*>(bytes.data()),n);
}
static bool canonical(unsigned root,unsigned a,unsigned b){unsigned l=0,r=root;if(a>=b||b>root)return false;while(l!=a||r!=b){unsigned m=l+(r-l)/2;if(r-l<=1)return false;if(b<=m)r=m;else if(a>=m)l=m;else return false;}return true;}
static Triple reference(unsigned a,unsigned b,std::ostream& out){if(b-a==1)return split(a,b,2);unsigned m=a+(b-a)/2;auto l=reference(a,m,out),r=reference(m,b,out);Z g;mpz_gcd(g.get_mpz_t(),l.p.get_mpz_t(),r.q.get_mpz_t());factorBytes(out,g);l.p/=g;r.q/=g;return {l.p*r.p,l.q*r.q,l.t*r.q+l.p*r.t};}
static bool same(const Triple&a,const Triple&b){return a.p==b.p&&a.q==b.q&&a.t==b.t;}
#ifndef PAPER9_TRACE_DAG_NO_MAIN
int main(int argc,char**){try{size_t stages=0,bytes=0,reused=0,computed=0;for(unsigned root:{2u,7u,32u,127u,716u,2048u,4097u,7144u,16384u}){TraceDAG dag(factorBytes,canonical);auto n=root;for(unsigned attempt=0;attempt<3;++attempt){auto next=n+std::max(1u,n/16);std::ostringstream ref,one,four;auto expected=reference(0,n,ref);TraceDAG fresh(factorBytes,canonical);auto s=fresh.run(n,0,one,1);auto t=dag.run(n,next,four,4);check(same(expected,s)&&same(expected,t),"root coordinate mismatch");check(ref.str()==one.str()&&ref.str()==four.str(),"canonical factor bytes mismatch");bytes+=ref.str().size();++stages;dag.retry();n=next;}reused+=dag.reusedMerges;computed+=dag.computedMerges;}
 check(reused>0,"no DAG hits");std::cout<<"CHECK stages="<<stages<<" trace_bytes="<<bytes<<" reused_merges="<<reused<<" computed_merges="<<computed<<"\n";
 if(argc>1)return 0;
 for(unsigned n:{7144u,71430u,357144u}){std::vector<double> g,v;std::optional<Triple> expected;std::string expectedBytes;for(unsigned rep=0;rep<3;++rep)for(unsigned j=0;j<2;++j){bool mode=(rep+j)%2;std::ostringstream out;auto start=Clock::now();Triple s;if(mode){TraceDAG d(factorBytes,canonical);s=d.run(n,0,out,4);}else s=reference(0,n,out);double ms=elapsed(start);(mode?v:g).push_back(ms);if(!expected){expected=s;expectedBytes=out.str();}else check(same(s,*expected)&&out.str()==expectedBytes,"benchmark coordinate/trace mismatch");std::cout<<"SAMPLE n="<<n<<" mode="<<(mode?"valuation4":"gcd")<<" ms="<<ms<<" trace_bytes="<<out.str().size()<<"\n"<<std::flush;}}
}catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 1;}}

#endif
