#define PAPER9_TRACE_DAG_NO_MAIN
#include "check_pi_valuation_trace_dag.cpp"
#undef PAPER9_TRACE_DAG_NO_MAIN
#include "pi_p0_stable_prefix_forest.hpp"
#include "pi_p0_valuation_trace_dag.hpp"
#include <random>
namespace V=paper9_valuation;
static bool sameFactors(const V::Factors& a,const V::Factors& b){return a.size()==b.size()&&std::equal(a.begin(),a.end(),b.begin(),[](auto x,auto y){return x.p==y.p&&x.e==y.e;});}
static std::pair<unsigned,unsigned> cross(std::pair<unsigned,unsigned> a,std::pair<unsigned,unsigned> b){auto g=std::min(a.first,b.second);return {a.first+b.first-g,a.second+b.second-g};}
static void rotations(){
 size_t count=0;for(unsigned a=0;a<8;++a)for(unsigned b=0;b<8;++b)for(unsigned c=0;c<8;++c)for(unsigned d=0;d<8;++d)for(unsigned e=0;e<8;++e)for(unsigned f=0;f<8;++f){std::pair<unsigned,unsigned>x{a,b},y{c,d},z{e,f};check(cross(cross(x,y),z)==cross(x,cross(y,z)),"valuation association");++count;}
 std::mt19937 rng(369);V::Atlas atlas(6000);size_t exact=0,trace=0;
 for(unsigned i=0;i<128;++i){unsigned a=rng()%500,b=a+2+rng()%128,m=a+1+rng()%(b-a-1);auto l=V::walk(a,m,&atlas,1,true),r=V::walk(m,b,&atlas,1,true),x=V::valuationJoinShared(l,r);std::ostringstream out,ref;auto expected=reference(a,b,ref);auto led=V::canonicalLedger(a,b,atlas,1,out,factorBytes);check(same(x.x,expected)&&sameFactors(x.p,led.p)&&sameFactors(x.q,led.q),"rotated exact gauge");check(out.str()==ref.str(),"canonical trace");++exact;trace+=out.str().size();}
 std::cout<<"ROTATIONS scalar="<<count<<" exact="<<exact<<" trace_bytes="<<trace<<"\n";
}
int main(int argc,char**argv){try{
 rotations();unsigned base=argc>1?std::stoul(argv[1]):7144;unsigned rep=argc>2?std::stoul(argv[2]):0;check(base>=256&&base<=500000&&rep<3,"bounds");
 // Irregular increments, repeat, decreasing request, then large increase.
 std::vector<unsigned> roots{base,base+base/16,base+base/8,base+base/8,base+base/32,2*base};
 std::vector<Triple> refs;std::vector<std::string> traces;
 for(auto n:roots){std::ostringstream out;refs.push_back(reference(0,n,out));traces.push_back(out.str());}
 for(unsigned k=0;k<6;++k){unsigned mode=(k+rep)%6;V::StableForest forest(64u*1024u*1024u);V::TraceDAG prior(factorBytes,canonical);V::Atlas atlas(0);double elapsedRoot=0,elapsedTrace=0;uint64_t joins=0,reused=0,leaf=0,bits=0,bytes=0;
  for(size_t j=0;j<roots.size();++j){unsigned n=roots[j];std::ostringstream out;auto start=Clock::now();
   if(mode<=1){atlas.extend(6*n);auto x=V::walk(0,n,&atlas,4,true,mode==1?&out:nullptr,mode==1?factorBytes:nullptr);elapsedRoot+=elapsed(start);check(same(x.x,refs[j]),"fresh root");joins+=n-1;leaf+=n;}
   else if(mode==5){auto x=prior.run(n,j+1<roots.size()?roots[j+1]:0,out,4);prior.retry();elapsedRoot+=elapsed(start);check(same(x,refs[j]),"prior canonical DAG root");}
   else {auto x=forest.request(n,mode>=3,4);elapsedRoot+=elapsed(start);check(same(x.value->x,refs[j]),"forest root");joins+=forest.stats.joins;reused+=forest.stats.reused;leaf+=forest.stats.leaves;bits+=forest.stats.operandBits;
    if(mode==4){start=Clock::now();auto led=V::canonicalLedger(0,n,forest.atlas,4,out,factorBytes);elapsedTrace+=elapsed(start);check(sameFactors(led.p,x.value->p)&&sameFactors(led.q,x.value->q),"forest ledger");}
    if(base<=7144){auto y=forest.reopen(x.plan);check(same(x.value->x,y.x),"actual association reopen");}
   }
   if(mode==1||mode==4||mode==5){check(out.str()==traces[j],"canonical trace bytes");bytes+=out.str().size();}
  }
  if(mode==5){joins=prior.computedMerges;reused=prior.reusedMerges;}
  std::cout<<"SAMPLE base="<<base<<" rep="<<rep<<" mode="<<mode<<" root_ms="<<elapsedRoot<<" trace_ms="<<elapsedTrace<<" joins="<<joins<<" reused="<<reused<<" leaves="<<leaf<<" upper_operand_bits="<<bits<<" trace_bytes="<<bytes<<" retained="<<(mode==5?prior.peakRetainedPayload:forest.peakStableBytes)<<" evicted="<<(mode==5?prior.evictedEntries:forest.evicted)<<"\n"<<std::flush;
 }
 // Budget refusal: exact results without retention; no cache hit possible.
 V::StableForest zero(0);auto x=zero.request(513,true);auto y=zero.request(529,true);check(!zero.last.value&&zero.cache.empty()&&!zero.stats.reused&&same(y.value->x,split(0,529,2)),"zero retention control");
 return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}}
