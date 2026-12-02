#define PAPER9_TRACE_DAG_NO_MAIN
#include "check_pi_valuation_trace_dag.cpp"
#undef PAPER9_TRACE_DAG_NO_MAIN
#include "pi_p0_canonical_trace_cache.hpp"
#include "pi_p0_valuation_trace_dag.hpp"
namespace V=paper9_valuation;
static void otherCodec(std::ostream& out,const Z& g){factorBytes(out,g);}
int main(int argc,char** argv){try{
 unsigned base=argc>1?std::stoul(argv[1]):7144,rep=argc>2?std::stoul(argv[2]):0;
 check(base>=256&&base<=500000&&rep<3,"bounds");
 std::vector<unsigned> roots{base,base+base/16,base+base/8,base+base/8,base+base/32,2*base};
 std::vector<Triple> refs;std::vector<std::string> traces;
 for(auto n:roots){std::ostringstream out;refs.push_back(reference(0,n,out));traces.push_back(out.str());}
 constexpr size_t budget=64u*1024u*1024u;
 for(unsigned j=0;j<3;++j){unsigned mode=(j+rep)%3;
  V::TraceDAG prior(factorBytes,canonical,budget);V::StableForest old(budget);V::SharedPrefixSession session(budget);
  double ms=0,traceMs=0;uint64_t arithmetic=0,traceReused=0,traceComputed=0,bytes=0;size_t payload=0;
  for(size_t i=0;i<roots.size();++i){unsigned n=roots[i];std::ostringstream out;auto start=Clock::now();Triple x;
   if(mode==0){x=prior.run(n,i+1<roots.size()?roots[i+1]:0,out,4);prior.retry();}
   else if(mode==1){auto e=old.request(n,true,4);auto t=Clock::now();auto l=V::canonicalLedger(0,n,old.atlas,4,out,factorBytes);traceMs+=elapsed(t);check(V::SharedPrefixSession::sameLedger(l.p,e.value->p)&&V::SharedPrefixSession::sameLedger(l.q,e.value->q),"old ledger");x=e.value->x;arithmetic+=old.stats.reused;traceComputed+=n-1;}
   else{auto e=session.arithmetic.request(n,true,4);auto t=Clock::now();session.canonical(n,e,out,factorBytes);traceMs+=elapsed(t);x=e.value->x;arithmetic+=session.arithmetic.stats.reused;traceReused+=session.trace.reused;traceComputed+=session.trace.computed;payload=std::max(payload,session.retained());check(session.retained()<=budget,"combined retention");}
   ms+=elapsed(start);check(same(x,refs[i])&&out.str()==traces[i],"canonical root and bytes");bytes+=out.str().size();
  }
  if(mode==0){arithmetic=prior.reusedMerges;payload=prior.peakRetainedPayload;}else if(mode==1)payload=old.peakStableBytes;
  std::cout<<"SAMPLE base="<<base<<" rep="<<rep<<" mode="<<mode<<" total_ms="<<ms<<" trace_ms="<<traceMs<<" arithmetic_reused="<<arithmetic<<" trace_reused="<<traceReused<<" trace_computed="<<traceComputed<<" payload="<<payload<<" bytes="<<bytes<<"\n"<<std::flush;
 }
 V::SharedPrefixSession zero(0);for(unsigned n:{513u,529u,529u}){auto e=zero.arithmetic.request(n,true,4);std::ostringstream out,ref;zero.canonical(n,e,out,factorBytes);check(same(e.value->x,reference(0,n,ref))&&out.str()==ref.str()&&!zero.retained()&&!zero.trace.reused,"zero cache fallback");}
 V::SharedPrefixSession repeat(budget);auto e=repeat.arithmetic.request(513,true,4);std::ostringstream out;repeat.canonical(513,e,out,factorBytes);std::ostringstream again;repeat.canonical(513,e,again,factorBytes);check(out.str()==again.str()&&repeat.trace.reused==512&&repeat.trace.computed==0,"repeat trace");
 bool refused=false;try{repeat.canonical(513,e,again,otherCodec);}catch(const std::invalid_argument&){refused=true;}check(refused,"codec mismatch accepted");
 refused=false;try{repeat.canonical(514,e,again,factorBytes);}catch(const std::logic_error&){refused=true;}check(refused,"wrong address accepted");
 std::cout<<"PASS controls=6\n";return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
