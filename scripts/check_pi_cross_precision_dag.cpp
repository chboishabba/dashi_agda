// Cross-precision session: use the existing canonical valuation DAG.
// Independent GCD and trace oracle from the executed COMP6p referee.
#define PAPER9_TRACE_DAG_NO_MAIN
#include "check_pi_valuation_trace_dag.cpp"
#undef PAPER9_TRACE_DAG_NO_MAIN
struct Session {
 TraceDAG dag;
 explicit Session(size_t bytes):dag(factorBytes,canonical,bytes){}
 Triple request(unsigned n,unsigned next,std::ostream& out){
  auto t=dag.run(n,next,out,4);check(dag.retainedPayload<=dag.payloadBudget,"stable payload over budget");
  dag.retry();check(dag.retainedPayload==TraceDAG::payload(dag.old),"retained payload accounting");return t;
 }
};
int main(){try{
 const std::vector<std::vector<unsigned>> schedules={{7144,14288,28576,57152},{7144,7590,8071,8575},{4097,8194,8194,16388},{8575,4097,7144,14288}};
 size_t stages=0;
 for(size_t budget:{size_t(0),size_t(65536),size_t(64)*1024*1024}){
  uint64_t reused=0,computed=0,evicted=0;size_t peak=0;double warm=0,cold=0;
  for(const auto& roots:schedules){
   Session session(budget);
   for(size_t i=0;i<roots.size();++i){
    unsigned n=roots[i],next=i+1<roots.size()?roots[i+1]:0;
    std::ostringstream ref,actual,fresh;
    auto expected=reference(0,n,ref);
    auto start=Clock::now();auto x=session.request(n,next,actual);warm+=elapsed(start);
    start=Clock::now();TraceDAG uncached(factorBytes,canonical,0);auto y=uncached.run(n,0,fresh,4);cold+=elapsed(start);
    check(same(x,expected)&&same(y,expected)&&actual.str()==ref.str()&&fresh.str()==ref.str(),"cross-precision exact replay");
    ++stages;
   }
   reused+=session.dag.reusedMerges;computed+=session.dag.computedMerges;evicted+=session.dag.evictedEntries;peak=std::max(peak,session.dag.peakRetainedPayload);
  }
  check(peak<=budget,"retained budget");if(!budget)check(!reused&&evicted>0,"zero budget control");else if(budget>65536)check(reused>0,"shared canonical subtree control");
  std::cout<<"SESSION budget="<<budget<<" stages="<<16<<" reused="<<reused<<" computed="<<computed<<" evicted="<<evicted<<" peak_payload="<<peak<<" session_ms="<<warm<<" fresh_ms="<<cold<<"\n"<<std::flush;
 }
 std::cout<<"CHECK stages="<<stages<<"\n";
}catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 1;}}
