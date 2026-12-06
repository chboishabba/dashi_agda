// Matched scaling referee: canonical midpoint trace and exact root.
// Reuse the existing independent GCD oracle, not a second pi consumer.
#define PAPER9_TRACE_DAG_NO_MAIN
#include "check_pi_valuation_trace_dag.cpp"
#undef PAPER9_TRACE_DAG_NO_MAIN
// Exact SPF parity against original independent sieve; irregular growth and shrink.
static void atlasCheck(){
 paper9_valuation::Atlas a(0);size_t checked=0;
 for(unsigned n:{1u,2u,3u,49u,50u,97u,96u,1000u,1001u,65537u,65536u,200000u}){
  a.extend(n);std::vector<unsigned> expected(n+1);
  for(unsigned p=2;p<=n;++p)if(!expected[p]){expected[p]=p;if(p<=n/p)for(unsigned j=p*p;j<=n;j+=p)if(!expected[j])expected[j]=p;}
  for(unsigned i=0;i<=n;++i){check(a.spf[i]==expected[i],"SPF mismatch");++checked;}
 }
 std::cout<<"ATLAS checks="<<checked<<"\n";
}
int main(int argc,char** argv){try{
 atlasCheck();
 // One base/rotation per invocation permits bounded, resumable campaigns.
 // Default is the two fully measured small/medium depths.
 check(argc<=3,"usage: scaling [base [rotation]]");
 std::vector<unsigned> bases{7144u,71430u};
 unsigned first=0,last=3;
 if(argc>=2){auto base=std::stoul(argv[1]);check(base>0&&base<=2500000u,"base bounds");bases={static_cast<unsigned>(base)};}
 if(argc==3){auto rep=std::stoul(argv[2]);check(rep<3,"rotation bounds");first=static_cast<unsigned>(rep);last=first+1;}
 for(unsigned base:bases){
  std::vector<unsigned> roots{base,2*base,4*base};
  std::vector<Triple> expected;std::vector<std::string> traces;
  for(auto n:roots){std::ostringstream out;expected.push_back(reference(0,n,out));traces.push_back(out.str());}
  for(unsigned rep=first;rep<last;++rep)for(unsigned j=0;j<3;++j){unsigned mode=(rep+j)%3;
   TraceDAG session(factorBytes,canonical,64u*1024u*1024u,mode==2);
   double total=0,atlas=0;uint64_t reused=0,slots=0;size_t payload=0,atlasBytes=0;
   for(size_t i=0;i<roots.size();++i){std::ostringstream out;auto n=roots[i],next=i+1<roots.size()?roots[i+1]:0;auto start=Clock::now();
    Triple x;
    if(mode==0){TraceDAG fresh(factorBytes,canonical,0,false);x=fresh.run(n,0,out,4);atlas+=fresh.atlasMs;slots+=fresh.atlasNewSlots;}
    else{x=session.run(n,next,out,4);session.retry();}
    total+=elapsed(start);check(same(x,expected[i])&&out.str()==traces[i],"root/trace mismatch");
   }
   if(mode){atlas=session.atlasMs;slots=session.atlasNewSlots;reused=session.reusedMerges;payload=session.peakRetainedPayload;atlasBytes=session.residentAtlas.spf.capacity()*sizeof(unsigned);}
   std::cout<<"SAMPLE base="<<base<<" rep="<<rep<<" mode="<<mode<<" total_ms="<<total<<" atlas_ms="<<atlas<<" slots="<<slots<<" reused="<<reused<<" payload="<<payload<<" atlas_bytes="<<atlasBytes<<"\n"<<std::flush;
  }
 }
}catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}}
