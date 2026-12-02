// Exact certificate adapter for the ORIGINAL GMP quotient/residual owner.
// Do not change the benchmark source or its pinned blob. Lean consumer:
// Integration.Paper9GmpCertificate.gmpAdmission (source-written).
// No external proof status is inferred from executing this binary.
#define main paper9_original_benchmark_main
#include "check_pi_gmp_quotient_residual.cpp"
#undef main
#include <fstream>
#include <limits>
#include <cstdint>
#include <optional>
#include <map>
#include <array>
#include <filesystem>
#include "pi_p0_certified_prefix_batch.hpp"
#include "pi_p0_affine_edge_retry.hpp"
#include "pi_p0_valuation_trace_dag.hpp"
#include "pi_p0_stable_prefix_forest.hpp"
#include "pi_p0_canonical_trace_cache.hpp"
#include "pi_p0_prefix_checkpoint.hpp"
#include <fcntl.h>
#include <unistd.h>
#include "pi_p0_peeled_corner.hpp"

static void require(bool b, const char* msg) {
 if (!b) throw std::runtime_error(msg);
}

// Proof-replay mode: same midpoint split and threshold branch as split().
// Emit postorder nodes with the literal exact cross-GCD division equations.
// The normal fast path calls original split without allocating a trace.
// Compact trace: deterministic midpoint topology and leaves; retain only
// positive projective cancellation factors in postorder. Zero byte count
// denotes g=1, not a zero factor. All integers are big-endian.
static void writeU32(std::ostream& out,uint32_t x) {
 unsigned char bytes[4]={static_cast<unsigned char>(x>>24),static_cast<unsigned char>(x>>16),
                         static_cast<unsigned char>(x>>8),static_cast<unsigned char>(x)};
 out.write(reinterpret_cast<const char*>(bytes),4);
}
static void writeFactor(std::ostream& out,const Z& g) {
 require(g>0,"nonpositive compact factor");
 if(g==1){writeU32(out,0);return;}
 size_t bytes=(mpz_sizeinbase(g.get_mpz_t(),2)+7)/8,count=0;
 require(bytes<=std::numeric_limits<uint32_t>::max(),"compact factor too large");
 std::vector<unsigned char> buf(bytes);
 mpz_export(buf.data(),&count,1,1,1,0,g.get_mpz_t());
 require(count==bytes,"compact factor length mismatch");
 writeU32(out,static_cast<uint32_t>(count));
 out.write(reinterpret_cast<const char*>(buf.data()),count);
}
static Triple reducedMerge(Triple l,Triple r,unsigned width,unsigned threshold,std::ostream& out) {
  require(l.q>0&&r.q>0,"nonpositive child denominator");
  Z g=1;
  if(width>=threshold){
   mpz_gcd(g.get_mpz_t(),l.p.get_mpz_t(),r.q.get_mpz_t());
   require(g>0,"invalid cross gcd");
   if(g!=1){
    mpz_divexact(l.p.get_mpz_t(),l.p.get_mpz_t(),g.get_mpz_t());
    mpz_divexact(r.q.get_mpz_t(),r.q.get_mpz_t(),g.get_mpz_t());
   }
  }
  require(r.q>0,"nonpositive reduced denominator");
  // g * merged = original left * original right, by distributivity.
  // Use original split arithmetic with in-place products and fused addmul.
  mpz_mul(l.t.get_mpz_t(),l.t.get_mpz_t(),r.q.get_mpz_t());
  mpz_addmul(l.t.get_mpz_t(),l.p.get_mpz_t(),r.t.get_mpz_t());
  mpz_mul(l.p.get_mpz_t(),l.p.get_mpz_t(),r.p.get_mpz_t());
  mpz_mul(l.q.get_mpz_t(),l.q.get_mpz_t(),r.q.get_mpz_t());
  require(l.q>0,"nonpositive joined denominator");
  writeFactor(out,g);
  return l;
}
static Triple traceSplit(unsigned a,unsigned b,unsigned threshold,std::ostream& out,bool compact=false,bool reduced=false) {
 if(a==b){if(!compact)out<<"empty "<<a<<"\n";return {1,1,0};}
 if(b-a==1){
  auto v=split(a,b,threshold);
  if(!compact)out<<"leaf "<<a<<" "<<v.p<<" "<<v.q<<" "<<v.t<<"\n";
  return v;
 }
 unsigned m=a+(b-a)/2;
 auto l=traceSplit(a,m,threshold,out,compact,reduced),r=traceSplit(m,b,threshold,out,compact,reduced);
 require(l.q>0&&r.q>0,"nonpositive child denominator");
 // Same original signed projective merge; gcd divides both coordinates
 // by construction. Keep the factor, not copies of unreduced products.
 // The independent compact reader rechecks both exact divisions.
 if(reduced){
  require(compact,"reduced merge requires compact trace");
  return reducedMerge(std::move(l),std::move(r),b-a,threshold,out);
 }
 Z g=1,lp=l.p,rq=r.q;
 if(b-a>=threshold){
  mpz_gcd(g.get_mpz_t(),l.p.get_mpz_t(),r.q.get_mpz_t());
  require(g>0,"invalid cross gcd");
  mpz_divexact(lp.get_mpz_t(),l.p.get_mpz_t(),g.get_mpz_t());
  mpz_divexact(rq.get_mpz_t(),r.q.get_mpz_t(),g.get_mpz_t());
 }
 require(rq>0&&l.p==g*lp&&r.q==g*rq,"inexact gcd witness");
 Triple v{lp*r.p,l.q*rq,l.t*rq+lp*r.t};
 require(v.q>0,"nonpositive joined denominator");
 // The proof's reducedCoordinates: common factor on every coordinate.
 require(g*v.p==l.p*r.p&&g*v.q==l.q*r.q&&
         g*v.t==l.t*r.q+l.p*r.t,"signed reduction mismatch");
 if(compact)writeFactor(out,g);
 else out<<"join "<<a<<" "<<m<<" "<<b<<" "<<g<<" "<<lp<<" "<<rq
    <<" "<<v.p<<" "<<v.q<<" "<<v.t<<"\n";
 return v;
}

// The canonical midpoint tree is a path-indexed DAG. Only a literal
// [a,b) subtree shared by the next tree can retain its reduced gauge.
// Cache entries are a disjoint frontier, not all overlapping ancestors.
// Trace spans reference one private stage stream; no per-node trace copy.
struct PrefixDAG {
 using Key=std::pair<unsigned,unsigned>;
 struct Entry {Triple value;std::streamoff begin,length;};
 using Frontier=std::map<Key,Entry>;
 static constexpr size_t cap=4096;
 static constexpr unsigned minWidth=4;
 Frontier old,next;
 std::optional<std::stringstream> previous;
 uint64_t hits=0,reusedMerges=0,computedMerges=0,retainedNodes=0,reopenedBytes=0;
 size_t peakEntries=0;
 static bool canonical(unsigned root,unsigned a,unsigned b){
  unsigned l=0,r=root;
  if(a>=b||b>root)return false;
  while(l!=a||r!=b){
   unsigned m=l+(r-l)/2;
   if(r-l<=1)return false;
   if(b<=m)r=m;
   else if(a>=m)l=m;
   else return false;
  }
  return true;
 }
 static std::streamoff pos(std::stringstream& out){
  auto p=out.tellp();require(p!=std::streampos(-1),"trace offset failed");
  return static_cast<std::streamoff>(p);
 }
 void reopen(const Entry& e,std::stringstream& out){
  require(previous.has_value()&&e.begin>=11&&e.length>0,"invalid retained span");
  previous->clear();previous->seekg(e.begin);
  require(bool(*previous),"retained seek failed");
  std::array<char,16384> buf;
  auto left=e.length;
  while(left>0){
   auto take=static_cast<std::streamsize>(std::min<std::streamoff>(left,buf.size()));
   previous->read(buf.data(),take);
   require(previous->gcount()==take,"retained span truncated");
   out.write(buf.data(),take);require(bool(out),"retained span write failed");
   left-=take;
  }
  reopenedBytes+=static_cast<uint64_t>(e.length);
 }
 Triple walk(unsigned a,unsigned b,unsigned nextRoot,std::stringstream& out,bool retain=true){
  if(b-a==1)return split(a,b,2);
  // Do not retain nested coordinates: at most one frontier owner per leaf.
  const bool keep=retain&&next.size()<cap&&b-a>=minWidth&&canonical(nextRoot,a,b);
  const auto begin=keep?pos(out):0;
  auto it=old.find({a,b});
  Triple value;
  if(it!=old.end()){
   reopen(it->second,out);
   value=std::move(it->second.value);
   old.erase(it);
   ++hits;reusedMerges+=b-a-1;
  }else{
   unsigned m=a+(b-a)/2;
   // A selected ancestor owns the entire span; descendants cannot also
   // be retained. If the next root changes again, a missed cache entry
   // is reconstructed rather than relying on a stale gauge.
   auto l=walk(a,m,nextRoot,out,retain&&!keep);
   auto r=walk(m,b,nextRoot,out,retain&&!keep);
   value=reducedMerge(std::move(l),std::move(r),b-a,2,out);
   ++computedMerges;
  }
  if(keep){
   next.emplace(Key{a,b},Entry{value,begin,pos(out)-begin});
   ++retainedNodes;
   peakEntries=std::max(peakEntries,old.size()+next.size());
  }
  return value;
 }
 void retry(std::stringstream&& stage){
  // The rejected admission is never published. Only deterministic
  // source subtrees (not its floor or root witness) may be reopened.
  old=std::move(next);next.clear();
  previous.emplace(std::move(stage));
 }
};
struct Window {
 Z lowN,lowD,highN,highD;
};
static Window window(const Triple& a,const Triple& b,const Z& r,const Z& scale) {
 require(a.q>0&&b.q>0&&a.t>0&&b.t>0&&scale>0,"invalid interval denominators");
 const Triple* lo=&a;const Triple* hi=&b;
 if(a.t*b.q>b.t*a.q)std::swap(lo,hi);
 return {Z(426880)*r*hi->q,scale*hi->t,
         Z(426880)*(r+1)*lo->q,scale*lo->t};
}

static void writeReceipt(std::ostream& o,unsigned digits,unsigned n,unsigned bits,
                         const Triple& a,const Triple& b,const Z& r,const Z& scale,
                         const Window& w,const std::string& x) {
 o<<"schema paper9-gmp-native-coordinate-v1\n";
 o<<"formal_status source_written_unaccepted\n";
 o<<"digits "<<digits<<"\ncutoff "<<n<<"\nroot_bits "<<bits<<"\n";
 o<<"prefix "<<a.p<<" "<<a.q<<" "<<a.t<<"\n";
 o<<"next_prefix "<<b.p<<" "<<b.q<<" "<<b.t<<"\n";
 o<<"sqrt "<<r<<" "<<scale<<"\n";
 o<<"low "<<w.lowN<<" "<<w.lowD<<"\n";
 o<<"high "<<w.highN<<" "<<w.highD<<"\n";
 o<<"floor "<<x<<"\nsha "<<paper9_prefix_batch::digest(x)<<"\n";
}

static int runCertificate(int argc,char** argv,paper9_valuation::TraceDAG* session=nullptr,unsigned requestedNext=0,paper9_valuation::StableForest* forestSession=nullptr,paper9_valuation::SharedPrefixSession* sharedSession=nullptr) {
 try {
  const bool batch=argc>=2&&std::string(argv[1])=="--batch";
  const std::string mode=(!batch&&argc==5)?argv[4]:"";
  const bool valuation1=mode=="--compact-trace-valuation1";
  const bool valuation4=mode=="--compact-trace-valuation4";
  const bool valuationAdaptive=mode=="--compact-trace-valuation4-adaptive";
  const bool gcd4=mode=="--compact-trace-gcd4";
  const bool sharedMode=mode=="--compact-trace-stable-forest-peeled";
  const bool forestMode=sharedMode||mode=="--compact-trace-uncached-forest-peeled";
  const bool peeled=forestMode||mode=="--compact-trace-valuation4-dag-peeled";
  const bool valuationDAGAdaptive=(!forestMode&&peeled)||mode=="--compact-trace-valuation4-dag-adaptive";
  const bool valuationDAG=valuationDAGAdaptive||mode=="--compact-trace-valuation4-dag";
  const bool parallelMode=valuation1||valuation4||valuationAdaptive||valuationDAG||gcd4||forestMode;
  const bool adaptive=forestMode||valuationDAGAdaptive||valuationAdaptive||mode=="--compact-trace-fused-adaptive";
  const bool dag=mode=="--compact-trace-fused-adaptive"||mode=="--compact-trace-fused-dag";
  const bool reduced=parallelMode||dag||(!batch&&argc==5&&std::string(argv[4])=="--compact-trace-fused-reduced");
  const bool fused=reduced||(!batch&&argc==5&&std::string(argv[4])=="--compact-trace-fused");
  const bool compact=fused||(!batch&&argc==5&&std::string(argv[4])=="--compact-trace");
  if((batch&&argc<4)||(!batch&&(argc<2||(argc>4&&!compact)))){
   std::cerr<<"usage: paper9_gmp_native_certificate digits [receipt-path] [trace-path [--compact-trace|--compact-trace-fused|--compact-trace-fused-reduced|--compact-trace-fused-dag|--compact-trace-fused-adaptive|--compact-trace-valuation1|--compact-trace-valuation4|--compact-trace-valuation4-adaptive|--compact-trace-gcd4|--compact-trace-valuation4-dag|--compact-trace-valuation4-dag-adaptive|--compact-trace-valuation4-dag-peeled|--compact-trace-uncached-forest-peeled|--compact-trace-stable-forest-peeled]] or --batch receipt-path|- depth...\n";
   return 2;
  }
  auto parseDepth=[](const char* arg){
   std::string s(arg);size_t end=0;
   require(!s.empty()&&s.find_first_not_of("0123456789")==std::string::npos,"invalid depth");
   auto d=std::stoull(s,&end);
   require(end==s.size()&&d<=std::numeric_limits<unsigned>::max()/16,"digits overflow");
   return static_cast<unsigned>(d);
  };
  std::vector<unsigned> requested;
  if(batch){for(int i=3;i<argc;++i)requested.push_back(parseDepth(argv[i]));}
  else requested.push_back(parseDepth(argv[1]));
  unsigned digits=*std::max_element(requested.begin(),requested.end()),n=digits/14+2;
  auto started=Clock::now();unsigned attempts=0;
#ifdef PAPER9_TEST_SERIES_SHORT
  n=n>static_cast<unsigned>(PAPER9_TEST_SERIES_SHORT)+2?n-PAPER9_TEST_SERIES_SHORT:2;
#endif
  // Compile-time stress knobs are used only by the local acceptance test.
  // The ordinary production precision schedule is unchanged.
#ifdef PAPER9_TEST_GUARD_BITS
  unsigned bits=static_cast<unsigned>(std::max(1LL,static_cast<long long>(std::ceil(digits*std::log2(10.0)))+PAPER9_TEST_GUARD_BITS));
#else
  unsigned bits=static_cast<unsigned>(std::ceil(digits*std::log2(10.0)))+64;
#endif
  unsigned traceTraversals=0,discardedTraces=0;
  std::optional<PrefixDAG> prefixDAG;
  if(dag)prefixDAG.emplace();
  std::optional<paper9_valuation::TraceDAG> ownedValuationDAG;
  paper9_valuation::TraceDAG* valuationTraceDAG=nullptr;
  if(valuationDAG){
   if(session){
    valuationTraceDAG=session;
    session->hits=session->reusedMerges=session->computedMerges=session->retainedNodes=session->reopenedBytes=session->evictedEntries=0;
    session->peakEntries=session->old.size();session->peakRetainedPayload=session->retainedPayload;
    session->atlasNewSlots=0;session->atlasMs=0;
   }else{ownedValuationDAG.emplace(writeFactor,PrefixDAG::canonical);valuationTraceDAG=&*ownedValuationDAG;}
  }
  require(!session||valuationDAG,"session requires valuation DAG");
  require(!forestSession||(forestMode&&!sharedMode),"forest session requires unshared forest mode");
  require(!sharedSession||sharedMode,"shared session requires shared mode");
  std::optional<paper9_valuation::SharedPrefixSession> ownedShared;
  if(sharedMode&&!sharedSession)ownedShared.emplace(64u*1024u*1024u);
  auto* shared=sharedMode?(sharedSession?sharedSession:&*ownedShared):nullptr;
  std::optional<paper9_valuation::StableForest> ownedForest;
  if(forestMode&&!sharedMode&&!forestSession)ownedForest.emplace(64u*1024u*1024u);
  auto* forest=shared?&shared->arithmetic:(forestMode?(forestSession?forestSession:&*ownedForest):nullptr);
  std::optional<paper9_valuation::StableForest::Entry> forestRoot;
  uint64_t forestRequests=0,forestComputed=0,forestReused=0;
  double forestTraceMs=0;
  uint64_t scheduledMerges=0,rootReuseMerges=0;
  unsigned rootRepairs=0,seriesRepairs=0,squareSlackRepairs=0;
  std::optional<Triple> savedRoot,savedAdjacent;
  std::optional<paper9_peeled::Pair> peeledPair;
  uint64_t peeledBuilds=0,peeledReuses=0;
  std::optional<std::stringstream> savedTrace;
  Z decimal,five;
  if(peeled)mpz_ui_pow_ui(five.get_mpz_t(),5,digits);
  else mpz_ui_pow_ui(decimal.get_mpz_t(),10,digits);
  for(;;) {
   ++attempts;
   require(n<std::numeric_limits<unsigned>::max()/6,"prefix index overflow");
   // One private buffer per attempted stage. Never publish a failed
   // stage, and never allocate a trace stream on the ordinary path.
   std::optional<std::ostringstream> staged;
   std::optional<std::stringstream> reducedStage;
   Triple a,b;
   const bool reuseRoot=savedRoot.has_value();
   if(reuseRoot){
    require(adaptive&&savedAdjacent.has_value()&&savedTrace.has_value(),"invalid retained root");
    a=std::move(*savedRoot);b=std::move(*savedAdjacent);
    reducedStage.emplace(std::move(*savedTrace));
    savedRoot.reset();savedAdjacent.reset();savedTrace.reset();
    rootReuseMerges+=n-1;
   }else if(reduced){
    reducedStage.emplace(std::ios::in|std::ios::out|std::ios::binary);
    reducedStage->write("P9GCD1\n",7);writeU32(*reducedStage,n);
    if(forestMode){
     forestRoot=forest->request(n,true,4);a=forestRoot->value->x;
     ++forestRequests;forestComputed+=forest->stats.joins;forestReused+=forest->stats.reused;
     // Only header is staged; the original canonical trace is generated
     // AFTER strict admission, never on a discarded series/root attempt.
    }else if(valuationDAG){
     const unsigned nextRoot=session?requestedNext:n+std::max(1u,n/16);
     scheduledMerges+=n-1;
     a=valuationTraceDAG->run(n,nextRoot,*reducedStage);
     require(valuationTraceDAG->computedMerges+valuationTraceDAG->reusedMerges==scheduledMerges,"valuation DAG merge accounting");
    }else if(dag){
     const unsigned nextRoot=n+std::max(1u,n/16);
     scheduledMerges+=n-1;
     a=prefixDAG->walk(0,n,nextRoot,*reducedStage);
     require(prefixDAG->computedMerges+prefixDAG->reusedMerges==scheduledMerges,"DAG merge accounting");
    }else if(parallelMode){
     // The donor atlas is immutable across concurrent subtree evaluation.
     // Same literal midpoint tree and positive projective factors.
     std::optional<paper9_valuation::Atlas> atlas;
     if(!gcd4)atlas.emplace(6*n);
     a=paper9_valuation::walk(0,n,atlas?&*atlas:nullptr,
       valuation1?1:4,true,&*reducedStage,writeFactor).x;
    }else a=traceSplit(0,n,2,*reducedStage,true,true);
    require(bool(*reducedStage),"staged reduced trace write failed");
    if(!forestMode)++traceTraversals;
   }else if(fused){
    staged.emplace(std::ios::out|std::ios::binary);
    staged->write("P9GCD1\n",7);writeU32(*staged,n);
    a=traceSplit(0,n,2,*staged,true);
    require(bool(*staged),"staged trace write failed");
    ++traceTraversals;
   }else a=split(0,n,2);
   // Original production recurrence for the adjacent prefix: retain
   // the same compressed a, signed leaf P, and exact positive Q.
   Triple leaf;
   if(!reuseRoot){
    leaf=split(n,n+1,2);
    b=Triple{a.p*leaf.p,a.q*leaf.q,a.t*leaf.q+a.p*leaf.t};
   }
   Z scale=Z(1)<<bits,r,radicand=10005*scale*scale;
   mpz_sqrt(r.get_mpz_t(),radicand.get_mpz_t());
   require(r*r<=radicand&&radicand<(r+1)*(r+1),"invalid strict floor sqrt");
   Window w;Z x;bool admitted=false;
   if(peeled){
    if(!reuseRoot){peeledPair.emplace(a,b,n);++peeledBuilds;}
    else {require(peeledPair.has_value(),"missing peeled root");++peeledReuses;}
    const auto& pair=*peeledPair;
    x=pair.high().bucket(r,five,bits,digits);
    // The literal source parity orders positive adjacent sums. Compare
    // the upper shifted numerator directly; no second large division.
    admitted=pair.low().belowSuccessor(r+1,five,bits,digits,x);
    if(admitted)w=window(a,b,r,scale); // literal unchanged receipt
   }else{
    w=window(a,b,r,scale);
    require(w.lowN*w.highD<=w.highN*w.lowD,"inverted interval");
    x=floor_div(w.lowN*decimal,w.lowD);
    require(x*w.lowD<=w.lowN*decimal&&w.lowN*decimal<(x+1)*w.lowD,
            "invalid lower floor");
    admitted=w.highN*decimal<(x+1)*w.highD;
   }
   if(admitted){
    if(forestMode){
     auto t0=Clock::now();require(forestRoot.has_value(),"missing forest root");
     if(shared)shared->canonical(n,*forestRoot,*reducedStage,writeFactor);
     else{
      auto ledger=paper9_valuation::canonicalLedger(0,n,forest->atlas,4,*reducedStage,writeFactor);
      require(paper9_valuation::SharedPrefixSession::sameLedger(ledger.p,forestRoot->value->p)&&paper9_valuation::SharedPrefixSession::sameLedger(ledger.q,forestRoot->value->q),"canonical ledger mismatch");
     }
     ++traceTraversals;forestTraceMs+=elapsed(t0);
    }
    const double computeMs=elapsed(started);
    const std::string output=x.get_str();
    const auto receiptStarted=Clock::now();
    if(argc>=3&&(!batch||std::string(argv[2])!="-")){
     std::ofstream out(argv[2]);require(bool(out),"cannot open receipt");
     writeReceipt(out,digits,n,bits,a,b,r,scale,w,output);
     out.close();
     require(bool(out),"receipt write failed");
    }
    if(!batch&&(argc==4||compact)){
     std::ofstream trace(argv[3],std::ios::binary);require(bool(trace),"cannot open trace");
     if(reduced){
      // Stream the admitted buffer directly; no str() publication copy.
      reducedStage->seekg(0);
      require(bool(*reducedStage),"cannot rewind admitted trace");
      trace<<reducedStage->rdbuf();
     }else if(fused){
      // Same admitted source, same factor bytes, no second traversal.
      const std::string bytes=staged->str();
      trace.write(bytes.data(),static_cast<std::streamsize>(bytes.size()));
     }else{
     if(compact){trace.write("P9GCD1\n",7);writeU32(trace,n);}
     else trace<<"paper9-postorder-v1 "<<n<<"\n";
     auto t=traceSplit(0,n,2,trace,compact);
     ++traceTraversals;
     require(t.p==a.p&&t.q==a.q&&t.t==a.t,"trace not original source split");
     if(!compact){
      trace<<"leaf "<<n<<" "<<leaf.p<<" "<<leaf.q<<" "<<leaf.t<<"\n";
      trace<<"append "<<n<<" "<<b.p<<" "<<b.q<<" "<<b.t<<"\n";
     }
     }
     trace.close();
     require(bool(trace),"trace write failed");
    }
    const double receiptMs=elapsed(receiptStarted);
    const auto consumerStarted=Clock::now();
    if(batch){
     for(unsigned depth:requested){
      auto view=paper9_prefix_batch::prefix(output,digits,depth);
      std::cout<<"BATCH digits="<<depth<<" source_digits="<<digits
               <<" sha="<<paper9_prefix_batch::digest(view)<<"\n";
     }
     std::cout<<"BATCH_SUMMARY source_digits="<<digits<<" requests="<<requested.size()
              <<" attempts="<<attempts<<" compute_ms="<<computeMs
              <<" receipt_ms="<<receiptMs<<" consumer_ms="<<elapsed(consumerStarted)
              <<" total_ms="<<elapsed(started)<<"\n";
    }
    if(compact)std::cout<<"TRACE_SUMMARY mode="<<(forestMode?(sharedMode?"stable_forest_peeled":"uncached_forest_peeled"):(peeled?"valuation4_dag_peeled":(valuationDAG?(valuationDAGAdaptive?"valuation4_dag_adaptive":"valuation4_dag"):(parallelMode?(valuation1?"valuation1":(valuation4?"valuation4":(gcd4?"gcd4":"valuation4_adaptive"))):(adaptive?"fused_adaptive":(dag?"fused_dag":(reduced?"fused_reduced":(fused?"fused":"post_admission"))))))))
      <<" attempts="<<attempts<<" trace_traversals="<<traceTraversals
      <<" source_traversals="<<(forestMode?forestRequests:(fused?traceTraversals:attempts+traceTraversals))
      <<" discarded_traces="<<discardedTraces<<"\n";
    if(dag)std::cout<<"DAG_SUMMARY hits="<<prefixDAG->hits
      <<" reused_merges="<<prefixDAG->reusedMerges<<" computed_merges="<<prefixDAG->computedMerges
      <<" scheduled_merges="<<scheduledMerges<<" retained_nodes="<<prefixDAG->retainedNodes
      <<" peak_entries="<<prefixDAG->peakEntries<<" reopened_bytes="<<prefixDAG->reopenedBytes<<"\n";
    if(valuationDAG)std::cout<<"DAG_SUMMARY hits="<<valuationTraceDAG->hits
      <<" reused_merges="<<valuationTraceDAG->reusedMerges<<" computed_merges="<<valuationTraceDAG->computedMerges
      <<" scheduled_merges="<<scheduledMerges<<" retained_nodes="<<valuationTraceDAG->retainedNodes
      <<" peak_entries="<<valuationTraceDAG->peakEntries<<" reopened_bytes="<<valuationTraceDAG->reopenedBytes
      <<" retained_payload="<<valuationTraceDAG->retainedPayload<<" peak_retained_payload="<<valuationTraceDAG->peakRetainedPayload
      <<" evicted_entries="<<valuationTraceDAG->evictedEntries<<" payload_budget="<<valuationTraceDAG->payloadBudget
      <<" atlas_new_slots="<<valuationTraceDAG->atlasNewSlots
      <<" atlas_microseconds="<<static_cast<uint64_t>(valuationTraceDAG->atlasMs*1000)
      <<" atlas_resident_bytes="<<valuationTraceDAG->residentAtlas.spf.capacity()*sizeof(unsigned)<<"\n";
    if(forestMode)std::cout<<"FOREST_SUMMARY requests="<<forestRequests<<" computed_merges="<<forestComputed
      <<" reused_merges="<<forestReused<<" retained_payload="<<(shared?shared->retained():forest->stableBytes+(forest->last.value?paper9_valuation::StableForest::payload(forest->last):0))
      <<" peak_retained_payload_upper="<<forest->peakStableBytes+(shared?shared->trace.peak:0)
      <<" peak_retained_payload="<<forest->peakStableBytes+(shared?shared->trace.peak:0)
      <<" payload_budget="<<(shared?shared->budget:forest->budget)
      <<" trace_computed_merges="<<(shared?shared->trace.computed:static_cast<uint64_t>(n-1))
      <<" trace_reused_merges="<<(shared?shared->trace.reused:0)
      <<" trace_retained_payload="<<(shared?shared->trace.retained:0)<<" trace_microseconds="<<static_cast<uint64_t>(forestTraceMs*1000)<<"\n";
    if(shared)std::cout<<"CANONICAL_CACHE_SUMMARY computed_merges="<<shared->trace.computed
      <<" reused_merges="<<shared->trace.reused<<" hits="<<shared->trace.hits
      <<" retained_payload="<<shared->trace.retained<<" peak_retained_payload="<<shared->trace.peak
      <<" payload_budget="<<shared->trace.budget<<" evicted_entries="<<shared->trace.evicted<<"\n";
    if(peeled)std::cout<<"PEELED_SUMMARY builds="<<peeledBuilds<<" reuses="<<peeledReuses<<"\n";
    if(adaptive)std::cout<<"REPAIR_SUMMARY root_repairs="<<rootRepairs
      <<" series_repairs="<<seriesRepairs<<" square_slack_repairs="<<squareSlackRepairs
      <<" root_reused_merges="<<rootReuseMerges<<"\n";
    if(session)session->retry();
    // No proof receipt is asserted here. Kernel acceptance is separate.
    std::cout<<"CERT digits="<<digits<<" cutoff="<<n<<" bits="<<bits
             <<" sha="<<paper9_prefix_batch::digest(output)<<"\n";
    return 0;
   }
   if(fused&&!adaptive)++discardedTraces;
#ifdef PAPER9_TEST_MAX_ATTEMPTS
   require(attempts<PAPER9_TEST_MAX_ATTEMPTS,"test attempt cap before admission");
#endif
   unsigned dn=std::max(1u,n/16),db=std::max(32u,bits/16);
   require(n<=std::numeric_limits<unsigned>::max()-dn&&
           bits<=std::numeric_limits<unsigned>::max()-db,"retry overflow");
   if(adaptive){
    const Triple* lo=&a;const Triple* hi=&b;
    if(a.t*b.q>b.t*a.q)std::swap(lo,hi);
    using paper9_affine_retry::Repair;
    if(peeled&&decimal==0)mpz_ui_pow_ui(decimal.get_mpz_t(),10,digits);
    auto repair=paper9_affine_retry::selectRepair(x,Z(426880)*decimal,
                                                 lo->t,lo->q,hi->t,hi->q);
    if(repair!=Repair::ExtendSeries){
     // Square slack selects repair; never bypass literal admission.
     ++rootRepairs;
     if(repair==Repair::AdmitBySquareSlack)++squareSlackRepairs;
     savedRoot.emplace(std::move(a));savedAdjacent.emplace(std::move(b));
     savedTrace.emplace(std::move(*reducedStage));
     bits+=db;continue;
    }
    ++seriesRepairs;if(!forestMode)++discardedTraces;
   }
   if(dag)prefixDAG->retry(std::move(*reducedStage));
   if(valuationDAG)valuationTraceDAG->retry();
   n+=dn;bits+=db;
  }
 } catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}

// Known batch consumers should still use --batch (one maximum-depth floor).
// A session produces separate literal certificates for a sequence of requests,
// retaining only canonical subtrees. Raw receipts are candidate files, not
// independently replayed immutable proof bundles.
int main(int argc,char** argv){
 const bool resumeMode=argc>=2&&std::string(argv[1])=="--session-forest-resume";
 const bool sharedMode=resumeMode||(argc>=2&&std::string(argv[1])=="--session-forest");
 const bool forestMode=argc>=2&&std::string(argv[1])=="--session-uncached";
 if(argc<2||(!sharedMode&&!forestMode&&std::string(argv[1])!="--session"))return runCertificate(argc,argv);
 try{
  require(argc>=(resumeMode?6:5),"usage: --session|--session-uncached|--session-forest NEW_DIRECTORY RETAINED_BYTES depth...; --session-forest-resume NEW_DIRECTORY RETAINED_BYTES SNAPSHOT|- depth...");
  auto number=[](const std::string& s){
   require(!s.empty()&&s.find_first_not_of("0123456789")==std::string::npos,"invalid unsigned session argument");
   size_t end=0;auto n=std::stoull(s,&end);require(end==s.size(),"invalid session number");return n;
  };
  auto budget=number(argv[3]);require(budget<=std::numeric_limits<size_t>::max(),"budget overflow");
  std::vector<unsigned> depths;
  for(int i=resumeMode?5:4;i<argc;++i){auto n=number(argv[i]);require(n<=139999972u,"session cutoff bound");depths.push_back(static_cast<unsigned>(n));}
  auto folder=std::filesystem::path(argv[2]);require(std::filesystem::create_directory(folder),"session needs a new private directory");
  paper9_valuation::TraceDAG session(writeFactor,PrefixDAG::canonical,static_cast<size_t>(budget));
  paper9_valuation::StableForest forest(static_cast<size_t>(budget));
  paper9_valuation::SharedPrefixSession shared(static_cast<size_t>(budget));
  if(resumeMode&&std::string(argv[4])!="-"){
   auto start=Clock::now();auto input=std::filesystem::path(argv[4]);
   require(std::filesystem::is_regular_file(std::filesystem::symlink_status(input)),"snapshot must be a regular file");
   auto bytes=std::filesystem::file_size(input);require(bytes<=SIZE_MAX,"snapshot length");
   std::ifstream in(input,std::ios::binary);require(bool(in),"snapshot open");
   paper9_valuation::PrefixCheckpoint::restore(in,shared.arithmetic,static_cast<size_t>(bytes));
   std::cout<<"CHECKPOINT_RESTORE cutoff="<<shared.arithmetic.lastN<<" bytes="<<bytes<<" elapsed_ms="<<elapsed(start)<<" authority=exact_replay\n"<<std::flush;
  }
  auto syncPath=[](const std::filesystem::path& p,int flags){
   int fd=::open(p.c_str(),flags|O_CLOEXEC);require(fd>=0,"checkpoint sync open");
   int ok=::fsync(fd);int closed=::close(fd);require(ok==0&&closed==0,"checkpoint sync");
  };
  for(size_t i=0;i<depths.size();++i){
   auto stem=folder/("candidate-"+std::to_string(i));
   std::array<std::string,5> a{argv[0],std::to_string(depths[i]),stem.string()+".receipt",stem.string()+".trace",sharedMode?"--compact-trace-stable-forest-peeled":(forestMode?"--compact-trace-uncached-forest-peeled":"--compact-trace-valuation4-dag-peeled")};
   std::array<char*,5> v;for(size_t j=0;j<a.size();++j)v[j]=a[j].data();
   unsigned next=i+1<depths.size()?depths[i+1]/14+2:0;
   if(runCertificate(5,v.data(),(forestMode||sharedMode)?nullptr:&session,next,forestMode?&forest:nullptr,sharedMode?&shared:nullptr))return 1;
   if(resumeMode&&shared.arithmetic.last.value&&shared.arithmetic.lastN<=paper9_valuation::PrefixCheckpoint::defaultReplayLimit){
    auto start=Clock::now();auto tmp=stem.string()+".checkpoint.tmp",final=stem.string()+".checkpoint";
    {std::ofstream out(tmp,std::ios::binary|std::ios::trunc);require(bool(out),"checkpoint open");
     paper9_valuation::PrefixCheckpoint::write(out,shared.arithmetic);out.close();require(bool(out),"checkpoint close");}
    syncPath(tmp,O_RDONLY);require(!std::filesystem::exists(final),"checkpoint destination exists");
    std::filesystem::rename(tmp,final);syncPath(folder,O_RDONLY|O_DIRECTORY);
    std::cout<<"CHECKPOINT_SAVED index="<<i<<" cutoff="<<shared.arithmetic.lastN<<" bytes="<<std::filesystem::file_size(final)
     <<" elapsed_ms="<<elapsed(start)<<" independent_replay=pending\n"<<std::flush;
   }
   std::cout<<"SESSION_CANDIDATE index="<<i<<" digits="<<depths[i]<<" next_cutoff="<<next
    <<" retained_payload="<<(sharedMode?shared.retained():(forestMode?forest.stableBytes+(forest.last.value?paper9_valuation::StableForest::payload(forest.last):0):session.retainedPayload))<<" independent_replay=pending\n"<<std::flush;
  }
  return 0;
 }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
