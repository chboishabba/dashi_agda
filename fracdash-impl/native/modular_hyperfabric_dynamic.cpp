// Johl Brown / DASHI. Dynamic certified field -> original V3 graph.
// Reuses #1576 CT plan and original V3 arithmetic, no new wire schema.
// Compile grh_character_graph_bridge.c as C11; link this C++20 TU with GMP.
#include "modular_hyperfabric_field.cpp"
#include <memory>
#include "modular_hyperfabric_convolution_demand.hpp"
extern "C" {
void *dashi_graph_open(unsigned,uint64_t);
void dashi_graph_close(void*);
uint64_t dashi_graph_prime(const void*);
unsigned dashi_graph_order(const void*);
uint64_t dashi_graph_phase(const void*,uint64_t);
unsigned dashi_graph_split(const void*,unsigned);
unsigned dashi_graph_joint_order(const void*);
unsigned dashi_graph_kind(const void*,unsigned);
const void *dashi_graph_kernel(void*,unsigned);
unsigned dashi_graph_kernel_length(const void*);
uint64_t dashi_graph_kernel_scale(const void*);
void dashi_graph_kernel_copy(const void*,unsigned*,uint64_t*,uint64_t*,uint64_t*,unsigned*);
size_t dashi_graph_nodes(const void*);
size_t dashi_graph_node(const void*,size_t,mpz_ptr);
void dashi_graph_factor(const void*,size_t,size_t,size_t*,unsigned*,unsigned long*);
int dashi_graph_inflate(const void*,unsigned,unsigned,unsigned*);
int dashi_graph_reference(const void*,const uint64_t*,uint64_t*);
int dashi_graph_histogram(const unsigned char*,size_t,uint64_t,uint64_t,unsigned,uint64_t*,size_t);
#ifdef DASHI_DYNAMIC_GRAPH_TEST
size_t dashi_graph_fixture(unsigned char*,size_t,unsigned);
#endif
}
namespace dashi::hyperfabric::operations {
using Roots=std::vector<std::size_t>;
class DynamicGraph {
 const unsigned Q;const uint64_t bound;const Context ctx;const Limits lim;
 std::unique_ptr<void,decltype(&dashi_graph_close)> field;
 uint64_t prime;unsigned order;unit_chart fine;
 Builder b;std::map<uint64_t,std::size_t> constants;
 // Immutable per-section input plans; hist is only the current exact sum.
 // All old root IDs retain their original meaning in the append-only builder.
 std::vector<uint64_t> hist;const std::vector<uint64_t> initialHist;Roots spectrum;
 struct Delta {
  std::vector<uint64_t> hist;std::unique_ptr<demand::CT> plan;
  std::map<unsigned,std::unique_ptr<demand::CT>> inverse;
 };
 std::vector<Delta> deltas;
 demand::ResidentModes cumulative;
 static constexpr std::size_t maxDeltas=32;
 std::unique_ptr<demand::ConvolutionRows> convolutionRows;
 std::size_t raderKernels=0,blueKernels=0;
 std::unique_ptr<demand::CT> forwardPlan;std::map<unsigned,std::unique_ptr<demand::CT>> inversePlans;
 std::map<unsigned,demand::ResidentModes> projected;
 std::map<std::tuple<Op,std::size_t,std::size_t>,std::size_t> forks;
 demand::Paid<Receipt> paid;std::size_t paidBits=0;bool paidAdmitted=false;
public:
 explicit DynamicGraph(unsigned q,uint64_t B,Context c,std::vector<uint64_t> counts,Limits l={}):Q(q),bound(B),ctx(c),lim(l),field(dashi_graph_open(q,B),dashi_graph_close),prime(0),order(0),b(c,l),hist(std::move(counts)),initialHist(hist){
  require(bool(field)&&chart_any(Q,&fine),"dynamic field/chart");prime=dashi_graph_prime(field.get());order=dashi_graph_order(field.get());require(prime>bound,"mass bound");
  require(hist.size()==Q,"histogram shape");uint64_t mass=0;for(auto n:hist){require(n<=bound-mass,"histogram mass");mass+=n;}
  convolutionRows=std::make_unique<demand::ConvolutionRows>(order);
  forwardPlan=makePlan(fine,false);
 }
 // Plans contain callbacks into this builder; its address is immutable.
 DynamicGraph(const DynamicGraph&)=delete;DynamicGraph& operator=(const DynamicGraph&)=delete;
 DynamicGraph(DynamicGraph&&)=delete;DynamicGraph& operator=(DynamicGraph&&)=delete;
 unsigned jointOrder() const{return dashi_graph_joint_order(field.get());}
 uint64_t fieldPrime() const{return prime;}
 unsigned phaseOrder() const{return order;}
 uint64_t phaseRoot() const{return dashi_graph_phase(field.get(),1%order);}
 unsigned modeCount() const{return fine.n;}
 // Export only the chart actually used by the resident builder. The
 // Rust qualification consumer independently checks mixed-radix
 // coordinates and evaluates literal character sums. No new planner.
 bool copyChart(unsigned* axes,unsigned* radix,unsigned* gen,size_t cap,
                unsigned* residues,size_t n) const{
  if(!axes||!radix||!gen||!residues||cap<fine.axes||n!=fine.n)return false;
  *axes=fine.axes;
  std::copy(fine.radix,fine.radix+fine.axes,radix);
  std::copy(fine.gen,fine.gen+fine.axes,gen);
  std::copy(fine.residue,fine.residue+fine.n,residues);
  return true;
 }
 std::size_t generation() const{return deltas.size();}
 // Trusted local exact-census adapter, not a proof decoder. The Rust
 // owner admits complete interval scopes before calling this method.
 // No field reselection, no reinterpretation of cached CT input points.
 // A failed shape/mass/resource check does not publish a new generation.
 void appendHistogram(const std::vector<uint64_t>& counts){
  require(counts.size()==Q&&deltas.size()<maxDeltas,"resident section scope");
  uint64_t mass=0;for(auto n:hist){require(n<=bound-mass,"old histogram mass");mass+=n;}
  for(auto n:counts){require(n<=bound-mass,"resident total mass");mass+=n;}
  auto next=hist;for(unsigned i=0;i<Q;++i)next[i]+=counts[i];
  Delta delta{counts,makePlan(fine,false),{}};
  deltas.push_back(std::move(delta)); // all fallible staging before publication
  hist.swap(next);spectrum.clear();
  // Both forward and inverse plans are section-local immutable inputs.
  // Existing projection folds reopen only their missing suffix as well.
 }
 std::pair<std::size_t,std::size_t> convolutionKernels() const{return {raderKernels,blueKernels};}
 static DynamicGraph fromTranscript(unsigned q,uint64_t B,Context c,const Bytes& bytes,uint64_t lo,uint64_t hi,Limits l={}){
  require(q&&q<=CRT_MAX,"histogram modulus");std::vector<uint64_t> counts(q);require(dashi_graph_histogram(bytes.data(),bytes.size(),lo,hi,q,counts.data(),counts.size()),"complete proof transcript");return DynamicGraph(q,B,c,std::move(counts),l);
 }
 // The vector borrow is invalidated by append; copied root IDs stay valid.
 const Roots& forwardRoots(){if(spectrum.empty()){Roots all;for(unsigned k=0;k<fine.n;++k)all.push_back(mode(k));spectrum=std::move(all);}return spectrum;}
 std::size_t compiledCells() const{return b.p.tags.size();}
 Roots selectModes(const std::vector<unsigned>& ks){for(auto k:ks)require(k<fine.n,"mode scope");Roots out;for(auto k:ks)out.push_back(mode(k));return out;}
 bool reference(uint64_t* out) const{return dashi_graph_reference(field.get(),hist.data(),out);}
 AdmissionV3 admission() const {
  auto g=std::make_unique<pock_dag>();dashi_pock_init(g.get());
  struct Clear {pock_dag* g;~Clear(){dashi_pock_clear(g);}} clear{g.get()};
  const auto n=dashi_graph_nodes(field.get());require(n&&n<=POCK_NODES,"certificate nodes");
  for(size_t i=0;i<n;++i){auto& v=g->nodes[g->len++];mpz_init(v.n);v.len=dashi_graph_node(field.get(),i,v.n);require(v.len<=POCK_FACTORS,"certificate factors");
   for(size_t j=0;j<v.len;++j){auto& f=v.factors[j];dashi_graph_factor(field.get(),i,j,&f.child,&f.exponent,&f.witness);}}
  return AdmissionV3::primeBase(ctx,Z(prime),*g,n-1,lim);
 }
private:
 std::size_t constant(uint64_t n){require(n<prime,"field constant");auto it=constants.find(n);if(it!=constants.end())return it->second;
  std::size_t r;if(n<2)r=b.atom(int(n));else{auto h=constant(n/2);r=b.fork(Op::plus,h,h);if(n&1)r=b.fork(Op::plus,r,constant(1));}constants.emplace(n,r);return r;
 }
 static std::vector<unsigned> axisShape(const unit_chart& c){return {c.radix,c.radix+c.axes};}
 std::size_t sharedFork(Op op,std::size_t a,std::size_t c){auto key=std::make_tuple(op,a,c);auto it=forks.find(key);if(it!=forks.end())return it->second;auto r=b.fork(op,a,c);forks.emplace(key,r);return r;}
 std::size_t multiply(std::size_t r,uint64_t p){if(p==1)return r;return sharedFork(Op::times,r,constant(p));}
 std::size_t sum(const Roots& x){require(!x.empty(),"sum");auto r=x[0];for(std::size_t i=1;i<x.size();++i)r=sharedFork(Op::plus,r,x[i]);return r;}
 demand::Kernel loadKernel(unsigned n){
  demand::Kernel h;h.n=n;h.kind=dashi_graph_kind(field.get(),n);if(!h.kind)return h;
  const void* p=dashi_graph_kernel(field.get(),n);require(p,"certified convolution kernel");
  h.m=dashi_graph_kernel_length(p);require(h.m&&h.m<=8192,"convolution storage");h.scale=dashi_graph_kernel_scale(p);
  h.perm.resize(h.m);h.chirp.resize(n);h.spectrum.resize(h.m);h.phase.resize(h.m);h.split.resize(h.m+1);
  dashi_graph_kernel_copy(p,h.perm.data(),h.chirp.data(),h.spectrum.data(),h.phase.data(),h.split.data());
  if(h.kind==1)++raderKernels;else ++blueKernels;return h;
 }
 std::unique_ptr<demand::CT> makePlan(const unit_chart& c,bool inverse){
  return std::make_unique<demand::CT>(order,axisShape(c),inverse,[this](const Roots& x,unsigned step,unsigned k){
   return convolutionRows->get(x,step,k,[this](unsigned n){return loadKernel(n);},
    [this](uint64_t n){return constant(n);},[this](std::size_t r,uint64_t p){return multiply(r,p);},
    [this](const Roots& rs){return sum(rs);});
  });
 }
 template<class Input> std::size_t coefficient(demand::CT& plan,unsigned k,Input input){
  return plan.get(k,input,[&](unsigned n){return dashi_graph_split(field.get(),n);},
   [&](std::size_t r,uint64_t e){return multiply(r,dashi_graph_phase(field.get(),e));},
   [&](const Roots& x){return sum(x);});
 }
 std::size_t sectionMode(std::size_t section,unsigned k){
  if(!section)return coefficient(*forwardPlan,k,[&](unsigned i){return constant(initialHist[fine.residue[i]]);});
  auto& d=deltas.at(section-1);
  return coefficient(*d.plan,k,[&](unsigned i){return constant(d.hist[fine.residue[i]]);});
 }
 std::size_t mode(unsigned k){
  require(k<fine.n,"mode scope");
  // A previously paid mode reopens only its missing delta plans and
  // exact addition edges. An unqueried mode traverses all its sections.
  return cumulative.get(k,deltas.size(),
   [&](unsigned mode){return sectionMode(0,mode);},
   [&](std::size_t i,unsigned mode){return sectionMode(i+1,mode);},
   [&](std::size_t a,std::size_t b){return sharedFork(Op::plus,a,b);});
 }
 std::size_t sectionProjection(std::size_t section,const unit_chart& coarse,unsigned a){
  unsigned q=coarse.q;
  auto& plans=section?deltas.at(section-1).inverse:inversePlans;
  const auto& bins=section?deltas.at(section-1).hist:initialHist;
  auto& ptr=plans[q];if(!ptr)ptr=makePlan(coarse,true);
  Z p=prime;uint64_t inv=boost::multiprecision::powm(Z(coarse.n),p-2,p).convert_to<uint64_t>();
  std::size_t r=constant(0);
  if(coarse.index[a]>=0){
   r=coefficient(*ptr,unsigned(coarse.index[a]),[&](unsigned k){unsigned j;require(dashi_graph_inflate(field.get(),q,k,&j),"inflate");return sectionMode(section,j);});
   r=multiply(r,inv);
  }
  // Retain the original nonunit sideband in its OWN section. A fine
  // nonunit can become a unit in the coarse chart.
  for(unsigned i=a;i<Q;i+=q)if(fine.index[i]<0&&bins[i])r=sharedFork(Op::plus,r,constant(bins[i]));
  return r;
 }
 std::size_t directMode(unsigned k){
  require(k<fine.n,"mode scope");Roots terms;
  for(unsigned j=0;j<fine.n;++j){unsigned a=j,bk=k;uint64_t e=0;for(unsigned i=0;i<fine.axes;++i){unsigned m=fine.radix[i];e+=uint64_t(order/m)*(a%m)*(bk%m);a/=m;bk/=m;}
   terms.push_back(multiply(constant(hist[fine.residue[j]]),dashi_graph_phase(field.get(),e%order)));}
  return sum(terms);
 }
public:
 struct PortfolioAnswer {Roots roots;Answer answer;std::size_t quoted;};
 // Opt-in bounded portfolio. Both equivalent routes are compiled in the
 // same field/graph. Only execution-cell work is minimized; compilation
 // and retained graph resources are not free. Default readPaid unchanged.
 PortfolioAnswer readBestModes(const std::vector<unsigned>& ks){
  require(!ks.empty()&&ks.size()<=8,"portfolio scope");for(unsigned k:ks)require(k<fine.n,"mode scope");
  std::vector<Roots> alternatives;for(unsigned k:ks)alternatives.push_back({mode(k),directMode(k)});
  auto choice=paid.choose(b.p.tags.size(),alternatives,[&](std::size_t i){const auto& c=b.p.graph.cells[i];return c.atom?Roots{}:Roots{c.left,c.right};});
  auto result=readPaid(choice.roots);require(result.counts.cells==choice.missing,"portfolio quote mismatch");
  return {std::move(choice.roots),std::move(result),choice.missing};
 }
 Roots projectSelected(unsigned q,const std::vector<unsigned>& residues){
  unit_chart c;require(q&&Q%q==0&&chart_any(q,&c),"projection scope");for(auto a:residues)require(a<q,"residue scope");
  auto& fold=projected[q];Roots out;
  for(auto a:residues)out.push_back(fold.get(a,deltas.size(),
    [&](unsigned a){return sectionProjection(0,c,a);},
    [&](std::size_t i,unsigned a){return sectionProjection(i+1,c,a);},
    [&](std::size_t a,std::size_t b){return sharedFork(Op::plus,a,b);}));
  return out;
 }
 Roots project(unsigned q){require(q&&q<=Q&&Q%q==0,"projection scope");std::vector<unsigned> a;for(unsigned i=0;i<q;++i)a.push_back(i);return projectSelected(q,a);}
 // Local immutable source/compiler scope only. External wire readers still
 // use ScopedDynamicRead and independently bind the exact V3 frame.
 Answer readPaid(const Roots& roots){
  if(!paidAdmitted){auto checked=admission();(void)checked;paidAdmitted=true;}
  // The private builder is append-only and validates every inserted reference.
  // The paid closure checks every new edge; avoid a whole-graph validation scan.
  require(b.p.tags.size()==b.p.graph.cells.size()&&b.p.tags.size()<=lim.cells,"cell scope");Counts cost;cost.retainedBits=paidBits;Z p=prime;
  auto result=paid.read(b.p.tags.size(),roots,[&](std::size_t i){const auto& c=b.p.graph.cells[i];return c.atom?Roots{}:Roots{c.left,c.right};},
   [&](std::size_t i,auto lookup){return evaluateCell(b.p,i,p,lim,cost,lookup);});
  paidBits=cost.retainedBits;return {std::move(result.first),cost,result.second==0};
 }
 // Backwards dependency closure for transferable V3 wire bytes; the private
 // builder and paid table already compile and evaluate on demand.
 std::pair<Program,View> restrict(const Roots& roots) const {
  require(!roots.empty(),"empty demand");validate(b.p,lim);std::vector<bool> live(b.p.tags.size());for(auto i:roots){require(i<live.size(),"root scope");live[i]=true;}
  for(size_t i=live.size();i-->0;)if(live[i]&&!b.p.graph.cells[i].atom){auto c=b.p.graph.cells[i];live[c.left]=live[c.right]=true;}
  Builder out(ctx,lim);Roots map(live.size());for(size_t i=0;i<live.size();++i)if(live[i]){auto c=b.p.graph.cells[i];map[i]=c.atom?out.atom(c.coefficient):out.fork(b.p.tags[i],map[c.left],map[c.right]);}
  Roots selected;for(auto i:roots)selected.push_back(map[i]);return {std::move(out.p),View{{selected.size()},std::move(selected)}};
 }
 Bytes wire(const Program& p) const {return pack(encodeV3(p,Z(prime),Authority::prime_base,lim),lim);}
 uint64_t readback(const Z& r) const {Z x=r%prime;if(x<0)x+=prime;return x.convert_to<uint64_t>();}
};
// Receiver keeps the expected compiled bytes and roots. V3 alone only
// establishes modular arithmetic, not that an arbitrary graph is a DFT.
class ScopedDynamicRead {
 AdmissionV3 receiver;const Bytes expected;const View view;
 ScopedDynamicRead(const DynamicGraph& g,std::pair<Program,View> selected):receiver(g.admission()),expected(g.wire(selected.first)),view(std::move(selected.second)){}
public:
 ScopedDynamicRead(const DynamicGraph& g,const Roots& roots):ScopedDynamicRead(g,g.restrict(roots)){}
 const Bytes& bytes() const{return expected;}
 Answer read(const Bytes& bytes){require(bytes==expected,"compiled graph identity");return receiver.read(bytes,view);}
};
} // namespace
#ifdef DASHI_RESIDENT_ABI
// Local qualification ABI. The Rust scope/Histogram owner is the caller;
// raw C counts are not proof-bearing. Exceptions never cross the ABI.
using ResidentGraph=dashi::hyperfabric::operations::DynamicGraph;
extern "C" {
void* dashi_resident_open(unsigned q,uint64_t bound,const uint64_t* bins,size_t n){
 try{
  if(!bins||!q||q>CRT_MAX||n!=q)return nullptr;
  dashi::hyperfabric::Limits l;l.cells=1500000;l.table_bits=160000000;l.trits=100000000;
  return new ResidentGraph(q,bound,{1,2,3},std::vector<uint64_t>(bins,bins+n),l);
 }catch(...){return nullptr;}
}
void dashi_resident_close(void* h){delete static_cast<ResidentGraph*>(h);}
int dashi_resident_info(const void* h,uint64_t* p,unsigned* order,uint64_t* root,unsigned* modes,size_t* gen){
 if(!h||!p||!order||!root||!modes||!gen)return 0;
 const auto& g=*static_cast<const ResidentGraph*>(h);
 *p=g.fieldPrime();*order=g.phaseOrder();*root=g.phaseRoot();*modes=g.modeCount();*gen=g.generation();return 1;
}
int dashi_resident_chart(const void* h,unsigned* axes,unsigned* radix,unsigned* gen,size_t cap,unsigned* residues,size_t n){
 try{
  if(!h||cap>AXES||n>CRT_MAX)return 0;
  return static_cast<const ResidentGraph*>(h)->copyChart(axes,radix,gen,cap,residues,n)?1:0;
 }catch(...){return 0;}
}
int dashi_resident_append(void* h,const uint64_t* bins,size_t n){
 try{if(!h||!bins||!n||n>CRT_MAX)return 0;static_cast<ResidentGraph*>(h)->appendHistogram(std::vector<uint64_t>(bins,bins+n));return 1;}catch(...){return 0;}
}
int dashi_resident_modes(void* h,const unsigned* ks,size_t n,uint64_t* out,size_t* cells,size_t* compiled,int external){
 try{
  if(!h||!ks||!out||!cells||!compiled||!n||n>CRT_MAX||(external!=0&&external!=1))return 0;
  auto& g=*static_cast<ResidentGraph*>(h);auto roots=g.selectModes(std::vector<unsigned>(ks,ks+n));
  auto a=g.readPaid(roots);
  if(external){
   dashi::hyperfabric::operations::ScopedDynamicRead checked(g,roots);
   dashi::hyperfabric::require(checked.read(checked.bytes()).values==a.values,"resident signed replay");
  }
  std::vector<uint64_t> v;for(const auto& x:a.values)v.push_back(g.readback(x.r));
  std::copy(v.begin(),v.end(),out);*cells=a.counts.cells;*compiled=g.compiledCells();return 1;
 }catch(...){return 0;}
}
int dashi_resident_project(void* h,unsigned q,uint64_t* out,size_t n){
 try{
  if(!h||!out||!q||q>CRT_MAX||n!=q)return 0;
  auto& g=*static_cast<ResidentGraph*>(h);auto roots=g.project(q);auto a=g.readPaid(roots);
  std::vector<uint64_t> v;for(const auto& x:a.values)v.push_back(g.readback(x.r));
  std::copy(v.begin(),v.end(),out);return 1;
 }catch(...){return 0;}
}
}
#endif
#ifdef DASHI_DYNAMIC_GRAPH_TEST
int main(){using namespace dashi::hyperfabric;using namespace dashi::hyperfabric::operations;
 size_t checks=0,modes=0,counts=0,refusals=0,full=0,sparse=0;auto ck=[&](bool x){require(x,"test failure");++checks;};auto reject=[&](auto f){try{f();}catch(const std::runtime_error&){++refusals;return;}throw std::runtime_error("expected refusal");};
 const Context ctx{1,2,3};Limits lim;lim.trits=8000000;lim.cells=200000;
 for(unsigned Q:{1,8,9,49,121,343,135}){std::vector<uint64_t> hist(Q);for(unsigned n=2;n<=5000;++n){bool p=true;for(unsigned d=2;d<=n/d;++d)if(n%d==0){p=false;break;}if(p)++hist[n%Q];}
  DynamicGraph g(Q,5000,ctx,hist,lim);uint64_t ref[CRT_MAX];ck(g.reference(ref));
  unit_chart nativeChart;ck(chart_any(Q,&nativeChart));auto initial=g.selectModes({0,nativeChart.n/2});auto firstPaid=g.readPaid(initial);ck(g.readback(firstPaid.values[0].r)==ref[0]&&g.readback(firstPaid.values[1].r)==ref[nativeChart.n/2]);ck(g.readPaid(initial).counts.cells==0);auto initialCells=g.compiledCells();auto f=g.forwardRoots();auto fullPaid=g.readPaid(f);ck(g.compiledCells()>=initialCells&&g.readPaid(f).counts.cells==0);
  ScopedDynamicRead all(g,f);auto fa=all.read(all.bytes());ck(!fa.hit);for(size_t k=0;k<f.size();++k){ck(g.readback(fa.values[k].r)==ref[k]&&fa.values[k]==fullPaid.values[k]);++modes;}
  ck(all.read(all.bytes()).hit);auto bad=all.bytes();bad.back()^=1;reject([&]{all.read(bad);});
  Roots selected{f[0],f[f.size()/2]};ScopedDynamicRead few(g,selected);auto sa=few.read(few.bytes());ck(g.readback(sa.values[0].r)==ref[0]&&g.readback(sa.values[1].r)==ref[f.size()/2]);ck(sa.counts.cells<=fa.counts.cells);full+=fa.counts.cells;sparse+=sa.counts.cells;
  for(unsigned q=1;q<=Q;++q)if(Q%q==0){auto first=g.projectSelected(q,{q-1});auto prior=g.readPaid(first);auto r=g.project(q);auto allPaid=g.readPaid(r);ck(g.readPaid(first).counts.cells==0&&prior.values[0]==allPaid.values[q-1]);ScopedDynamicRead proj(g,r);auto pa=proj.read(proj.bytes());std::vector<uint64_t> want(q);for(unsigned i=0;i<Q;++i)want[i%q]+=hist[i];for(unsigned i=0;i<q;++i){ck(g.readback(pa.values[i].r)==want[i]&&pa.values[i]==allPaid.values[i]);++counts;}}
  auto excess=hist;excess[0]=5001;reject([&]{DynamicGraph invalid(Q,5000,ctx,excess,lim);});reject([&]{g.project(0);});
 }
 Bytes transcript(4u*1024u*1024u);size_t len=dashi_graph_fixture(transcript.data(),transcript.size(),499);ck(len>0);transcript.resize(len);
 auto certified=DynamicGraph::fromTranscript(49,500,ctx,transcript,0,500,lim);auto roots=certified.project(7);ScopedDynamicRead verified(certified,roots);auto answer=verified.read(verified.bytes());uint64_t sum=0;
 for(unsigned i=0;i<7;++i){unsigned want=0;for(unsigned n=2;n<=500;++n){bool p=true;for(unsigned d=2;d<=n/d;++d)if(n%d==0){p=false;break;}if(p&&n%7==i)++want;}ck(certified.readback(answer.values[i].r)==want);sum+=want;}
 ck(sum==95);reject([&]{DynamicGraph::fromTranscript(49,500,ctx,transcript,0,499,lim);});auto corrupt=transcript;corrupt.pop_back();reject([&]{DynamicGraph::fromTranscript(49,500,ctx,corrupt,0,500,lim);});
 Bytes partial(4u*1024u*1024u);len=dashi_graph_fixture(partial.data(),partial.size(),498);ck(len>0);partial.resize(len);reject([&]{DynamicGraph::fromTranscript(49,500,ctx,partial,0,500,lim);});
 // Exercise the actual joint planner's convolution branches on real
 // conductor charts. These are selected roots, not full large spectra.
 std::size_t rader=0,blue=0;
 Limits big=lim;big.cells=1500000;big.table_bits=160000000;big.trits=100000000;
 for(unsigned Q:{1031,1543,2039,2027,4073}){
  std::vector<uint64_t> hist(Q);for(unsigned i=0;i<100;++i)++hist[(17*i*i+3*i+1)%Q];
  DynamicGraph g(Q,5000,ctx,hist,big);unit_chart c;ck(chart_any(Q,&c));
  uint64_t ref[CRT_MAX];ck(g.reference(ref));auto selected=g.selectModes({0,c.n/2,c.n-1});
  auto ans=g.readPaid(selected);ck(g.readback(ans.values[0].r)==ref[0]&&g.readback(ans.values[1].r)==ref[c.n/2]&&g.readback(ans.values[2].r)==ref[c.n-1]);
  ck(g.readPaid(selected).counts.cells==0);
  auto best=g.readBestModes({1,c.n/2+1,c.n-2});ck(g.readback(best.answer.values[0].r)==ref[1]&&g.readback(best.answer.values[1].r)==ref[c.n/2+1]&&g.readback(best.answer.values[2].r)==ref[c.n-2]);ck(g.readBestModes({1,c.n/2+1,c.n-2}).quoted==0);
  auto [r,b]=g.convolutionKernels();rader+=r;blue+=b;
  ScopedDynamicRead external(g,selected);ck(external.read(external.bytes()).values==ans.values);
 }
 // Actual resident graph, with all previous paid roots still valid.
 // Include nonunit bins, an unqueried mode and a second append.
 for(unsigned Q:{1,8,49,121,1031,2039}){
  std::vector<uint64_t> a(Q),b(Q),c(Q),total(Q);
  for(unsigned n=2;n<=500;++n){bool p=true;for(unsigned d=2;d<=n/d;++d)if(n%d==0){p=false;break;}if(p)++(n<=100?a:n<=250?b:c)[n%Q];}
  DynamicGraph g(Q,500,ctx,a,big);auto prime=g.fieldPrime(),root=g.phaseRoot();auto order=g.phaseOrder();unit_chart chart;ck(chart_any(Q,&chart));
  std::vector<unsigned> ks{0,chart.n-1};auto old=g.selectModes(ks);auto oldPaid=g.readPaid(old);auto kernels=g.convolutionKernels();
  // Avoid inadvertently demanding an entire large inverse chart in a
  // selected-mode test. Small charts cover all divisors and nonunits.
  unsigned cq=Q<=121?Q:1;auto oldProjection=g.projectSelected(cq,{0,cq-1});auto oldProjected=g.readPaid(oldProjection);
  for(unsigned step=0;step<2;++step){
   g.appendHistogram(step?c:b);ck(g.generation()==step+1&&g.fieldPrime()==prime&&g.phaseRoot()==root&&g.phaseOrder()==order);
   ck(g.readPaid(old).counts.cells==0&&g.readPaid(old).values==oldPaid.values);
   ck(g.readPaid(oldProjection).counts.cells==0&&g.readPaid(oldProjection).values==oldProjected.values);
   auto selected=g.selectModes({0,chart.n-1,chart.n/2});auto answer=g.readPaid(selected);uint64_t expected[CRT_MAX];ck(g.reference(expected));
   ck(g.readback(answer.values[0].r)==expected[0]&&g.readback(answer.values[1].r)==expected[chart.n-1]&&g.readback(answer.values[2].r)==expected[chart.n/2]);
   ck(g.readPaid(selected).counts.cells==0);
   ScopedDynamicRead external(g,selected);ck(external.read(external.bytes()).values==answer.values);
   for(unsigned i=0;i<Q;++i)total[i]=a[i]+b[i]+(step?c[i]:0);
   auto roots=g.projectSelected(cq,{0,cq-1});auto projected=g.readPaid(roots);
   std::vector<uint64_t> want(cq);for(unsigned i=0;i<Q;++i)want[i%cq]+=total[i];
   ck(g.readback(projected.values[0].r)==want[0]&&g.readback(projected.values[1].r)==want[cq-1]);
   ck(g.readPaid(roots).counts.cells==0);
   if(Q<=121)for(unsigned q=1;q<=Q;++q)if(Q%q==0){
    auto got=g.readPaid(g.project(q));std::vector<uint64_t> fold(q);
    for(unsigned i=0;i<Q;++i)fold[i%q]+=total[i];
    for(unsigned a=0;a<q;++a)ck(g.readback(got.values[a].r)==fold[a]);
   }
  }
  auto gen=g.generation();auto invalid=a;invalid[0]=501;reject([&]{g.appendHistogram(invalid);});ck(g.generation()==gen);
  auto k=g.convolutionKernels();ck(k.first>=kernels.first&&k.second>=kernels.second);
 }
 ck(rader>0&&blue>0);
 std::cout<<"joint_graph_kernels rader="<<rader<<" bluestein="<<blue<<"\n";
 ck(sparse<full);std::cout<<"PASS checks="<<checks<<" modes="<<modes<<" counts="<<counts<<" refusals="<<refusals<<" full_cells="<<full<<" selected_cells="<<sparse<<"\n";
}
#endif
