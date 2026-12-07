// Johl Brown / DASHI. Dynamic certified field -> original V3 graph.
// Reuses #1576 CT plan and original V3 arithmetic, no new wire schema.
// Compile grh_character_graph_bridge.c as C11; link this C++20 TU with GMP.
#include "modular_hyperfabric_field.cpp"
#include <memory>
extern "C" {
void *dashi_graph_open(unsigned,uint64_t);
void dashi_graph_close(void*);
uint64_t dashi_graph_prime(const void*);
unsigned dashi_graph_order(const void*);
uint64_t dashi_graph_phase(const void*,uint64_t);
unsigned dashi_graph_split(const void*,unsigned);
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
 const std::vector<uint64_t> hist;Roots spectrum;
public:
 explicit DynamicGraph(unsigned q,uint64_t B,Context c,std::vector<uint64_t> counts,Limits l={}):Q(q),bound(B),ctx(c),lim(l),field(dashi_graph_open(q,B),dashi_graph_close),prime(0),order(0),b(c,l),hist(std::move(counts)){
  require(bool(field)&&chart_any(Q,&fine),"dynamic field/chart");prime=dashi_graph_prime(field.get());order=dashi_graph_order(field.get());require(prime>bound,"mass bound");spectrum=forward();
 }
 static DynamicGraph fromTranscript(unsigned q,uint64_t B,Context c,const Bytes& bytes,uint64_t lo,uint64_t hi,Limits l={}){
  require(q&&q<=CRT_MAX,"histogram modulus");std::vector<uint64_t> counts(q);require(dashi_graph_histogram(bytes.data(),bytes.size(),lo,hi,q,counts.data(),counts.size()),"complete proof transcript");return DynamicGraph(q,B,c,std::move(counts),l);
 }
 const Roots& forwardRoots() const{return spectrum;}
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
 std::size_t multiply(std::size_t r,uint64_t p){if(p==1)return r;return b.fork(Op::times,r,constant(p));}
 uint64_t phase_at(uint64_t k) const {return dashi_graph_phase(field.get(),k);}
 Roots row(const Roots& x,unsigned step){unsigned n=x.size();if(n==1)return x;unsigned a=dashi_graph_split(field.get(),n);Roots out(n);
  if(!a){for(unsigned k=0;k<n;++k){Roots terms;for(unsigned j=0;j<n;++j)terms.push_back(multiply(x[j],phase_at(uint64_t(step)*j*k)));out[k]=b.sum(terms);}return out;}
  require(a>1&&a<n&&n%a==0,"CT plan");unsigned m=n/a;std::vector<Roots> rows;
  for(unsigned j=0;j<m;++j){Roots in;for(unsigned i=0;i<a;++i)in.push_back(x[j+m*i]);rows.push_back(row(in,step*m%order));}
  for(unsigned r=0;r<a;++r){Roots in;for(unsigned j=0;j<m;++j)in.push_back(multiply(rows[j][r],phase_at(uint64_t(step)*r*j)));auto v=row(in,step*a%order);for(unsigned t=0;t<m;++t)out[r+a*t]=v[t];}return out;
 }
 Roots axes(const unit_chart& c,Roots x,bool inverse){require(x.size()==c.n,"chart shape");unsigned stride=1;
  for(unsigned a=0;a<c.axes;++a){unsigned m=c.radix[a],block=m*stride;require(order%m==0,"axis order");unsigned step=order/m;if(inverse)step=order-step;
   auto out=x;for(unsigned base=0;base<c.n;base+=block)for(unsigned s=0;s<stride;++s){Roots in;for(unsigned j=0;j<m;++j)in.push_back(x[base+s+j*stride]);auto y=row(in,step);for(unsigned k=0;k<m;++k)out[base+s+k*stride]=y[k];}x=std::move(out);stride=block;
  }
  if(inverse){Z p=prime;uint64_t inv=boost::multiprecision::powm(Z(c.n),p-2,p).convert_to<uint64_t>();for(auto& r:x)r=multiply(r,inv);}return x;
 }
 Roots forward(){require(hist.size()==Q,"histogram shape");uint64_t mass=0;for(auto n:hist){require(n<=bound-mass,"histogram mass");mass+=n;}Roots x;for(unsigned i=0;i<fine.n;++i)x.push_back(constant(hist[fine.residue[i]]));return axes(fine,std::move(x),false);}
public:
 Roots project(unsigned q){unit_chart c;require(q&&Q%q==0&&chart_any(q,&c)&&spectrum.size()==fine.n&&hist.size()==Q,"projection scope");Roots x;
  for(unsigned k=0;k<c.n;++k){unsigned j;require(dashi_graph_inflate(field.get(),q,k,&j)&&j<spectrum.size(),"inflate");x.push_back(spectrum[j]);}x=axes(c,std::move(x),true);
  Roots out(q,constant(0));for(unsigned i=0;i<c.n;++i)out[c.residue[i]]=x[i];for(unsigned i=0;i<Q;++i)if(fine.index[i]<0&&hist[i])out[i%q]=b.fork(Op::plus,out[i%q],constant(hist[i]));return out;
 }
 // Backwards dependency closure: full compilation is retained, only selected
 // ancestors enter the V3 execution graph. No claim of pruned planning cost.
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
#ifdef DASHI_DYNAMIC_GRAPH_TEST
int main(){using namespace dashi::hyperfabric;using namespace dashi::hyperfabric::operations;
 size_t checks=0,modes=0,counts=0,refusals=0,full=0,sparse=0;auto ck=[&](bool x){require(x,"test failure");++checks;};auto reject=[&](auto f){try{f();}catch(const std::runtime_error&){++refusals;return;}throw std::runtime_error("expected refusal");};
 const Context ctx{1,2,3};Limits lim;lim.trits=8000000;lim.cells=200000;
 for(unsigned Q:{1,8,9,49,121,343,135}){std::vector<uint64_t> hist(Q);for(unsigned n=2;n<=5000;++n){bool p=true;for(unsigned d=2;d<=n/d;++d)if(n%d==0){p=false;break;}if(p)++hist[n%Q];}
  DynamicGraph g(Q,5000,ctx,hist,lim);auto f=g.forwardRoots();uint64_t ref[CRT_MAX];ck(g.reference(ref));
  ScopedDynamicRead all(g,f);auto fa=all.read(all.bytes());ck(!fa.hit);for(size_t k=0;k<f.size();++k){ck(g.readback(fa.values[k].r)==ref[k]);++modes;}
  ck(all.read(all.bytes()).hit);auto bad=all.bytes();bad.back()^=1;reject([&]{all.read(bad);});
  Roots selected{f[0],f[f.size()/2]};ScopedDynamicRead few(g,selected);auto sa=few.read(few.bytes());ck(g.readback(sa.values[0].r)==ref[0]&&g.readback(sa.values[1].r)==ref[f.size()/2]);ck(sa.counts.cells<=fa.counts.cells);full+=fa.counts.cells;sparse+=sa.counts.cells;
  for(unsigned q=1;q<=Q;++q)if(Q%q==0){auto r=g.project(q);ScopedDynamicRead proj(g,r);auto pa=proj.read(proj.bytes());std::vector<uint64_t> want(q);for(unsigned i=0;i<Q;++i)want[i%q]+=hist[i];for(unsigned i=0;i<q;++i){ck(g.readback(pa.values[i].r)==want[i]);++counts;}}
  auto excess=hist;excess[0]=5001;reject([&]{DynamicGraph invalid(Q,5000,ctx,excess,lim);});reject([&]{g.project(0);});
 }
 Bytes transcript(4u*1024u*1024u);size_t len=dashi_graph_fixture(transcript.data(),transcript.size(),499);ck(len>0);transcript.resize(len);
 auto certified=DynamicGraph::fromTranscript(49,500,ctx,transcript,0,500,lim);auto roots=certified.project(7);ScopedDynamicRead verified(certified,roots);auto answer=verified.read(verified.bytes());uint64_t sum=0;
 for(unsigned i=0;i<7;++i){unsigned want=0;for(unsigned n=2;n<=500;++n){bool p=true;for(unsigned d=2;d<=n/d;++d)if(n%d==0){p=false;break;}if(p&&n%7==i)++want;}ck(certified.readback(answer.values[i].r)==want);sum+=want;}
 ck(sum==95);reject([&]{DynamicGraph::fromTranscript(49,500,ctx,transcript,0,499,lim);});auto corrupt=transcript;corrupt.pop_back();reject([&]{DynamicGraph::fromTranscript(49,500,ctx,corrupt,0,500,lim);});
 Bytes partial(4u*1024u*1024u);len=dashi_graph_fixture(partial.data(),partial.size(),498);ck(len>0);partial.resize(len);reject([&]{DynamicGraph::fromTranscript(49,500,ctx,partial,0,500,lim);});
 ck(sparse<full);std::cout<<"PASS checks="<<checks<<" modes="<<modes<<" counts="<<counts<<" refusals="<<refusals<<" full_cells="<<full<<" selected_cells="<<sparse<<"\n";
}
#endif
