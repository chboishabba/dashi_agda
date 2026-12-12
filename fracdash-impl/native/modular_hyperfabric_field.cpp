// Johl Brown / DASHI: modulus-bound operation admission and exact character
// execution on the existing graph. Classical Pocklington and finite DFT.
// C++20 / Boost / GMP. Research reference; not a constant-time crypto API.
#define DASHI_HYPERFABRIC_OPERATIONS_LIBRARY
#include "modular_hyperfabric_operations.cpp"
#include "../../scripts/reference/grh_character_crt_exact.c"
#include <map>
namespace dashi::hyperfabric::operations {
enum class Authority { ring=0, prime_base=1 };
static void checkModulus(const Z& q,const Limits& l){require(q>=3&&q%2==1&&width(q)<=l.value_bits,"modulus");}
// V3 adds modulus and authority to the original operation-labelled V2 graph.
// The original schema and small signed atom encoding remain unchanged.
Word encodeV3(const Program& p,const Z& q,Authority a,const Limits& l={}){
 checkModulus(q,l);require(a==Authority::ring||a==Authority::prime_base,"authority");
 Limits ml=l;ml.digits=std::min(l.value_bits,l.trits);
 Word out{1,-1,int(a)};putNat(out,q,ml);putWord(out,encodeV2(p,l),l);return out;
}
struct ScopedProgram {Z modulus;Authority authority;Word inner;};
ScopedProgram decodeV3(const Word& w,const Limits& l={}){
 require(w.size()<=l.trits,"trit limit");for(int x:w)require(x>=-1&&x<=1,"trit");
 Limits ml=l;ml.digits=std::min(l.value_bits,l.trits);Cursor c{w,ml};
 require(c.take()==1&&c.take()==-1,"modulus schema");int a=c.take();require(a==0||a==1,"authority");
 Z q=c.nat();checkModulus(q,l);auto inner=getWord(c);require(c.p==w.size(),"trailing trits");return {std::move(q),Authority(a),std::move(inner)};
}
// A validated certificate is bound to the exact immutable modulus. Never
// infer primality from a ring label, a caller boolean or a probable-prime pass.
class AdmissionV3 {
 const Z modulus;const Authority authority;const Limits limits;AdmissionV2 inner;
 AdmissionV3(Context c,Z q,Authority a,Limits l):modulus(q),authority(a),limits(l),inner(std::move(c),std::move(q),l){}
public:
 static AdmissionV3 ring(Context c,Z q,Limits l={}){return AdmissionV3(std::move(c),std::move(q),Authority::ring,l);}
 static AdmissionV3 primeBase(Context c,Z q,const pock_dag& g,std::size_t root,Limits l={}){
  checkModulus(q,l);require(width(q)<=POCK_BITS&&g.len<=POCK_NODES&&root<g.len&&dashi_pock_verify(&g),"prime certificate");
  char text[POCK_BITS+2];mpz_get_str(text,10,g.nodes[root].n);require(q==Z(text),"certificate modulus");
  return AdmissionV3(std::move(c),std::move(q),Authority::prime_base,l);
 }
 Answer read(const Bytes& bytes,const View& v){auto p=decodeV3(unpack(bytes,limits),limits);require(p.modulus==modulus&&p.authority==authority,"modulus/authority scope");return inner.read(pack(p.inner,limits),v);}
 Answer readAuxiliaryField(const Bytes& bytes,const View& v){require(modulus==FIELD&&authority==Authority::prime_base,"auxiliary field scope");return read(bytes,v);}
 const Z& admittedModulus() const {return modulus;}
 Authority admittedAuthority() const {return authority;}
};
// Encode field constants using the original small signed atoms and shared
// binary doubling DAG; no widening of the existing wire atom semantics.
struct CharacterBuilder {
 Builder b;std::map<uint64_t,std::size_t> constants;
 explicit CharacterBuilder(Context ctx,Limits l={}):b(std::move(ctx),l){require(field_admit(),"auxiliary root authority");}
 std::size_t constant(uint64_t n){require(n<FIELD,"field constant");auto it=constants.find(n);if(it!=constants.end())return it->second;
  std::size_t root;if(n<=2)root=b.atom(int(n));else{auto h=constant(n/2);root=b.fork(Op::plus,h,h);if(n&1)root=b.fork(Op::plus,root,constant(1));}constants.emplace(n,root);return root;
 }
 // Same cyclic axes, phase convention and scaling as the existing CRT
 // transform. Each stage reads only original input roots or prior roots.
 std::vector<std::size_t> dft(unsigned q,std::vector<std::size_t> roots,bool inverse){
  unit_chart c;require(chart(q,&c),"character chart");
  require(roots.size()==c.n,"character shape");unsigned stride=1;
  for(unsigned a=0;a<c.axes;++a){unsigned m=c.radix[a],block=m*stride;uint64_t w=fpow(GENERATOR,(FIELD-1)/m);if(inverse)w=fpow(w,FIELD-2);
   auto out=roots;for(unsigned base=0;base<c.n;base+=block)for(unsigned s=0;s<stride;++s)for(unsigned k=0;k<m;++k){std::vector<std::size_t> terms;uint64_t step=fpow(w,k),phase=1;
    for(unsigned j=0;j<m;++j){terms.push_back(b.fork(Op::times,roots[base+s+j*stride],constant(phase)));phase=phase*step%FIELD;}
    out[base+s+k*stride]=b.sum(terms);
   }roots=std::move(out);stride=block;
  }
  if(inverse){auto scale=constant(fpow(c.n,FIELD-2));for(auto& r:roots)r=b.fork(Op::times,r,scale);}return roots;
 }
};
static uint64_t canonical(const Z& r){Z x=r%FIELD;if(x<0)x+=FIELD;return x.convert_to<uint64_t>();}
} // namespace
#ifdef DASHI_HYPERFABRIC_FIELD_TEST
int main(){using namespace dashi::hyperfabric;using namespace dashi::hyperfabric::operations;
 Context ctx{1,2,3};std::size_t refusals=0,checks=0,modes=0,folds=0,cells=0;auto ck=[&](bool b){require(b,"test failure");++checks;};auto reject=[&](auto f){try{f();}catch(const std::runtime_error&){++refusals;return;}throw std::runtime_error("expected refusal");};
 pock_dag g;dashi_pock_init(&g);mpz_t n;mpz_init_set_ui(n,2);ck(dashi_pock_append(&g,n,nullptr,0,0));
 for(unsigned p:{3,5,7,17}){mpz_set_ui(n,p);pock_factor f[2]={{0,1,0},{1,1,0}};size_t len=1;if(p==5)f[0].exponent=2;if(p==7)len=2;if(p==17)f[0].exponent=4;ck(dashi_pock_append(&g,n,f,len,64));}
 mpz_set_ui(n,FIELD);pock_factor factor{0,24,0};ck(dashi_pock_append(&g,n,&factor,1,64)&&dashi_pock_verify(&g)&&field_admit());size_t fieldRoot=g.len-1;
 Builder b(ctx);auto a=b.atom(2),r=b.fork(Op::plus,a,a);View view{{1},{r}};
 auto ring5=AdmissionV3::ring(ctx,5),ring9=AdmissionV3::ring(ctx,9);auto prime7=AdmissionV3::primeBase(ctx,7,g,3);
 auto wire5=pack(encodeV3(b.p,5,Authority::ring)),wire9=pack(encodeV3(b.p,9,Authority::ring)),wire7=pack(encodeV3(b.p,7,Authority::prime_base));
 ck(ring5.read(wire5,view).values[0].r==-1);ck(ring9.read(wire9,view).values[0].r==4);ck(prime7.read(wire7,view).values[0].r==-3);ck(ring9.read(wire9,view).hit);
 reject([&]{ring5.read(wire9,view);});reject([&]{ring9.read(wire7,view);});reject([&]{prime7.read(pack(encodeV3(b.p,7,Authority::ring)),view);});
 reject([&]{AdmissionV3::primeBase(ctx,9,g,3);});reject([&]{AdmissionV3::primeBase(ctx,7,g,2);});reject([&]{AdmissionV3::primeBase(ctx,7,g,g.len);});
 auto saved=g.nodes[3].factors[0].witness;g.nodes[3].factors[0].witness=1;reject([&]{AdmissionV3::primeBase(ctx,7,g,3);});g.nodes[3].factors[0].witness=saved;
 reject([&]{ring9.read(pack(encodeV2(b.p)),view);});auto bad=wire9;bad.pop_back();reject([&]{ring9.read(bad,view);});
 auto stale=b.p;stale.graph.context.consumer=4;reject([&]{ring9.read(pack(encodeV3(stale,9,Authority::ring)),view);});reject([&]{ring9.read(wire9,View{{1},{999}});});ck(ring9.read(wire9,view).hit);
 auto wide=AdmissionV3::primeBase(ctx,FIELD,g,fieldRoot);ck(wide.admittedModulus()==FIELD&&wide.admittedAuthority()==Authority::prime_base);
 // The same V3 envelope admits a modulus larger than a machine word.
 ck(mpz_set_str(n,"461168601842738790401",10)==0);pock_factor wideFactor{0,64,0};ck(dashi_pock_append(&g,n,&wideFactor,1,64));
 Z large("461168601842738790401");auto largeField=AdmissionV3::primeBase(ctx,large,g,g.len-1);Builder big(ctx);auto br=big.atom(2);for(unsigned i=0;i<80;++i)br=big.fork(Op::plus,br,br);
 Z expected=(Z(1)<<81)%large;if(expected>large/2)expected-=large;auto bw=pack(encodeV3(big.p,large,Authority::prime_base));ck(largeField.read(bw,View{{1},{br}}).values[0].r==expected);reject([&]{wide.read(bw,View{{1},{br}});});
 // Source histogram: independently checked complete small prime DAG.
 pock_dag source;dashi_pock_init(&source);for(unsigned v=2;v<=500;++v){mpz_set_ui(n,v);pock_factor f[POCK_FACTORS];size_t len=0;unsigned rem=v-1;
  for(size_t j=0;j<source.len&&rem>1;++j){unsigned long p=mpz_get_ui(source.nodes[j].n);if(rem%p)continue;unsigned e=0;while(rem%p==0){rem/=p;++e;}f[len++]={j,e,0};}
  ck(rem==1);bool p=true;for(unsigned d=2;d<=v/d;++d)if(v%d==0){p=false;break;}ck(dashi_pock_append(&source,n,f,len,64)==p);
 }ck(dashi_pock_verify(&source));
 reject([&]{prime7.readAuxiliaryField(wire7,view);});auto ringAux=AdmissionV3::ring(ctx,FIELD);reject([&]{ringAux.readAuxiliaryField(pack(encodeV3(b.p,FIELD,Authority::ring)),view);});
 CharacterBuilder invalid(ctx);reject([&]{invalid.dft(49,{},false);});reject([&]{invalid.dft(9,{},false);});
 uint64_t hist[CRT_MAX],spectrum[CRT_MAX],direct[CRT_MAX],projected[CRT_MAX];unit_chart c,coarse;
 for(unsigned Q:{1,8,9,27,45,135}){ck(chart(Q,&c));std::fill_n(hist,CRT_MAX,0);for(size_t j=0;j<source.len;++j)++hist[mpz_fdiv_ui(source.nodes[j].n,Q)];
  ck(forward_counts(&c,hist,spectrum));CharacterBuilder cb(ctx);std::vector<std::size_t> roots;for(unsigned i=0;i<c.n;++i)roots.push_back(cb.constant(hist[c.residue[i]]));
  auto forward=cb.dft(Q,roots,false),inverse=cb.dft(Q,forward,true);View fv{{c.n},forward},iv{{c.n},inverse};auto wire=pack(encodeV3(cb.b.p,FIELD,Authority::prime_base));
  auto fa=wide.readAuxiliaryField(wire,fv),ia=wide.readAuxiliaryField(wire,iv);ck(!fa.hit&&ia.hit&&ia.counts.cells==0);cells+=fa.counts.cells;
  for(unsigned i=0;i<c.n;++i){ck(canonical(fa.values[i].r)==spectrum[i]);ck(canonical(ia.values[i].r)==hist[c.residue[i]]);++modes;}
  for(unsigned q=1;q<=Q;++q)if(Q%q==0){ck(chart(q,&coarse));ck(project(&c,&coarse,spectrum,hist,direct));CharacterBuilder child(ctx);std::vector<std::size_t> selected;
   for(unsigned k=0;k<coarse.n;++k){unsigned j;ck(inflate(&c,&coarse,k,&j));selected.push_back(child.constant(canonical(fa.values[j].r)));}
   auto cr=child.dft(q,selected,true);auto answer=wide.readAuxiliaryField(pack(encodeV3(child.b.p,FIELD,Authority::prime_base)),View{{coarse.n},cr});std::fill_n(projected,CRT_MAX,0);
   for(unsigned i=0;i<coarse.n;++i)projected[coarse.residue[i]]=canonical(answer.values[i].r);
   for(unsigned i=0;i<Q;++i)if(c.index[i]<0)projected[i%q]+=hist[i];
   for(unsigned i=0;i<q;++i){ck(projected[i]==direct[i]);++folds;}
  }
 }
 dashi_pock_clear(&source);dashi_pock_clear(&g);mpz_clear(n);std::cout<<"PASS checks="<<checks<<" refusals="<<refusals<<" modes="<<modes<<" folds="<<folds<<" forward_inverse_cells="<<cells<<"\n";
}
#endif
