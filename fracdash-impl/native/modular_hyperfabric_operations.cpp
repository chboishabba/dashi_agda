// Operation-labelled extension of the existing v1 wire. Supplied arithmetic only.
#define DASHI_HYPERFABRIC_WIRE_LIBRARY
#include "modular_hyperfabric_wire.cpp"
#include <algorithm>
namespace dashi::hyperfabric::operations {
enum class Op : int { reflected=-1, plus=0, times=1 };
struct Program { Graph graph; std::vector<Op> tags; };
struct View { std::vector<std::size_t> shape, roots; };
void validate(const Program& p,const Limits& l){
 require(p.graph.cells.size()<=l.cells&&p.tags.size()==p.graph.cells.size(),"tag/cell count");
 for(std::size_t i=0;i<p.tags.size();++i){const auto& c=p.graph.cells[i];auto t=int(p.tags[i]);require(t>=-1&&t<=1,"operation");if(c.atom)require(t==0,"atom tag");else require(c.left<i&&c.right<i,"reference");}
}
void validateView(const View& v,std::size_t n,const Limits& l){
 require(v.shape.size()<=l.cells&&v.roots.size()<=l.cells,"shape limit");
 std::size_t count=1;for(auto d:v.shape){require(d>0&&d<=l.cells&&count<=l.cells/d,"shape");count*=d;}
 require(count==v.roots.size(),"root count");for(auto i:v.roots)require(i<n,"root scope");
}
void putWord(Word& out,const Word& w,const Limits& l){
 require(out.size()<=l.trits&&w.size()<= (l.trits-out.size())/2&&2*w.size()<l.trits-out.size(),"word budget");
 out.insert(out.end(),w.size(),1);out.push_back(0);out.insert(out.end(),w.begin(),w.end());
}
Word getWord(Cursor& c){std::size_t n=0;while(c.p<c.w.size()&&c.w[c.p]==1){++c.p;require(++n<=c.l.trits,"word limit");}require(c.take()==0&&n<=c.w.size()-c.p,"word frame");Word w(c.w.begin()+c.p,c.w.begin()+c.p+n);c.p+=n;return w;}
Word encodeV2(const Program& p,const Limits& l={}){
 validate(p,l);Word out{1,1},tags;
 for(std::size_t i=p.tags.size();i>0;--i)if(!p.graph.cells[i-1].atom)tags.push_back(int(p.tags[i-1]));
 putWord(out,encode(p.graph,l),l);putWord(out,tags,l);return out;
}
Program decodeV2(const Word& w,const Limits& l={}){
 require(w.size()<=l.trits,"trit limit");for(int x:w)require(x>=-1&&x<=1,"trit");Cursor c{w,l};require(c.take()==1&&c.take()==1,"operation schema");
 auto inner=getWord(c),tags=getWord(c);require(c.p==w.size(),"trailing trits");Program p{decode(inner,l),{}};
 p.tags.resize(p.graph.cells.size(),Op::plus);std::size_t k=0;for(std::size_t i=p.tags.size();i>0;--i)if(!p.graph.cells[i-1].atom){require(k<tags.size(),"missing operation");p.tags[i-1]=Op(tags[k++]);}
 require(k==tags.size(),"trailing operation");validate(p,l);return p;
}
struct Receipt { Z r,w; bool operator==(const Receipt&)const=default; };
struct Counts { std::size_t cells=0,reads=0,adds=0,muls=0,retainedBits=0,temporaryBoundBits=0,compares=0; };
struct Table { std::vector<Receipt> values; Counts counts; };
Receipt compute(Op op,const Z& a,const Z& b,const Z& q){
 Z x;switch(op){case Op::plus:x=a+b;break;case Op::times:x=a*b;break;case Op::reflected:x=-(a*b);break;default:throw std::runtime_error("operation");}
 const Z h=q/2;Z r=x%q;if(r>h)r-=q;if(r< -h)r+=q;return {r,(x-r)/q};
}
// One authoritative cell evaluator, shared by the full table and paid closure.
template<class Lookup> Receipt evaluateCell(const Program& p,std::size_t i,const Z& q,const Limits& l,Counts& counts,Lookup lookup){
 const auto& c=p.graph.cells[i];Receipt r;const Z h=q/2;
 if(c.atom){Z a=c.coefficient;require(a>=-h&&a<=h,"centered atom");r={a,0};}
 else{const auto& a=lookup(c.left).r;const auto& b=lookup(c.right).r;const auto op=p.tags[i];const auto wa=width(a),wb=width(b);
  const auto cap=l.value_bits;require(wa<=cap&&wb<=cap,"operand budget");
  std::size_t rawBound=0;if(op==Op::plus){auto m=std::max(wa,wb);require(m<cap,"raw add budget");rawBound=m+1;++counts.adds;}
  else{require(wa<=cap-wb,"raw multiply budget");rawBound=wa+wb;++counts.muls;}
  require(std::max(rawBound,width(q))<cap,"temporary quotient bound");counts.temporaryBoundBits=std::max(counts.temporaryBoundBits,std::max(rawBound,width(q))+1);
  r=compute(op,a,b,q);counts.reads+=2;}
 for(const Z* v:{&r.r,&r.w}){auto k=width(*v);require(counts.retainedBits<=l.table_bits&&k<=l.value_bits&&k<=l.table_bits-counts.retainedBits,"retained budget");counts.retainedBits+=k;}
 ++counts.cells;return r;
}
Table evaluate(const Program& p,const Z& q,const Limits& l={}){
 validate(p,l);require(q>=3&&q%2==1&&width(q)<=l.value_bits,"modulus");Table t;t.values.reserve(p.graph.cells.size());
 for(std::size_t i=0;i<p.graph.cells.size();++i)t.values.push_back(evaluateCell(p,i,q,l,t.counts,[&](std::size_t j)->const Receipt&{return t.values[j];}));
 return t;
}
struct Builder {
 Program p; Limits limits;
 explicit Builder(Context ctx,Limits l={}):p{{std::move(ctx),{}},{}},limits(l){}
 std::size_t atom(int a){auto i=p.tags.size();require(i<limits.cells,"cell budget");p.graph.cells.push_back({true,a,0,0});p.tags.push_back(Op::plus);return i;}
 std::size_t fork(Op op,std::size_t a,std::size_t b){auto i=p.tags.size();require(i<limits.cells&&a<i&&b<i,"fork budget/scope");p.graph.cells.push_back({false,0,a,b});p.tags.push_back(op);return i;}
 std::vector<std::size_t> input(const std::vector<int>& xs){std::vector<std::size_t> v;for(auto x:xs)v.push_back(atom(x));return v;}
 std::size_t sum(const std::vector<std::size_t>& terms){require(!terms.empty(),"empty sum");auto acc=terms[0];for(std::size_t i=1;i<terms.size();++i)acc=fork(Op::plus,acc,terms[i]);return acc;}
 // One shared graph, every original input root retained. Arbitrary positive degree.
 std::vector<std::size_t> polynomial(const std::vector<std::size_t>& a,const std::vector<std::size_t>& b){
  const auto d=a.size();require(d>0&&d==b.size()&&d<=limits.cells&&d<= (limits.cells-p.tags.size())/d,"polynomial budget/shape");
  std::vector<std::vector<std::size_t>> terms(d);for(std::size_t i=0;i<d;++i)for(std::size_t j=0;j<d;++j){const bool reflected=i>=d-j;const auto k=reflected?i-(d-j):i+j;terms[k].push_back(fork(reflected?Op::reflected:Op::times,a[i],b[j]));}
  std::vector<std::size_t> out;for(const auto& t:terms)out.push_back(sum(t));return out;
 }
 // Matrix action, row-major (rows x cols), each entry a polynomial of degree d.
 View moduleAction(const std::vector<std::vector<std::size_t>>& matrix,const std::vector<std::vector<std::size_t>>& vector,std::size_t rows,std::size_t cols,std::size_t d){
  require(rows>0&&cols>0&&d>0&&rows<=limits.cells/cols&&matrix.size()==rows*cols&&vector.size()==cols&&rows<=limits.cells/d,"module shape");
  View out{{rows,d},{}};for(std::size_t r=0;r<rows;++r){std::vector<std::vector<std::size_t>> terms(d);for(std::size_t c=0;c<cols;++c){require(matrix[r*cols+c].size()==d&&vector[c].size()==d,"coefficient shape");auto prod=polynomial(matrix[r*cols+c],vector[c]);for(std::size_t k=0;k<d;++k)terms[k].push_back(prod[k]);}for(auto& t:terms)out.roots.push_back(sum(t));}return out;
 }
};
struct Answer { std::vector<Receipt> values; Counts counts; bool hit; };
class AdmissionV2 {
 const Context expected; const Limits limits; const Z modulus; std::optional<std::pair<Bytes,Table>> cache;
public: explicit AdmissionV2(Context c,Limits l={}):AdmissionV2(std::move(c),Z(5),l){}
 AdmissionV2(Context c,Z q,Limits l={}):expected(std::move(c)),limits(l),modulus(std::move(q)){require(modulus>=3&&modulus%2==1&&width(modulus)<=limits.value_bits,"modulus");}
 const Z& admittedModulus() const {return modulus;}
 Answer read(const Bytes& bytes,const View& v){auto p=decodeV2(unpack(bytes,limits),limits);require(p.graph.context==expected,"context");validateView(v,p.tags.size(),limits);Counts cost;bool hit=cache&&cache->first.size()==bytes.size();if(hit)for(std::size_t i=0;i<bytes.size();++i){++cost.compares;if(cache->first[i]!=bytes[i]){hit=false;break;}}
  if(!hit){auto t=evaluate(p,modulus,limits);auto compare=cost.compares;cost=t.counts;cost.compares=compare;cache=std::make_pair(bytes,std::move(t));}else cost.retainedBits=cache->second.counts.retainedBits;
  std::vector<Receipt> values;for(auto i:v.roots)values.push_back(cache->second.values[i]);return {std::move(values),cost,hit};}
};
} // namespace
#ifndef DASHI_HYPERFABRIC_OPERATIONS_LIBRARY
int main(){using namespace dashi::hyperfabric;using namespace dashi::hyperfabric::operations;std::size_t checks=0;auto ck=[&](bool b){require(b,"test failure");++checks;};auto reject=[&](auto f){bool refused=false;try{f();}catch(const std::runtime_error&){refused=true;}ck(refused);};
 Context ctx{1,2,3};std::uint32_t seed=12597;auto rnd=[&](int n){seed=1664525u*seed+1013904223u;return int(seed%unsigned(n));};
 auto reference=[](const std::vector<int>& a,const std::vector<int>& b,int q){std::vector<Z> conv(2*a.size()-1);for(std::size_t i=0;i<a.size();++i)for(std::size_t j=0;j<b.size();++j)conv[i+j]+=Z(a[i])*b[j];std::vector<Z> out;for(std::size_t k=0;k<a.size();++k){Z z=conv[k];if(k+a.size()<conv.size())z-=conv[k+a.size()];z%=q;if(z>q/2)z-=q;if(z< -q/2)z+=q;out.push_back(z);}return out;};
 for(int q:{5,7,11,17,257})for(int d:{1,2,3,4,8,16})for(int t=0;t<24;++t){std::vector<int>a(d),b(d);for(auto& x:a)x=rnd(q)-q/2;for(auto& x:b)x=rnd(q)-q/2;Builder build(ctx);auto ar=build.input(a),br=build.input(b);auto roots=build.polynomial(ar,br);auto tab=evaluate(build.p,q);auto ref=reference(a,b,q);for(int k=0;k<d;++k)ck(tab.values[roots[k]].r==ref[k]);for(std::size_t i=0;i<build.p.tags.size();++i){auto c=build.p.graph.cells[i];if(!c.atom){Z x;const auto& l=tab.values[c.left].r;const auto& r=tab.values[c.right].r;switch(build.p.tags[i]){case Op::plus:x=l+r;break;case Op::times:x=l*r;break;case Op::reflected:x=-l*r;break;}ck(x==tab.values[i].r+q*tab.values[i].w);}}
  if(q==5){auto w=encodeV2(build.p);auto bts=pack(w);auto p=decodeV2(unpack(bts));ck(p.graph==build.p.graph&&p.tags==build.p.tags);ck(encodeV2(p)==w);AdmissionV2 cache(ctx);View view{{std::size_t(d)},roots};auto first=cache.read(bts,view),second=cache.read(bts,view);ck(!first.hit&&second.hit&&first.values==second.values&&second.counts.cells==0);}}
 // Rectangular module action, compare each output with independent convolution.
 for(int q:{5,11,17})for(int d:{1,3,8})for(int t=0;t<20;++t){Builder build(ctx);std::vector<std::vector<int>> a(6,std::vector<int>(d)),b(3,std::vector<int>(d));std::vector<std::vector<std::size_t>> ar,br;for(auto& v:a){for(auto& x:v)x=rnd(q)-q/2;ar.push_back(build.input(v));}for(auto& v:b){for(auto& x:v)x=rnd(q)-q/2;br.push_back(build.input(v));}auto view=build.moduleAction(ar,br,2,3,d);auto tab=evaluate(build.p,q);validateView(view,tab.values.size(),build.limits);for(int r=0;r<2;++r){std::vector<Z> sum(d);for(int c=0;c<3;++c){auto x=reference(a[r*3+c],b[c],q);for(int k=0;k<d;++k)sum[k]+=x[k];}for(int k=0;k<d;++k){Z z=sum[k]%q;if(z>q/2)z-=q;if(z< -q/2)z+=q;ck(z==tab.values[view.roots[r*d+k]].r);}}}
 Builder build(ctx);auto a=build.atom(2),root=build.fork(Op::plus,a,a);View view{{1},{root}};auto bytes=pack(encodeV2(build.p));AdmissionV2 cache(ctx);ck(cache.read(bytes,view).values[0].r==-1);build.p.tags[root]=Op::reflected;auto changed=pack(encodeV2(build.p));auto ans=cache.read(changed,view);ck(!ans.hit&&ans.values[0].r==1);reject([&]{cache.read(pack(encode(build.p.graph)),view);});reject([&]{cache.read(changed,View{{2},{root}});});reject([&]{cache.read(changed,View{{1},{999}});});auto truncated=changed;truncated.pop_back();reject([&]{cache.read(truncated,view);});auto stale=build.p;stale.graph.context.consumer=4;reject([&]{cache.read(pack(encodeV2(stale)),view);});Word bad{1,1};putWord(bad,encode(build.p.graph),{});putWord(bad,{},{});reject([&]{decodeV2(bad);});bad={1,1};putWord(bad,encode(build.p.graph),{});putWord(bad,{0,1},{});reject([&]{decodeV2(bad);});Limits tiny;tiny.value_bits=3;reject([&]{evaluate(build.p,5,tiny);});
 std::cout<<"PASS "<<checks<<" checks; 720 polynomial fixtures, 180 rectangular module fixtures; v2 cache and refusal controls\n";return 0;
}

#endif
