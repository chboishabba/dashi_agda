// DASHI synthetic graph wire runtime. C++20 / Boost.Multiprecision.
// Reuses the schema and support/sign chart of scripts/modular_hyperfabric_wire.js.
// Not a search, recovery solver, or extracted Agda implementation.
#include <boost/multiprecision/cpp_int.hpp>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <optional>
#include <limits>
using boost::multiprecision::cpp_int;
namespace dashi::hyperfabric {
using Z=cpp_int; using Word=std::vector<int>; using Bytes=std::vector<std::uint8_t>;
void require(bool ok,const char* why){if(!ok)throw std::runtime_error(why);}
struct Limits {std::size_t trits=1000000,cells=100000,digits=32,value_bits=4096,table_bits=16000000;};
struct Context {Z source,law,consumer; bool operator==(const Context&)const=default;};
struct Cell {bool atom; int coefficient; std::size_t left,right; bool operator==(const Cell&)const=default;};
struct Graph {Context context; std::vector<Cell> cells; bool operator==(const Graph&)const=default;};
std::size_t width(const Z& x){Z a=x<0?-x:x;return a==0?1:boost::multiprecision::msb(a)+1;}
Word digits(Z n){require(n>=0,"negative counter");Word d;while(n!=0){int r=(n%3).convert_to<int>();if(r==2)r=-1;d.push_back(r);n=(n-r)/3;}return d;}
void putNat(Word& out,const Z& n,const Limits& l){auto d=digits(n);require(d.size()<=l.digits,"digits");out.insert(out.end(),d.size(),1);out.push_back(0);out.insert(out.end(),d.begin(),d.end());}
struct Cursor {const Word& w;const Limits& l;std::size_t p=0;
 int take(){require(p<w.size(),"truncated");return w[p++];}
 Z nat(){std::size_t k=0;while(p<w.size()&&w[p]==1){++p;require(++k<=l.digits,"digits");}require(take()==0,"delimiter");require(k<=w.size()-p,"truncated word");require(k==0||w[p+k-1]==1,"noncanonical");Z n=0;for(std::size_t i=k;i>0;--i)n=3*n+w[p+i-1];p+=k;require(n>=0,"negative");return n;}
};
Word encode(const Graph& g,const Limits& l={}){
 require(g.cells.size()<=l.cells,"cells");Word w{1,0};putNat(w,g.context.source,l);putNat(w,g.context.law,l);putNat(w,g.context.consumer,l);putNat(w,g.cells.size(),l);
 for(std::size_t i=0;i<g.cells.size();++i){auto c=g.cells[i];if(c.atom){require(c.coefficient>=-2&&c.coefficient<=2,"coefficient");int lo=c.coefficient;int hi=0;if(lo==2){lo=-1;hi=1;}if(lo==-2){lo=1;hi=-1;}w.insert(w.end(),{-1,lo,hi});}else{require(c.left<i&&c.right<i,"reference");w.push_back(1);putNat(w,i-1-c.left,l);putNat(w,i-1-c.right,l);}require(w.size()<=l.trits,"trits");}require(w.size()<=l.trits,"trits");return w;
}
Graph decode(const Word& w,const Limits& l={}){
 require(w.size()<=l.trits,"trits");for(auto t:w)require(t>=-1&&t<=1,"trit");Cursor s{w,l};require(s.take()==1&&s.take()==0,"schema");Graph g{{s.nat(),s.nat(),s.nat()},{}};Z n=s.nat();require(n<=l.cells&&n<=w.size(),"cells");auto count=n.convert_to<std::size_t>();g.cells.reserve(count);
 for(std::size_t i=0;i<count;++i){int tag=s.take();if(tag==-1){int a=s.take(),b=s.take(),x=a+3*b;require(x>=-2&&x<=2,"coefficient");g.cells.push_back({true,x,0,0});}else{require(tag==1,"tag");Z a=s.nat(),b=s.nat();require(a<i&&b<i,"reference");g.cells.push_back({false,0,i-1-a.convert_to<std::size_t>(),i-1-b.convert_to<std::size_t>()});}}require(s.p==w.size(),"trailing");return g;
}
Bytes pack(const Word& w,const Limits& l={}){require(w.size()<=l.trits,"trits");std::uint64_t n=0;for(auto t:w){require(t>=-1&&t<=1,"trit");n+=t==0?1:2;}require(n<=UINT32_MAX,"bit count");Bytes b(4+(n+7)/8);for(unsigned j=0;j<4;++j)b[j]=std::uint8_t(n>>(24-8*j));std::size_t p=0;auto put=[&](bool bit){if(bit)b[4+p/8]|=std::uint8_t(1u<<(7-p%8));++p;};for(auto t:w){put(t!=0);if(t)put(t<0);}return b;}
Word unpack(const Bytes& b,const Limits& l={}){require(b.size()>=4,"frame");std::uint64_t n=0;for(unsigned j=0;j<4;++j)n=(n<<8)|b[j];require(n<=2*std::uint64_t(l.trits)&&b.size()==4+(n+7)/8,"frame length");auto at=[&](std::size_t p){return (b[4+p/8]>>(7-p%8))&1;};for(auto p=n;p<8*((n+7)/8);++p)require(at(p)==0,"padding");Word w;for(std::size_t p=0;p<n;){int t=at(p++);if(t){require(p<n,"sign");t=at(p++)?-1:1;}w.push_back(t);require(w.size()<=l.trits,"trits");}return w;}
struct Wrap {Z residue; int carry;};
Wrap join(const Z& a,const Z& b,const Z& q){require(q>=3&&q%2==1,"odd modulus");Z h=q/2;require(a>=-h&&a<=h&&b>=-h&&b<=h,"centered operands");Z s=a+b;if(s>h)return {s-q,1};if(s< -h)return {s+q,-1};return {s,0};}
struct Summary {Z r,m,w,l,n,e;bool operator==(const Summary&)const=default;};
struct Cost {std::size_t updates=0,reads=0,table_bits=0,comparisons=0;};
struct Evaluation {std::vector<Summary> table;Cost cost;};
Evaluation evaluate(const Graph& g,const Z& q,const Limits& lim={}){require(q>=3&&q%2==1,"odd modulus");require(g.cells.size()<=lim.cells,"cells");Evaluation out;out.table.reserve(g.cells.size());for(std::size_t i=0;i<g.cells.size();++i){auto c=g.cells[i];Summary s;if(c.atom){Z a=c.coefficient;require(a>=-(q/2)&&a<=q/2,"centered atom");s={a,a,0,1,1,a*a};}else{require(c.left<i&&c.right<i,"reference");const auto& a=out.table[c.left];const auto& b=out.table[c.right];auto w=join(a.r,b.r,q);s={w.residue,a.m+b.m,a.w+b.w+w.carry,a.l+b.l,a.n+b.n+1,a.e+b.e};out.cost.reads+=2;}for(const Z* v:{&s.r,&s.m,&s.w,&s.l,&s.n,&s.e}){auto k=width(*v);require(k<=lim.value_bits&&k<=lim.table_bits-out.cost.table_bits,"arithmetic budget");out.cost.table_bits+=k;}out.table.push_back(std::move(s));++out.cost.updates;}return out;}
struct Answer {Summary value;Cost cost;bool hit;};
class Admission {const Context expected;const Limits limits;std::optional<std::pair<Bytes,Evaluation>> cache;
public: Admission(Context c,Limits l={}):expected(std::move(c)),limits(l){}
 Answer read(const Bytes& bytes,std::size_t root){auto g=decode(unpack(bytes,limits),limits);require(g.context==expected,"context");require(root<g.cells.size(),"root");Cost cost;bool hit=cache&&cache->first.size()==bytes.size();if(hit)for(std::size_t i=0;i<bytes.size();++i){++cost.comparisons;if(cache->first[i]!=bytes[i]){hit=false;break;}}if(!hit){auto e=evaluate(g,5,limits);cost.updates=e.cost.updates;cost.reads=e.cost.reads;cost.table_bits=e.cost.table_bits;cache=std::make_pair(bytes,std::move(e));}else cost.table_bits=cache->second.cost.table_bits;return {cache->second.table[root],cost,hit};}
};
} // namespace
#ifndef DASHI_HYPERFABRIC_WIRE_LIBRARY
int main(){using namespace dashi::hyperfabric;std::size_t checks=0;auto ck=[&](bool ok){require(ok,"self-test");++checks;};auto reject=[&](auto f){bool refused=false;try{f();}catch(const std::runtime_error&){refused=true;}ck(refused);};
 for(int q:{5,7,11,17,257})for(int a=-q/2;a<=q/2;++a)for(int b=-q/2;b<=q/2;++b){auto w=join(a,b,q);ck(Z(a+b)==w.residue+q*w.carry);ck(w.residue>=-q/2&&w.residue<=q/2);}
 Context ctx{1,2,3};Graph g{ctx,{{true,2,0,0}}};for(std::size_t i=1;i<=256;++i)g.cells.push_back({false,0,i-1,i-1});auto w=encode(g);auto b=pack(w);ck(decode(unpack(b))==g);ck(w.size()==799&&b.size()==139);Admission cache(ctx);auto a=cache.read(b,256),h=cache.read(b,256);Z m=Z(1)<<256;ck(a.value.l==m&&a.value.e==4*m);ck(a.value.m==a.value.r+5*a.value.w);ck(a.cost.updates==257&&a.cost.reads==512);ck(h.hit&&h.cost.updates==0&&h.cost.comparisons==139);auto bad=b;bad.pop_back();reject([&]{cache.read(bad,0);});reject([&]{cache.read(b,257);});auto stale=g;stale.context.consumer=4;reject([&]{cache.read(pack(encode(stale)),0);});Limits lim;lim.value_bits=32;reject([&]{Admission restricted(ctx,lim);restricted.read(b,256);});
 std::uint32_t seed=91231;auto rand=[&](std::uint32_t n){seed=seed*1664525u+1013904223u;return seed%n;};for(int k=0;k<400;++k){Graph x{ctx,{{true,int(rand(5))-2,0,0}}};for(std::size_t i=1;i<32;++i){if(rand(3)==0)x.cells.push_back({true,int(rand(5))-2,0,0});else x.cells.push_back({false,0,rand(i),rand(i)});}auto t=pack(encode(x));ck(decode(unpack(t))==x);ck(pack(encode(decode(unpack(t))))==t);auto e=evaluate(x,5);for(auto& s:e.table){ck(s.m==s.r+5*s.w);ck(s.n==2*s.l-1);}}
 std::cout<<"PASS "<<checks<<" checks; wire="<<b.size()<<" bytes; updates="<<a.cost.updates<<"; child_reads="<<a.cost.reads<<"; retained_value_bits="<<a.cost.table_bits<<"\n";
}
#endif
