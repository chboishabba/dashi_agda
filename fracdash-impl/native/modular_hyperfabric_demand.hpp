// Johl Brown / DASHI. Demand-first lowering of the original CT recurrence.
// Classical Cooley-Tukey and DAG memoization. No field or root authority here.
#pragma once
#include <cstdint>
#include <cstddef>
#include <map>
#include <tuple>
#include <vector>
#include <stdexcept>
#include <utility>
#include <algorithm>
#include <limits>
#include <numeric>
#include <set>
#include <functional>
#include <optional>
namespace dashi::hyperfabric::demand {
using Id=std::size_t;
using Roots=std::vector<Id>;
inline void need(bool x,const char* why){if(!x)throw std::runtime_error(why);}
// One instance per immutable input chart, direction, field and builder.
// All root IDs belong to the same append-only operation graph.
class CT {
 const unsigned order;const bool inverse;const std::vector<unsigned> shape;
 using Special=std::function<std::optional<Id>(const Roots&,unsigned,unsigned)>;
 const Special special;
 unsigned size_=1;
 std::map<std::pair<unsigned,unsigned>,Id> points;
 std::map<std::tuple<unsigned,unsigned,Roots>,Id> rows;
 template<class Split,class Mul,class Sum>
 Id row(const Roots& x,unsigned step,unsigned k,Split& split,Mul& mul,Sum& sum){
  unsigned n=unsigned(x.size());need(n&&n<=order&&order%n==0&&k<n,"row scope");
  if(n==1)return x[0];
  auto key=std::make_tuple(step,k,x);auto found=rows.find(key);if(found!=rows.end())return found->second;
  if(special){auto v=special(x,step,k);if(v){rows.emplace(std::move(key),*v);return *v;}}
  unsigned a=split(n);Id out;
  if(!a){Roots terms;for(unsigned j=0;j<n;++j)terms.push_back(mul(x[j],uint64_t(step)*j*k%order));out=sum(terms);}
  else{need(a>1&&a<n&&n%a==0,"CT split");unsigned b=n/a;
   if(std::gcd(a,b)==1){
    // Coprime CRT idempotents e_a,e_b; both input and output use the
    // original cyclic index, not an independently relabelled character.
    unsigned ea=b,eb=a;while(ea%a!=1)ea+=b;while(eb%b!=1)eb+=a;
    Roots column;for(unsigned i=0;i<a;++i){Roots in;for(unsigned j=0;j<b;++j)in.push_back(x[(uint64_t(i)*ea+uint64_t(j)*eb)%n]);
     column.push_back(row(in,unsigned(uint64_t(step)*eb%order),k%b,split,mul,sum));}
    out=row(column,unsigned(uint64_t(step)*ea%order),k%a,split,mul,sum);
   }else{unsigned r=k%a,t=k/a;Roots column;
   for(unsigned j=0;j<b;++j){Roots in;for(unsigned i=0;i<a;++i)in.push_back(x[j+b*i]);
    column.push_back(mul(row(in,step*b%order,r,split,mul,sum),uint64_t(step)*r*j%order));}
   out=row(column,step*a%order,t,split,mul,sum);}}
  rows.emplace(std::move(key),out);return out;
 }
 template<class Input,class Split,class Mul,class Sum>
 Id point(unsigned stage,unsigned index,Input& input,Split& split,Mul& mul,Sum& sum){
  auto key=std::make_pair(stage,index);auto it=points.find(key);if(it!=points.end())return it->second;Id out;
  if(!stage)out=input(index);
  else{unsigned stride=1;for(unsigned i=0;i+1<stage;++i)stride*=shape[i];
   unsigned m=shape[stage-1],block=m*stride,base=index/block*block,s=index%stride,k=index/stride%m;
   Roots x;for(unsigned j=0;j<m;++j)x.push_back(point(stage-1,base+s+j*stride,input,split,mul,sum));
   unsigned step=order/m;if(inverse)step=(order-step)%order;out=row(x,step,k,split,mul,sum);}
  points.emplace(key,out);return out;
 }
public:
 CT(unsigned L,std::vector<unsigned> axes,bool inv,Special hook={}):order(L),inverse(inv),shape(std::move(axes)),special(std::move(hook)){
  need(L&&L<=8192,"phase order");for(unsigned m:shape){need(m&&L%m==0&&size_<=8192/m,"axis shape");size_*=m;}}
 unsigned size()const{return size_;}
 std::size_t rowEntries()const{return rows.size();}
 template<class Input,class Split,class Mul,class Sum>
 Id get(unsigned k,Input input,Split split,Mul mul,Sum sum){need(k<size_,"mode scope");return point(unsigned(shape.size()),k,input,split,mul,sum);}
};
// Resident coordinate fold over immutable input sections in one builder.
// Each epoch denotes a prefix of the SAME append-only source sequence.
// No root may be reused in a different builder/field or for another source.
// Only the missing suffix is requested; a failed callback does not
// advance that coordinate's epoch. Previously returned roots stay valid.
class ResidentModes {
 struct State {std::size_t generation;Id root;};
 std::map<unsigned,State> modes;
public:
 template<class First,class Delta,class Merge>
 Id get(unsigned k,std::size_t generation,First first,Delta delta,Merge merge){
  auto it=modes.find(k);
  if(it==modes.end()){
   Id root=first(k);
   it=modes.emplace(k,State{0,root}).first;
  }
  auto& s=it->second;
  need(s.generation<=generation,"resident epoch regression");
  while(s.generation<generation){
   Id r=delta(s.generation,k);
   Id joined=merge(s.root,r);
   s.root=joined;++s.generation;
  }
  return s.root;
 }
};
// An append-only paid table. Caller supplies the immutable graph's topology
// and authoritative cell evaluator; only actual previously unpaid ancestors
// are evaluated. Values are published only after all requested cells pass.
// This is an in-process cache, not a serialized certificate or foreign graph API.
template<class Value> class Paid {
 std::map<Id,Value> values;
 template<class Children> std::set<Id> unpaid(Id graphSize,const Roots& roots,Children children)const{
  need(!roots.empty(),"empty demand");std::set<Id> live;Roots pending;
  for(Id r:roots){need(r<graphSize,"root scope");if(!values.count(r)&&live.insert(r).second)pending.push_back(r);}
  while(!pending.empty()){Id i=pending.back();pending.pop_back();for(Id c:children(i)){need(c<i,"topological scope");if(!values.count(c)&&live.insert(c).second)pending.push_back(c);}}
  return live;
 }
public:
 struct Choice {Roots roots;std::size_t missing;};
 std::size_t size()const{return values.size();}
 template<class Children> std::size_t quote(Id graphSize,const Roots& roots,Children children)const{return unpaid(graphSize,roots,children).size();}
 // Up to eight ordered consumer coordinates, two equivalent compiled
 // alternatives per coordinate. Only the trusted compiler establishes
 // their semantic equivalence. Minimize the UNION of unpaid ancestors,
 // not the sum of independently quoted roots. No evaluation or mutation.
 template<class Children> Choice choose(Id graphSize,const std::vector<Roots>& alternatives,Children children)const{
  need(!alternatives.empty()&&alternatives.size()<=8,"portfolio size");
  std::vector<std::vector<std::set<Id>>> closures;for(const auto& options:alternatives){need(!options.empty()&&options.size()<=2,"alternative count");closures.emplace_back();for(Id r:options)closures.back().push_back(unpaid(graphSize,Roots{r},children));}
  std::map<Id,unsigned> unionRefs;Roots current;Choice best{{},std::numeric_limits<std::size_t>::max()};
  auto visit=[&](auto&& self,std::size_t i)->void{
   if(unionRefs.size()>=best.missing)return;
   if(i==alternatives.size()){best={current,unionRefs.size()};return;}
   for(std::size_t j=0;j<alternatives[i].size();++j){const auto& set=closures[i][j];for(Id r:set)++unionRefs[r];current.push_back(alternatives[i][j]);self(self,i+1);current.pop_back();for(Id r:set){auto it=unionRefs.find(r);if(!--it->second)unionRefs.erase(it);}}
  };visit(visit,0);return best;
 }
 template<class Children,class Eval>
 std::pair<std::vector<Value>,std::size_t> read(Id graphSize,const Roots& roots,Children children,Eval eval){
  auto live=unpaid(graphSize,roots,children);
  std::map<Id,Value> staged;auto lookup=[&](Id i)->const Value&{auto s=staged.find(i);if(s!=staged.end())return s->second;auto p=values.find(i);need(p!=values.end(),"unpaid dependency");return p->second;};
  for(Id i:live)staged.emplace(i,eval(i,lookup));
  std::vector<Value> out;for(Id r:roots)out.push_back(lookup(r));auto n=staged.size();values.merge(staged);return {std::move(out),n};
 }
};
} // namespace dashi::hyperfabric::demand
