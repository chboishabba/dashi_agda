#include "wide_affine_transfer.hpp"
#include <cassert>
#include <iostream>
namespace W=dashi::fractran::wide;
namespace P=W::periodic;
struct Counter {std::vector<std::int8_t> d; explicit Counter(std::vector<std::int8_t> x={}):d(std::move(x)){} const auto& digits() const {return d;} bool operator==(const Counter&)const=default;};
struct Delta{std::size_t lane;unsigned count;bool consume;};
struct Rule{std::size_t source,target;std::vector<Delta> delta;};
struct Table{std::size_t controls,scratch;std::vector<Rule> rules;};
struct State{std::size_t pc;std::vector<Counter> lanes;bool operator==(const State&)const=default;};
State seed(std::size_t pc,const std::vector<W::Nat>& e){State s{pc,{}};for(const auto& x:e)s.lanes.push_back(W::counter<Counter>(x));return s;}
std::pair<std::size_t,std::optional<State>> scan(const Table& p,const State& s){for(std::size_t i=0;i<p.rules.size();++i){const auto& r=p.rules[i];if(r.source!=s.pc)continue;auto a=s;bool ok=true;for(auto d:r.delta){W::Nat v=W::value(a.lanes[d.lane]);if(d.consume)v-=d.count;else v+=d.count;if(v<0){ok=false;break;}a.lanes[d.lane]=W::counter<Counter>(v);}if(ok){a.pc=r.target;return {i,a};}}return {p.rules.size(),std::nullopt};}
int main(){
 Table p{4,3,{{0,3,{{3,1,true}}},{0,1,{{0,1,true},{0,1,true},{1,3,true},{2,1,true}}},{0,2,{{0,2,true},{1,3,true}}},{1,0,{{2,1,false}}},{2,0,{}},{3,0,{{3,1,false}}}}};
 std::size_t cases=0,points=0;
 for(int axis:{-1,2,3,0}){auto t=p;if(axis>=0)t.rules[4].delta.push_back({static_cast<std::size_t>(axis),1,false});auto a=P::compile(t,0,4,{1,3}),b=P::compile(t,0,4,{2,4});for(unsigned x=0;x<=16;++x)for(unsigned y=0;y<=16;++y)for(unsigned z=0;z<3;++z)for(unsigned w=0;w<2;++w){std::vector<W::Nat> e{x,y,z,w};auto both=P::sharedLimits(a,b,e);assert(both.first==P::limit(a.guard,e,a.delta)&&both.second==P::limit(b.guard,e,b.delta));++cases;for(const auto* plan:{&a,&b}){auto initial=seed(0,e),cur=initial;std::size_t k=0;for(;k<80;){auto v=scan(t,cur);if(!v.second||v.first!=plan->word[k%plan->word.size()])break;cur=*v.second;++k;const auto n=P::limit(plan->guard,e,plan->delta);if(!n||k<=*n*plan->word.size()){assert(P::reopen(t,initial,*plan,W::Nat(k))==cur);++points;}}}}}
 Table pair{3,1,{{0,1,{{0,1,true},{1,1,true}}},{1,0,{}},{0,2,{}}}};W::Nat n=W::Nat(1)<<4096;auto s=seed(0,{n,n+1});W::Segment w{{0,1},n};assert(!W::count(pair,s,w));assert(W::count(pair,s,w,true)==n);auto end=W::certify(pair,s,w,scan,true);assert(end==seed(0,{0,1}));auto previous=W::reopen(pair,s,w,2*n-1,scan,true);assert(previous&&scan(pair,*previous).second==end);++w.repeats;assert(!W::certify(pair,s,w,scan,true));
 std::cout<<"projected_cases="<<cases<<" original_clock_points="<<points<<" huge_repeat_bits=4097 PASS\n";
}
