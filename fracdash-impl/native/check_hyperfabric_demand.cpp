// Johl Brown / DASHI. Native demand-first CT and paid closure controls.
#include "modular_hyperfabric_demand.hpp"
#include <cassert>
#include <iostream>
using namespace dashi::hyperfabric::demand;
constexpr uint64_t P=77761,G=11;
uint64_t power(uint64_t a,uint64_t e){uint64_t r=1;for(;e;e>>=1,a=a*a%P)if(e&1)r=r*a%P;return r;}
struct Cell {unsigned kind;Id a,b;uint64_t val;};
struct Graph {
 std::vector<Cell> cells;std::map<uint64_t,Id> constants;std::map<std::tuple<unsigned,Id,Id>,Id> ops;
 Id constant(uint64_t v){auto i=constants.find(v);if(i!=constants.end())return i->second;Id r=cells.size();cells.push_back({0,0,0,v});constants.emplace(v,r);return r;}
 Id op(unsigned k,Id a,Id b){auto key=std::make_tuple(k,a,b);auto i=ops.find(key);if(i!=ops.end())return i->second;Id r=cells.size();cells.push_back({k,a,b,0});ops.emplace(key,r);return r;}
 Roots children(Id i)const {auto c=cells[i];return c.kind?Roots{c.a,c.b}:Roots{};}
 template<class Lookup> uint64_t eval(Id i,Lookup get)const{auto c=cells[i];if(!c.kind)return c.val;return c.kind==1?(get(c.a)+get(c.b))%P:get(c.a)*get(c.b)%P;}
};
unsigned split(unsigned n){for(unsigned a=2;a<=n/a;++a)if(n%a==0)return a;return 0;}
uint64_t direct(const std::vector<uint64_t>& x,const std::vector<unsigned>& shape,unsigned k,bool inv){uint64_t sum=0;for(unsigned j=0;j<x.size();++j){unsigned a=j,b=k;uint64_t e=0;for(unsigned m:shape){e+=(P-1)/m*(a%m)*(b%m);a/=m;b/=m;}e%=P-1;if(inv)e=(P-1-e)%(P-1);sum=(sum+x[j]*power(G,e))%P;}return sum;}
int main(){for(uint64_t d=2;d<=P/d;++d)assert(P%d);assert(power(G,P-1)==1);for(unsigned r:{2,3,5})assert(power(G,(P-1)/r)!=1);size_t checks=0,paid=0,separate=0,sparse=0,full=0,refused=0;
 for(const std::vector<unsigned>& shape:std::vector<std::vector<unsigned>>{{},{2,3},{9},{2,16},{3,9},{5,9},{2,64},{2,243},{6},{10},{18},{45},{90}}){unsigned n=1,L=1;for(unsigned m:shape)n*=m;for(unsigned m:shape){unsigned a=L,b=m;while(b){unsigned r=a%b;a=b;b=r;}L=L/a*m;}
  assert((P-1)%L==0);for(bool inv:{false,true}){Graph g;CT plan(L,shape,inv);Paid<uint64_t> cache;std::vector<uint64_t> input(n);for(unsigned i=0;i<n;++i)input[i]=(17ull*i*i+3*i+11)%P;
   auto in=[&](unsigned i){return g.constant(input[i]);};auto mul=[&](Id x,uint64_t e){return e?g.op(2,x,g.constant(power(G,(P-1)/L*e))):x;};auto sum=[&](const Roots& x){Id r=x[0];for(size_t i=1;i<x.size();++i)r=g.op(1,r,x[i]);return r;};
   auto get=[&](unsigned k){return plan.get(k,in,split,mul,sum);};auto ch=[&](Id i){return g.children(i);};auto ev=[&](Id i,auto lookup){return g.eval(i,lookup);};
   auto read=[&](const Roots& r){return cache.read(g.cells.size(),r,ch,ev);};
   Roots first{get(0),get(n/2)};sparse+=g.cells.size();auto a=read(first);assert(a.first[0]==direct(input,shape,0,inv)&&a.first[1]==direct(input,shape,n/2,inv));checks+=2;paid+=a.second;assert(read(first).second==0);
   Roots later;for(unsigned k=0;k<n;++k)later.push_back(get(k));full+=g.cells.size();auto b=read(later);paid+=b.second;assert(cache.size()==g.cells.size());for(unsigned k=0;k<n;++k){assert(b.first[k]==direct(input,shape,k,inv));++checks;}
   Paid<uint64_t> fresh;separate+=a.second+fresh.read(g.cells.size(),later,ch,ev).second;assert(read(later).second==0);
   size_t before=cache.size();try{read({g.cells.size()});assert(false);}catch(const std::runtime_error&){++refused;}assert(cache.size()==before);
   Id freshAtom=g.cells.size();g.cells.push_back({0,0,0,P-1});Id invalid=g.op(1,freshAtom,later[0]);try{cache.read(g.cells.size(),{invalid},ch,[&](Id i,auto lookup){if(i==invalid)throw std::runtime_error("budget");return ev(i,lookup);});assert(false);}catch(const std::runtime_error&){++refused;}assert(cache.size()==before);assert(read({invalid}).second==2);
  }
 }assert(sparse<full&&paid<separate);std::cout<<"PASS coefficients="<<checks<<" sparse_compiled="<<sparse<<" full_compiled="<<full<<" incremental_paid="<<paid<<" separate_paid="<<separate<<" refusals="<<refused<<"\n";
}
