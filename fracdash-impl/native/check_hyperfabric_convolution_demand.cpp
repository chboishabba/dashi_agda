// Johl Brown / DASHI. Independent finite-field graph and convolution oracle.
#include "modular_hyperfabric_convolution_demand.hpp"
#include <cassert>
#include <iostream>
using namespace dashi::hyperfabric::demand;
static uint64_t mulmod(uint64_t a,uint64_t b,uint64_t p){return uint64_t((__uint128_t)a*b%p);}
static uint64_t powmod(uint64_t a,uint64_t k,uint64_t p){uint64_t r=1;for(;k;k>>=1,a=mulmod(a,a,p))if(k&1)r=mulmod(r,a,p);return r;}
static bool prime(uint64_t n){if(n<2)return false;for(uint64_t d=2;d<=n/d;++d)if(n%d==0)return false;return true;}
static uint64_t root(uint64_t p,unsigned n){for(uint64_t a=2;a<p;++a){auto z=powmod(a,(p-1)/n,p);bool ok=true;for(unsigned d=2;d<=n;++d)if(n%d==0&&prime(d)&&powmod(z,n/d,p)==1)ok=false;if(ok&&powmod(z,n,p)==1)return z;}throw std::runtime_error("root");}
static unsigned split(unsigned n){for(unsigned a=2;a<=n/a;++a)if(n%a==0)return a;return 0;}
struct Cell {unsigned kind;Id a,b;uint64_t v;};
struct Graph {uint64_t p;std::vector<Cell> cells;std::map<uint64_t,Id> constants;std::map<std::tuple<unsigned,Id,Id>,Id> ops;
 Id constant(uint64_t v){auto i=constants.find(v);if(i!=constants.end())return i->second;Id r=cells.size();cells.push_back({0,0,0,v});constants.emplace(v,r);return r;}
 Id op(unsigned k,Id a,Id b){auto key=std::make_tuple(k,a,b);auto i=ops.find(key);if(i!=ops.end())return i->second;Id r=cells.size();cells.push_back({k,a,b,0});ops.emplace(key,r);return r;}
 Roots children(Id i)const{auto c=cells[i];return c.kind?Roots{c.a,c.b}:Roots{};}
 template<class Lookup> uint64_t eval(Id i,Lookup get)const{auto c=cells[i];return !c.kind?c.v:c.kind==1?(get(c.a)+get(c.b))%p:mulmod(get(c.a),get(c.b),p);}
};
int main(){size_t comparisons=0,first=0,full=0,repeats=0,loads=0,resident_modes=0,resident_repeats=0;
 for(auto [N,n,kind]:std::vector<std::tuple<unsigned,unsigned,unsigned>>{{2,2,1},{17,17,1},{13,13,2},{51,17,1},{65,13,2},{25,25,2},{257,257,1},{97,97,2}}){
  unsigned m=n-1;if(kind==2){m=1;while(m<2*n-1)m*=2;}
  unsigned J=std::lcm(N,std::lcm(kind==1?n:2*n,m));uint64_t p=J+1;while(!prime(p))p+=J;
  uint64_t z=root(p,J),w=powmod(z,J/N,p),v=powmod(z,J/m,p),wn=powmod(z,J/n,p);Kernel h;h.kind=kind;h.n=n;h.m=m;h.scale=powmod(m,p-2,p);h.phase.resize(m);h.spectrum.resize(m);h.split.resize(m+1);std::vector<uint64_t> b(m);
  if(kind==1){unsigned g=1;for(;g<n;++g){unsigned r=1,t=0;do{r=r*g%n;++t;}while(r!=1);if(t==m)break;}assert(g<n);unsigned r=1;for(unsigned j=0;j<m;++j){h.perm.push_back(r);b[j]=powmod(wn,r,p);r=r*g%n;}}
  else{auto c=powmod(z,J/(2*n),p);assert(mulmod(c,c,p)==wn);h.chirp.resize(n);for(unsigned j=0;j<n;++j){h.chirp[j]=powmod(c,uint64_t(j)*j,p);b[j]=powmod(h.chirp[j],p-2,p);if(j)b[m-j]=b[j];}}
  for(unsigned k=0;k<m;++k){h.phase[k]=powmod(v,k,p);h.split[k]=split(k);for(unsigned j=0;j<m;++j)h.spectrum[k]=(h.spectrum[k]+mulmod(b[j],powmod(v,uint64_t(j)*k,p),p))%p;}h.split[m]=split(m);
  for(bool inv:{false,true}){Graph g{p,{},{},{}};Paid<uint64_t> paid;ConvolutionRows conv(N);std::vector<uint64_t> x(N);for(unsigned j=0;j<N;++j)x[j]=(17ull*j*j+3*j+11)%p;
   auto constant=[&](uint64_t v){return g.constant(v);};auto scalar=[&](Id r,uint64_t v){return v==1?r:g.op(2,r,constant(v));};auto sum=[&](const Roots& rs){Id r=rs[0];for(size_t j=1;j<rs.size();++j)r=g.op(1,r,rs[j]);return r;};
   auto load=[&](unsigned len){if(len==n){++loads;return h;}return Kernel{};};
   CT plan(N,{N},inv,[&](const Roots& rs,unsigned step,unsigned k){return conv.get(rs,step,k,load,constant,scalar,sum);});
   auto get=[&](unsigned k){return plan.get(k,[&](unsigned j){return constant(x[j]);},split,[&](Id r,uint64_t e){return scalar(r,powmod(w,e,p));},sum);};
   auto read=[&](Roots r){return paid.read(g.cells.size(),r,[&](Id i){return g.children(i);},[&](Id i,auto lookup){return g.eval(i,lookup);});};
   auto direct=[&](unsigned k){uint64_t s=0;for(unsigned j=0;j<N;++j){auto e=uint64_t(j)*k%N;if(inv)e=(N-e)%N;s=(s+mulmod(x[j],powmod(w,e,p),p))%p;}return s;};
   Roots selected{get(N/2),get(0),get(N/2)};first+=g.cells.size();auto a=read(selected);assert(a.first[0]==direct(N/2)&&a.first[1]==direct(0)&&a.first[2]==a.first[0]);comparisons+=3;assert(read(selected).second==0);++repeats;
   Roots all;for(unsigned k=0;k<N;++k)all.push_back(get(k));full+=g.cells.size();auto b=read(all);for(unsigned k=0;k<N;++k){assert(b.first[k]==direct(k));++comparisons;}assert(read(all).second==0);++repeats;
   // Same original convolution owner, same field, immutable delta CT,
   // and actual resident prefix fold in both directions.
   auto old=get(N/2);auto oldAnswer=read(Roots{old});assert(oldAnswer.second==0);
   std::vector<uint64_t> y(N);for(unsigned j=0;j<N;++j)y[j]=(5ull*j*j+13*j+7)%p;
   CT delta(N,{N},inv,[&](const Roots& rs,unsigned step,unsigned k){return conv.get(rs,step,k,load,constant,scalar,sum);});
   auto getDelta=[&](std::size_t i,unsigned k){assert(i==0);return delta.get(k,[&](unsigned j){return constant(y[j]);},split,[&](Id r,uint64_t e){return scalar(r,powmod(w,e,p));},sum);};
   ResidentModes resident;
   auto merged=[&](unsigned k){return resident.get(k,1,get,getDelta,[&](Id l,Id r){return g.op(1,l,r);});};
   Roots joined;for(unsigned k:{0u,N/2,N-1})joined.push_back(merged(k));
   auto out=read(joined);
   unsigned i=0;for(unsigned k:{0u,N/2,N-1}){
    uint64_t expected=0;for(unsigned j=0;j<N;++j){auto e=uint64_t(j)*k%N;if(inv)e=(N-e)%N;expected=(expected+mulmod((x[j]+y[j])%p,powmod(w,e,p),p))%p;}
    assert(out.first[i++]==expected);++resident_modes;
   }
   assert(read(joined).second==0&&read(Roots{old}).second==0&&read(Roots{old}).first==oldAnswer.first);++resident_repeats;
  }
 }assert(first<full&&loads==16);std::cout<<"PASS comparisons="<<comparisons<<" selected_cells="<<first<<" full_cells="<<full<<" repeat_batches="<<repeats<<" kernel_loads="<<loads<<" resident_modes="<<resident_modes<<" resident_repeats="<<resident_repeats<<"\n";
}
