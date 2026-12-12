#include "source_owned_macro.hpp"
#include "typed_cfg_fractran.hpp"
#include <iostream>
namespace F=dashi::fractran;namespace G=F::graph;namespace D=F::source_drain;namespace W=F::wide;namespace C=F::cfg;namespace T=F::typed;
using W::Nat;
static void need(bool b){if(!b)throw std::runtime_error("macro plan mismatch");}
static T::Row row(T::Op op,std::size_t d=0,std::size_t a=0,std::size_t b=0,unsigned k=0,T::Edge yes={},T::Edge no={}){return {op,d,a,b,k,std::move(yes),std::move(no)};}
// Original literal continuation producer's exact count/certify policy,
// specialized only to the ordinary CFG source boundary (no new scanner).
static std::vector<W::Segment> originalSegments(const C::CompiledCFG& c,G::State s){
 std::vector<W::Segment> result;auto e=G::scan(c.rules,s);if(!e.second)return result;
 do{W::Segment w{{e.first,e.first+1},1};if(auto n=W::count(c.rules,s,w);n&&*n>0)w.repeats=*n;
    auto end=W::certify(c.rules,s,w,G::scan);need(bool(end));result.push_back(w);s=*end;
    if(s.pc<c.source.size())break;
    e=G::scan(c.rules,s);need(bool(e.second));
 }while(true);return result;
}
int main(){
 using enum T::Op;
 T::Program p{row(add,2,0,1,0,{1,{}}),row(store,0,2,0,0,{2,{}}),row(load,1,0,0,0,{3,{}}),row(jump,0,0,0,0,{4,{{0,1},{1,0}}}),row(branchZero,0,2,0,0,{6,{}},{5,{}}),row(emit,0,0,0,0,{6,{}}),row(halt)};
 auto c=C::compile(p,3,1);D::MacroPlan plan(c.rules,c.drainRequests,p.size(),p.size());
 size_t macros=0,points=0,ordinals=0,refused=0,segments=0;
 for(unsigned a:{0u,1u,7u,127u,255u})for(unsigned b:{0u,1u,42u,255u}){
  T::State t;t.regs={T::Word(a),T::Word(b),T::Word(9)};t.memory={T::Word(11)};auto s=C::seed(c,t);
  while(t.status==T::Status::live){
   auto m=plan.run(s,100000,p[s.pc].op==halt);need(bool(m));auto orig=C::step(c,s,100000,true);need(bool(orig));auto [end,r]=*orig;
   need(m->clock==r.ordinals.size()&&m->endpoint==end&&m->halted==r.halted);
   need(m->segments==originalSegments(c,s));
   std::vector<size_t> path;for(auto& w:m->segments)for(Nat n=0;n<w.repeats;++n)path.insert(path.end(),w.word.begin(),w.word.end());need(path==r.ordinals);
   std::vector<G::State> hist{s};for(auto i:path){auto e=G::scan(c.rules,hist.back());need(e.second&&e.first==i);hist.push_back(*e.second);}
   // Check exact points at every segment boundary and its neighbouring tick.
   std::vector<size_t> qs{0,path.size()/2,path.size()};size_t k=0;
   for(auto& w:m->segments){k+=2*w.repeats.convert_to<size_t>();qs.push_back(k-1);qs.push_back(k);}
   for(auto q:qs){auto got=plan.run(s,m->clock,p[s.pc].op==halt,Nat(q));need(got&&got->point==hist[q]&&got->segments==m->segments);++points;}
   if(m->clock){need(!plan.run(s,m->clock-1,false));++refused;}
   segments+=m->segments.size();ordinals+=path.size();++macros;t=C::observe(c,end,t,r);s=end;
  }
 }
 // Trap is an original endpoint outside source range. A synthetic altered
 // boundary policy inside a drain must disable the contraction, never skip it.
 auto d=c.drainRequests.front();
 D::MacroPlan stop(c.rules,c.drainRequests,p.size(),p.size(),{d.source});
 T::State t;t.regs={T::Word(7),T::Word(5),T::Word(0)};t.memory={T::Word(0)};auto s=C::seed(c,t);
 auto first=stop.run(s,100000,false);need(first&&first->endpoint.pc==d.source);
 auto direct=s;for(auto& w:first->segments)for(Nat n=0;n<w.repeats;++n)for(auto i:w.word){auto e=G::scan(c.rules,direct);need(e.second&&e.first==i);direct=*e.second;}need(direct==first->endpoint);
 std::cout<<"macros="<<macros<<" points="<<points<<" ordinals="<<ordinals<<" segments="<<segments<<" refused="<<refused<<" synthetic_stop=1\n";
}
