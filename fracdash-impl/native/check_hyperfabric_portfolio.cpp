// Johl Brown / DASHI. Exact paid-union choice, not independent root costs.
#include "modular_hyperfabric_demand.hpp"
#include <cassert>
#include <iostream>
using namespace dashi::hyperfabric::demand;
struct Cell {Roots children;uint64_t value;};
int main(){std::size_t checks=0,controls=0,selected=0,greedy=0;uint32_t seed=29;
 auto rng=[&](unsigned n){seed=1664525u*seed+1013904223u;return seed%n;};
 // Explicit counterexample: each individual direct root is cheaper, but
 // the two alternatives share a long chain. All roots evaluate to zero.
 std::vector<Cell> graph(12,Cell{{},0});graph[1].children={0};graph[2].children={1};graph[3].children={2};graph[4].children={3};graph[5].children={4};graph[6].children={4};graph[7].children={0};graph[8].children={7};graph[9].children={8};graph[10].children={0};graph[11].children={10,0};
 // Shared option cost 7 (0..6), distinct paths cost 6; adjust direct
 // options so shared union wins while both direct singleton costs <6.
 graph.push_back({{11},0});graph.push_back({{12},0});graph.push_back({{9},0});
 auto children=[&](Id i){return graph[i].children;};auto eval=[&](Id i,auto get){uint64_t x=graph[i].value;for(Id j:children(i))x+=get(j);return x;};
 Paid<uint64_t> paid;auto example=paid.choose(graph.size(),{{14,5},{13,6}},children);assert(example.roots==Roots({5,6})&&example.missing==7);assert(paid.quote(graph.size(),{14},children)==5&&paid.quote(graph.size(),{13},children)==5);++checks;
 for(unsigned fixture=0;fixture<500;++fixture){graph.clear();for(unsigned i=0;i<64;++i){Cell c{{},0};if(i>2){c.children={rng(i),rng(i)};}graph.push_back(std::move(c));}Paid<uint64_t> cache;std::set<Id> acquired;
  auto closure=[&](const Roots& roots){std::set<Id> live;auto visit=[&](auto&& self,Id i)->void{if(acquired.count(i)||!live.insert(i).second)return;for(Id j:children(i))self(self,j);};for(Id r:roots)visit(visit,r);return live;};
  for(unsigned round=0;round<4;++round){std::vector<Roots> alternatives;unsigned count=1+rng(8);for(unsigned k=0;k<count;++k)alternatives.push_back({rng(64),rng(64)});
   std::size_t best=65;Roots individually;for(const auto& r:alternatives)individually.push_back(closure({r[0]}).size()<=closure({r[1]}).size()?r[0]:r[1]);
   for(unsigned mask=0;mask<(1u<<count);++mask){Roots r;for(unsigned j=0;j<count;++j)r.push_back(alternatives[j][mask>>j&1]);best=std::min(best,closure(r).size());}
   auto chosen=cache.choose(graph.size(),alternatives,children);assert(chosen.missing==best&&cache.quote(graph.size(),chosen.roots,children)==best);for(unsigned i=0;i<count;++i)assert(chosen.roots[i]==alternatives[i][0]||chosen.roots[i]==alternatives[i][1]);
   auto newset=closure(chosen.roots);greedy+=closure(individually).size();selected+=best;auto result=cache.read(graph.size(),chosen.roots,children,eval);assert(result.second==best);acquired.insert(newset.begin(),newset.end());assert(cache.size()==acquired.size());assert(cache.choose(graph.size(),alternatives,children).missing==0);++checks;
  }
  auto before=cache.size();try{cache.choose(graph.size(),{{64}},children);assert(false);}catch(const std::runtime_error&){++controls;}assert(cache.size()==before);
 }
 assert(selected<=greedy);std::cout<<"PASS portfolio_checks="<<checks<<" chosen_new_cells="<<selected<<" individual_greedy_cells="<<greedy<<" refusals="<<controls<<"\n";
}
