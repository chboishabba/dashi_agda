// Johl Brown / DASHI. Actual original bounded centered evaluator + paid closure.
#define DASHI_HYPERFABRIC_OPERATIONS_LIBRARY
#include "modular_hyperfabric_operations.cpp"
#include "modular_hyperfabric_demand.hpp"
#include <cassert>
using namespace dashi::hyperfabric;
using namespace dashi::hyperfabric::operations;
int main(){
 std::size_t comparisons=0,newCells=0,repeated=0,refusals=0;std::uint32_t seed=613;
 auto rng=[&](unsigned n){seed=1664525u*seed+1013904223u;return seed%n;};
 for(const Z& q:std::vector<Z>{5,7,9,257,Z("461168601842738790401")})for(unsigned fixture=0;fixture<40;++fixture){
  Builder b({1,2,3});demand::Paid<Receipt> paid;Counts kept;
  for(int v:{-2,-1,0,1,2})b.atom(v);
  auto grow=[&](unsigned end){while(b.p.tags.size()<end){unsigned n=b.p.tags.size(),a=rng(n),c=rng(n);b.fork(Op(int(rng(3))-1),a,c);}};
  auto read=[&](const std::vector<std::size_t>& roots,const Limits& lim){
   Counts staged;staged.retainedBits=kept.retainedBits;
   auto result=paid.read(b.p.tags.size(),roots,[&](std::size_t i){auto c=b.p.graph.cells[i];return c.atom?demand::Roots{}:demand::Roots{c.left,c.right};},[&](std::size_t i,auto get){return evaluateCell(b.p,i,q,lim,staged,get);});
   assert(staged.cells==result.second);kept.retainedBits=staged.retainedBits;return result;
  };
  auto compare=[&](const std::vector<std::size_t>& roots){auto expected=evaluate(b.p,q);auto result=read(roots,b.limits);newCells+=result.second;
   for(std::size_t i=0;i<roots.size();++i){assert(result.first[i]==expected.values[roots[i]]);++comparisons;}
   auto again=read(roots,b.limits);assert(again.second==0&&again.first==result.first);++repeated;};
  grow(32);compare({31,17,31});grow(64);compare({63,45,17});
  auto before=paid.size(),bits=kept.retainedBits;auto x=b.atom(1),y=b.fork(Op::times,x,63);
  // Permit at least the fresh atom, but not the entire two-cell batch.
  Limits tiny=b.limits;tiny.table_bits=bits+2;
  try{read({y},tiny);assert(false);}catch(const std::runtime_error&){++refusals;}
  assert(paid.size()==before&&kept.retainedBits==bits);compare({y});
  try{read({b.p.tags.size()},b.limits);assert(false);}catch(const std::runtime_error&){++refusals;}
  assert(read({y},b.limits).second==0);
  demand::Roots all;for(std::size_t i=0;i<b.p.tags.size();++i)all.push_back(i);compare(all);
  auto exact=evaluate(b.p,q);assert(paid.size()==b.p.tags.size()&&kept.retainedBits==exact.counts.retainedBits);
 }
 std::cout<<"PASS signed_receipts="<<comparisons<<" new_cells="<<newCells<<" repeat_batches="<<repeated<<" refusals="<<refusals<<"\n";
}
