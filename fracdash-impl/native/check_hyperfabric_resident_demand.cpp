// Bounded public arithmetic test of the actual CT/Paid/ResidentModes
// owner, not a second production FFT or field/certificate admission.
#include "modular_hyperfabric_demand.hpp"
#include <iostream>
#include <array>
#include <memory>
#include <cassert>
using namespace dashi::hyperfabric::demand;
struct Node{Roots in;uint64_t value;bool mul;};
int main(){
 constexpr uint64_t P=97;
 auto pow=[](uint64_t a,unsigned e){uint64_t r=1;for(;e;e>>=1,a=a*a%P)if(e&1)r=r*a%P;return r;};
 std::size_t modes=0,repeated=0,refused=0,suffix=0,cells=0;
 for(unsigned n:{1,2,3,4,6,8,12,16}){
  auto w=pow(5,96/n);assert(pow(w,n)==1);for(unsigned k=1;k<n;++k)assert(pow(w,k)!=1);
  std::vector<Node> graph;Paid<uint64_t> paid;ResidentModes resident;
  std::vector<std::vector<uint64_t>> input;
  std::vector<std::unique_ptr<CT>> plans;
  auto atom=[&](uint64_t x){graph.push_back({{},x,false});return graph.size()-1;};
  auto plus=[&](Id a,Id b){graph.push_back({{a,b},0,false});return graph.size()-1;};
  auto mul=[&](Id a,uint64_t e){graph.push_back({{a},pow(w,unsigned(e)),true});return graph.size()-1;};
  auto sum=[&](const Roots& x){Id r=x[0];for(size_t i=1;i<x.size();++i)r=plus(r,x[i]);return r;};
  auto split=[](unsigned m){for(unsigned d=2;d<m;++d)if(m%d==0)return d;return 0u;};
  auto get=[&](std::size_t epoch,unsigned k){
   return plans[epoch]->get(k,[&](unsigned i){return atom(input[epoch][i]);},split,mul,sum);
  };
  auto read=[&](Id root){
   return paid.read(graph.size(),Roots{root},[&](Id i){return graph[i].in;},
    [&](Id i,auto lookup){const auto& x=graph[i];if(x.in.empty())return x.value;
      if(x.mul)return lookup(x.in[0])*x.value%P;
      return (lookup(x.in[0])+lookup(x.in[1]))%P;});
  };
  std::vector<std::size_t> requests(n,0);
  auto mode=[&](unsigned k,std::size_t epoch){
   return resident.get(k,epoch,[&](unsigned j){++requests[j];return get(0,j);},
     [&](std::size_t i,unsigned j){++requests[j];return get(i+1,j);},plus);
  };
  auto direct=[&](unsigned k,std::size_t epoch){
   uint64_t v=0;for(std::size_t a=0;a<=epoch;++a)for(unsigned j=0;j<n;++j)
     v=(v+input[a][j]*pow(w,j*k%n))%P;
   return v;
  };
  Roots old;std::vector<uint64_t> oldValues;std::vector<unsigned> oldEpoch;
  for(unsigned epoch=0;epoch<5;++epoch){
   std::vector<uint64_t> v(n);for(unsigned j=0;j<n;++j)v[j]=epoch==3?0:(j*j+7*j+3*epoch+1)%19;
   input.push_back(v);plans.push_back(std::make_unique<CT>(n,std::vector<unsigned>{n},false));
   // Retain a previously queried mode and introduce a new mode on later epochs.
   for(unsigned k:{0u,epoch%n,n-1}){
    auto prev=requests[k];auto root=mode(k,epoch);assert(requests[k]-prev<=epoch+1);
    auto answer=read(root);assert(answer.first[0]==direct(k,epoch));cells+=answer.second;++modes;
    auto r=requests[k];assert(mode(k,epoch)==root&&requests[k]==r&&read(root).second==0);++repeated;
    old.push_back(root);oldValues.push_back(answer.first[0]);oldEpoch.push_back(epoch);
   }
   for(size_t i=0;i<old.size();++i){auto a=read(old[i]);assert(a.first[0]==oldValues[i]&&a.second==0);}
   if(epoch){auto prev=requests[0];assert(read(mode(0,epoch)).second==0&&requests[0]==prev);++suffix;}
  }
  for(unsigned k=0;k<n;++k){Id r=mode(k,4);assert(read(r).first[0]==direct(k,4));++modes;}
  try{mode(0,3);assert(false);}catch(const std::runtime_error&){++refused;}
  // Failure while creating a missing addition must not advance that mode.
  auto before=requests[0];try{
   resident.get(0,5,[&](unsigned k){return get(0,k);},
    [&](std::size_t,unsigned k){++requests[k];return atom(0);},
    [&](Id,Id)->Id{throw std::runtime_error("resource cap");});
   assert(false);
  }catch(const std::runtime_error&){++refused;}
  assert(requests[0]==before+1);
  auto resumed=resident.get(0,5,[&](unsigned k){return get(0,k);},
    [&](std::size_t,unsigned k){++requests[k];return atom(0);},plus);
  assert(requests[0]==before+2&&read(resumed).first[0]==direct(0,4));
 }
 std::cout<<"PASS modes="<<modes<<" repeated="<<repeated<<" suffix="<<suffix
          <<" refusals="<<refused<<" evaluated_cells="<<cells<<"\n";
}
