// Johl Brown / DASHI. Demand-selected convolution rows using admitted kernels.
#pragma once
#include "modular_hyperfabric_demand.hpp"
#include <memory>
namespace dashi::hyperfabric::demand {
// Descriptor is produced by the existing certified native convolution owner.
// This is a trusted local interface, not a serialized certificate parser.
struct Kernel {
 unsigned kind=0,n=0,m=0;
 uint64_t scale=0;
 std::vector<unsigned> perm,split;
 std::vector<uint64_t> chirp,spectrum,phase;
};
class ConvolutionRows {
 struct State {
  CT forward,inverse;
  std::map<unsigned,Id> outputs;
  explicit State(unsigned m):forward(m,{m},false),inverse(m,{m},true){}
 };
 const unsigned order;
 std::map<unsigned,Kernel> kernels;
 std::map<Roots,std::unique_ptr<State>> states;
public:
 explicit ConvolutionRows(unsigned L):order(L){need(L&&L<=4096,"primary order");}
 // The canonical kernel uses the positive root. CRT subrows and negative
 // phase use a permutation of its output addresses, not a new field.
 template<class Load,class Constant,class Scalar,class Sum>
 std::optional<Id> get(const Roots& x,unsigned step,unsigned k,Load load,Constant constant,Scalar scalar,Sum sum){
  unsigned n=x.size();need(n>1&&order%n==0&&k<n&&step<order,"convolution row scope");
  auto it=kernels.find(n);if(it==kernels.end()){
   Kernel h=load(n);if(!h.kind)return std::nullopt;
   need(h.n==n&&h.m&&h.m<=8192&&h.phase.size()==h.m&&h.spectrum.size()==h.m&&h.split.size()>h.m&&h.scale,"kernel shape");
   if(h.kind==1){need(h.m==n-1&&h.perm.size()==h.m,"Rader shape");std::vector<bool> seen(n);for(unsigned a:h.perm){need(a&&a<n&&!seen[a],"Rader permutation");seen[a]=true;}}
   else need(h.kind==2&&h.m>=2*n-1&&h.chirp.size()==n,"Bluestein shape");
   it=kernels.emplace(n,std::move(h)).first;
  }
  const Kernel& h=it->second;unsigned unit=order/n;need(step%unit==0&&std::gcd(step/unit,n)==1,"primitive row phase");
  k=unsigned(uint64_t(k)*(step/unit)%n);
  auto& ptr=states[x];if(!ptr)ptr=std::make_unique<State>(h.m);auto& s=*ptr;
  auto hit=s.outputs.find(k);if(hit!=s.outputs.end())return hit->second;
  Id result;
  if(h.kind==1&&k==0)result=sum(x);
  else {
   unsigned index=k;if(h.kind==1){auto p=std::find(h.perm.begin(),h.perm.end(),k);need(p!=h.perm.end(),"Rader frequency");index=unsigned(p-h.perm.begin());}
   auto input=[&](unsigned j)->Id{if(h.kind==1)return x[h.perm[(h.m-j)%h.m]];return j<n?scalar(x[j],h.chirp[j]):constant(0);};
   auto split=[&](unsigned j){return h.split[j];};auto phaseMul=[&](Id r,uint64_t e){return scalar(r,h.phase[e%h.m]);};
   auto product=[&](unsigned j){return scalar(s.forward.get(j,input,split,phaseMul,sum),h.spectrum[j]);};
   result=scalar(s.inverse.get(index,product,split,phaseMul,sum),h.scale);
   if(h.kind==1)result=sum(Roots{x[0],result});else result=scalar(result,h.chirp[k]);
  }
  s.outputs.emplace(k,result);return result;
 }
};
} // namespace dashi::hyperfabric::demand
