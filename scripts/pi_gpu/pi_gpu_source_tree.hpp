#pragma once
// Original midpoint tree, ordered dependency levels, no CPU arithmetic fallback.
// Leaf construction, exact division, valuation and sign remain existing owners.
#include "../paper9_native_receipt_format.hpp"
#include "pi_gpu_admission.hpp"
#include "pi_gpu_valuation_resident.hpp"
namespace paper9_gpu_tree {
struct Entry {unsigned a,b,level;size_t l,r;P9::Node node;Z factor=1;};
struct Plan {
 std::vector<Entry> nodes;std::vector<std::vector<size_t>> levels;
 size_t build(unsigned a,unsigned b,const P9::Atlas& atlas){
  need(a<b);
  if(b-a==1){auto idx=nodes.size();nodes.push_back({a,b,0,0,0,P9::leaf(a,&atlas),1});return idx;}
  unsigned m=a+(b-a)/2;size_t l=build(a,m,atlas),r=build(m,b,atlas);
  unsigned level=1+std::max(nodes[l].level,nodes[r].level);
  if(levels.size()<=level)levels.resize(level+1);
  size_t idx=nodes.size();nodes.push_back({a,b,level,l,r,{},1});levels[level].push_back(idx);return idx;
 }
};
static void factorText(std::ostream& os,const Z& z){os<<z.get_str()<<'\n';}
template<class Backend>
static P9::Node run(Host& h,Backend& gpu,const char* valuationSpv,unsigned a,unsigned b,size_t& joins,std::ostream* canonical=nullptr,unsigned cutoffCap=256,GPUAdmission admission=GPUAdmission::exhaustive,ResidentValuation* retainedValuation=nullptr){
 need(a<b&&b<=cutoffCap&&cutoffCap<=(1u<<20));
 size_t valuationSubmissions=0,releasedChildren=0;
 ResidentValuation localValuation(h,valuationSpv);auto& valuation=retainedValuation?*retainedValuation:localValuation;
 P9::Atlas atlas(6*b);Plan plan;size_t root=plan.build(a,b,atlas);
 for(size_t level=1;level<plan.levels.size();++level){
  auto& row=plan.levels[level];
  for(size_t first=0;first<row.size();first+=Backend::batchCap/4){
   size_t last=std::min(row.size(),first+Backend::batchCap/4);
   struct Pending {size_t idx;P9::LedgerCut cut;std::array<std::pair<Z,Z>,4> ops;};
   std::vector<Pending> pending;std::vector<typename Backend::Operand> inputs;
   std::vector<std::pair<const P9::Node*,const P9::Node*>> children;
   for(size_t j=first;j<last;++j){
    const auto& e=plan.nodes[row[j]];
    children.emplace_back(&plan.nodes[e.l].node,&plan.nodes[e.r].node);
   }
   auto cuts=batchDeviceCuts(h,valuationSpv,children,valuationSubmissions,[&](const Words& w){return valuation.run(w);});
   need(cuts.size()==last-first);
   for(size_t j=first;j<last;++j){
    size_t idx=row[j];auto& e=plan.nodes[idx];const auto& l=plan.nodes[e.l].node;const auto& r=plan.nodes[e.r].node;
    auto cut=std::move(cuts[j-first]);Z g=P9::product(cut.g,0,cut.g.size()),lp=l.x.p,rq=r.x.q;
    Z independent;mpz_gcd(independent.get_mpz_t(),lp.get_mpz_t(),rq.get_mpz_t());need(g==independent);
    e.factor=g;P9::divide(lp,g);P9::divide(rq,g);
    Pending task{idx,std::move(cut),{{{lp,r.x.p},{l.x.q,rq},{l.x.t,rq},{lp,r.x.t}}}};
    for(auto& xy:task.ops)inputs.emplace_back(magnitude(xy.first),magnitude(xy.second));
    pending.push_back(std::move(task));
   }
   auto out=gpu.run(inputs);need(out.size()==inputs.size());
   for(size_t j=0;j<pending.size();++j){
    auto& task=pending[j];std::array<Z,4> z;
    for(size_t i=0;i<4;++i){auto& w=out[4*j+i];auto& xy=task.ops[i];z[i]=readWords(w.data(),w.size());
     if((xy.first<0)!=(xy.second<0))z[i]=-z[i];
     if(admission==GPUAdmission::exhaustive)need(z[i]==xy.first*xy.second);}
    Triple t{z[0],z[1],z[2]+z[3]};auto& e=plan.nodes[task.idx];
    need(t.q>0);
    if(admission==GPUAdmission::exhaustive)need(abs(t.p)==P9::product(task.cut.p,0,task.cut.p.size())&&t.q==P9::product(task.cut.q,0,task.cut.q.size()));
    e.node={std::move(t),std::move(task.cut.p),std::move(task.cut.q)};++joins;
    // Literal midpoint topology is a tree: each child has exactly one
    // consumer. Keep its address and factor, release its arithmetic fibre.
    plan.nodes[e.l].node=P9::Node{};plan.nodes[e.r].node=P9::Node{};releasedChildren+=2;
   }
  }
 }
 need(releasedChildren==2*size_t(b-a-1));
 // Original canonical factor stream, independent walk, and original GMP root.
 std::ostringstream got,refTrace;for(auto& e:plan.nodes)if(e.level)factorText(got,e.factor);
 const auto& node=plan.nodes[root].node;
 if(admission==GPUAdmission::exhaustive){
  auto cpu=P9::walk(a,b,&atlas,1,true,&refTrace,factorText);auto ref=split(a,b,2);
  need(got.str()==refTrace.str());
  need(node.x.p==cpu.x.p&&node.x.q==cpu.x.q&&node.x.t==cpu.x.t);
  need(node.x.p==ref.p&&node.x.q==ref.q&&node.x.t==ref.t);
 }
 if(canonical){
  canonical->write("P9GCD1\n",7);paper9_receipt::writeU32(*canonical,b-a);
  // The compact receipt format is rooted at zero, not arbitrary intervals.
  need(a==0);
  for(const auto& e:plan.nodes)if(e.level)paper9_receipt::writeFactor(*canonical,e.factor);
  need(bool(*canonical));
 }
 std::cout<<"RESIDENT_TREE interval="<<a<<":"<<b<<" levels="<<plan.levels.size()<<" valuation_submissions="<<valuationSubmissions<<" released_children="<<releasedChildren<<" trace_sha="<<sha(got.str())<<(admission==GPUAdmission::exhaustive?" exact=1 policy=exhaustive":" policy=independent_replay_pending")<<"\n"<<std::flush;
 return node;
}
// Same literal native receipt and one-floor endpoint as original GMP.
template<class Root,class Trace>
static void certifySource(Root&& root,Trace&& emit,unsigned digits,
 const char* receiptPath=nullptr,const char* tracePath=nullptr,unsigned cutoffCap=256,GPUAdmission admission=GPUAdmission::exhaustive){
 need(admission==GPUAdmission::exhaustive||(receiptPath&&tracePath));
 need((receiptPath==nullptr)==(tracePath==nullptr)&&cutoffCap>=2&&cutoffCap<=(1u<<20)&&digits/14+2<=cutoffCap);
 unsigned n=digits/14+2,bits=static_cast<unsigned>(ceil(digits*log2(10.0)))+64;
 namespace Endpoint=paper9_factorized_endpoint;
 const bool factorizedReceipt=paper9_receipt::factorizedFormat();
 const auto endpointMode=Endpoint::mode(factorizedReceipt);
 const bool factorizedEndpoint=endpointMode!=Endpoint::Mode::legacy;
 Z decimal,five;
 if(factorizedEndpoint)mpz_ui_pow_ui(five.get_mpz_t(),5,digits);
 if(!factorizedEndpoint||endpointMode==Endpoint::Mode::audit)mpz_ui_pow_ui(decimal.get_mpz_t(),10,digits);
 for(unsigned attempt=1;attempt<=4;++attempt){
  need(n<=cutoffCap);
  auto s=root(n);
  auto leaf=split(n,n+1,2);
  Z delta=s.p*leaf.t;
  Triple adjacent;
  if(!factorizedEndpoint||!factorizedReceipt||endpointMode==Endpoint::Mode::audit)
   adjacent=Triple{s.p*leaf.p,s.q*leaf.q,s.t*leaf.q+delta};
  Z scale=Z(1)<<bits,z,radicand=10005*scale*scale;mpz_sqrt(z.get_mpz_t(),radicand.get_mpz_t());
  need(z*z<=radicand&&radicand<(z+1)*(z+1));
  paper9_receipt::Window w;Z x;bool admitted=false;
  if(factorizedEndpoint){
   auto candidate=Endpoint::admit(Endpoint::basis(five,s.q),s.t,leaf.q,delta,z,digits,bits);
   admitted=candidate.admitted();
   if(endpointMode==Endpoint::Mode::audit)
    paper9_receipt::auditEndpoint(candidate,paper9_receipt::window(s,adjacent,z,scale),decimal,leaf.q);
   x=std::move(candidate.floor);
   if(admitted&&!factorizedReceipt)w=paper9_receipt::window(s,adjacent,z,scale);
  }else{
   w=paper9_receipt::window(s,adjacent,z,scale);
   need(w.lowN*w.highD<=w.highN*w.lowD);
   x=floor_div(w.lowN*decimal,w.lowD);
   need(x*w.lowD<=w.lowN*decimal&&w.lowN*decimal<(x+1)*w.lowD);
   admitted=w.highN*decimal<(x+1)*w.highD;
  }
  if(admitted){
   auto output=x.get_str();auto digest=sha(output);
   need(output.size()==size_t(digits)+1&&output.front()=='3');
   if(admission==GPUAdmission::exhaustive){auto receipt=::certify(digits,2,true,true);need(output.size()==receipt.length&&digest==receipt.digest);}
   if(receiptPath){
    std::ofstream out(receiptPath),factors(tracePath,std::ios::binary);
    need(bool(out)&&bool(factors));
    paper9_receipt::writeReceipt(out,digits,n,bits,s,adjacent,z,scale,w,output);
    emit(n,factors);
    out.close();factors.close();need(bool(out)&&bool(factors));
    std::cout<<"CERT digits="<<digits<<" cutoff="<<n<<" bits="<<bits<<" sha="<<digest<<"\n";
   }
   std::cout<<(admission==GPUAdmission::exhaustive?"RESIDENT_CERTIFIED":"GPU_UNADMITTED")<<" digits="<<digits<<" cutoff="<<n<<" attempts="<<attempt<<" sha="<<digest<<"\n"<<std::flush;return;
  }
  n+=std::max(1u,n/16);bits+=std::max(32u,bits/16);
 }
 throw std::runtime_error("resident strict admission attempt cap");
}
template<class Backend>
static void certifyDigits(Host& h,Backend& gpu,const char* valuationSpv,unsigned digits,size_t& joins,
 const char* receiptPath=nullptr,const char* tracePath=nullptr,unsigned cutoffCap=256,GPUAdmission admission=GPUAdmission::exhaustive){
 ResidentValuation valuation(h,valuationSpv);
 std::string bytes;
 certifySource([&](unsigned n){
  std::ostringstream trace(std::ios::out|std::ios::binary);
  auto node=run(h,gpu,valuationSpv,0,n,joins,tracePath?&trace:nullptr,cutoffCap,admission,&valuation);
  if(tracePath)bytes=trace.str();
  return std::move(node.x);
 },[&](unsigned,std::ostream& out){out.write(bytes.data(),static_cast<std::streamsize>(bytes.size()));},
 digits,receiptPath,tracePath,cutoffCap,admission);
}
}
