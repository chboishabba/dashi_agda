#pragma once
// Bounded, untrusted checkpoint for the actual latest StableForest root.
// Independent original GCD root before installing; default restores
// the parsed association's ledger without a second signed P/Q/T walk.
// Full replay remains a referee. No hash trust or cold speed claim.
#include "pi_p0_stable_prefix_forest.hpp"
#include <fstream>
namespace paper9_valuation {
struct PrefixCheckpoint {
 static constexpr const char* schema="P9FOREST1 Chudnovsky-A13591409-B545140134-C640320cube cross-gcd-all tile256 P9GCD1";
 static constexpr unsigned maxDepth=128, maxCutoff=10000000, defaultReplayLimit=1000000;
 static void require(bool ok,const char* msg){if(!ok)throw std::runtime_error(msg);}
 static void u32(std::ostream& o,uint32_t v){for(int i=3;i>=0;--i)o.put(char((v>>(8*i))&255));}
 static uint32_t u32(std::istream& in){uint32_t v=0;for(unsigned i=0;i<4;++i){int c=in.get();require(c!=EOF,"truncated checkpoint");v=(v<<8)|unsigned(c);}return v;}
 static void blob(std::ostream& out,const std::string& b){require(b.size()<=UINT32_MAX,"checkpoint field too large");u32(out,b.size());out.write(b.data(),b.size());}
 static std::string blob(std::istream& in,size_t cap){auto n=u32(in);require(n<=cap,"checkpoint field bound");std::string b(n,'\0');in.read(b.data(),n);require(bool(in),"truncated checkpoint field");return b;}
 static void integer(std::ostream& o,const Z& z){blob(o,z.get_str(16));}
 static Z integer(std::istream& in,size_t cap){auto s=blob(in,cap);Z z;require(!s.empty()&&mpz_set_str(z.get_mpz_t(),s.c_str(),16)==0&&z.get_str(16)==s,"noncanonical integer");return z;}
 static void plan(std::ostream& o,const StableForest::PlanPtr& p,unsigned depth=0){
  require(p&&depth<=maxDepth&&p->a<p->b&&p->b<=maxCutoff,"checkpoint plan bound");
  u32(o,p->a);u32(o,p->b);require(bool(p->l)==bool(p->r),"checkpoint children");
  o.put(p->l?1:0);
  if(p->l){require(p->l->a==p->a&&p->l->b==p->r->a&&p->r->b==p->b,"checkpoint plan incidence");plan(o,p->l,depth+1);plan(o,p->r,depth+1);}
  else require(p->b-p->a<=StableForest::tile,"checkpoint tile");
 }
 static StableForest::PlanPtr plan(std::istream& in,unsigned a,unsigned b,size_t& nodes,size_t maxNodes,unsigned depth=0){
  require(depth<=maxDepth&&nodes<maxNodes&&a<b,"checkpoint plan limit");++nodes;
  require(u32(in)==a&&u32(in)==b,"checkpoint source address");
  int tag=in.get();require(tag==0||tag==1,"checkpoint plan tag");
  if(!tag){require(b-a<=StableForest::tile,"checkpoint tile");return std::make_shared<StableForest::Plan>(StableForest::Plan{a,b,{},{}});}
  // Child address is encoded directly, rewind only the fixed 8-byte prefix.
  auto pos=in.tellg();require(pos!=std::streampos(-1),"checkpoint seek");
  auto la=u32(in),m=u32(in);require(la==a&&a<m&&m<b,"checkpoint split");
  in.seekg(pos);require(bool(in),"checkpoint seek");
  auto l=plan(in,a,m,nodes,maxNodes,depth+1),r=plan(in,m,b,nodes,maxNodes,depth+1);
  return std::make_shared<StableForest::Plan>(StableForest::Plan{a,b,l,r});
 }
 static bool same(const Triple& a,const Triple& b){return a.p==b.p&&a.q==b.q&&a.t==b.t;}
 static void write(std::ostream& out,const StableForest& f){
  require(f.last.value&&f.lastN&&f.last.plan->a==0&&f.last.plan->b==f.lastN,"no retained prefix");
  require(StableForest::payload(f.last)<=f.budget,"checkpoint budget");
  blob(out,schema);u32(out,f.lastN);plan(out,f.last.plan);
  integer(out,f.last.value->x.p);integer(out,f.last.value->x.q);integer(out,f.last.value->x.t);
  require(bool(out),"checkpoint write");
 }
 enum class ReplayMode { rootAndLedger, fullTree };
 static void restore(std::istream& in,StableForest& dest,size_t encodedBytes,unsigned replayLimit=defaultReplayLimit,
                     ReplayMode mode=ReplayMode::rootAndLedger){
  require(!dest.last.value&&dest.cache.empty(),"restore into nonempty forest");
  // Encoded hex may use two bytes per GMP byte; allowance is deliberately
  // conservative and independent of process RSS. No oversized allocations.
  require(dest.budget>0&&dest.budget<=SIZE_MAX/4&&encodedBytes<=4*dest.budget,"checkpoint byte allowance");
  require(blob(in,256)==schema,"checkpoint source/version/codec");
  unsigned n=u32(in);require(n&&n<=maxCutoff&&n<=replayLimit,"checkpoint cutoff/replay allowance");
  size_t nodes=0;auto p=plan(in,0,n,nodes,dest.budget/sizeof(StableForest::Plan));
  Triple supplied{integer(in,encodedBytes),integer(in,encodedBytes),integer(in,encodedBytes)};
  require(in.peek()==EOF&&!in.bad(),"checkpoint trailing bytes");
  StableForest staging(dest.budget,dest.retentionPolicy);staging.atlas.extend(6*n);
  // Literal midpoint source binds all signed coordinates. Plan parsing
  // binds ordered leaves; Paper9StablePrefixTreeExact supplies the
  // association theorem (kernel acceptance remains pending).
  require(same(split(0,n,2),supplied),"checkpoint independent source replay");
  Node rebuilt;
  if(mode==ReplayMode::fullTree){
   rebuilt=staging.reopen(p);
   require(same(rebuilt.x,supplied),"checkpoint poisoned root");
  }else{
   auto ledger=staging.reopenLedger(p);
   Z absoluteP=supplied.p;if(absoluteP<0)absoluteP=-absoluteP;
   require(product(ledger.p,0,ledger.p.size())==absoluteP&&
           product(ledger.q,0,ledger.q.size())==supplied.q,
           "checkpoint factor ledger mismatch");
   rebuilt={std::move(supplied),std::move(ledger.p),std::move(ledger.q)};
  }
  StableForest::Entry e{std::make_shared<Node>(std::move(rebuilt)),p,nodes*sizeof(StableForest::Plan)};
  auto cost=StableForest::payload(e);require(cost<=dest.budget,"checkpoint retained allowance");
  staging.last=std::move(e);staging.lastN=n;staging.peakStableBytes=cost;
  dest=std::move(staging);
 }
};
} // namespace paper9_valuation
