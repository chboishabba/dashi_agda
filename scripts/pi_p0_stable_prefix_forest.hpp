#pragma once
// Paper9: stable interval addresses, immutable cached coordinates.  The
// canonical midpoint factor trace is an independent valuation consumer.
// Prior art: ordered binary splitting, bicyclic monoid normal form Q^q P^p;
// DASHI #1559 deferred projective scales / #1561 deferred matrix action.
#include "pi_p0_valuation_midpoint.hpp"
#include <map>
#include <memory>
#include <limits>
#include <iterator>
namespace paper9_valuation {
struct Ledger {Factors p,q;};
// This consumer never forms a non-leaf P/Q/T triple or cumulative scale.
// It emits the ORIGINAL midpoint postorder trace, not the forest's trace.
static Ledger canonicalLedger(unsigned a,unsigned b,const Atlas& atlas,unsigned threads,
                              std::ostream& out,FactorWriter emit){
 if(a==b)return {};
 if(b-a==1){auto n=leaf(a,&atlas);return {std::move(n.p),std::move(n.q)};}
 unsigned m=a+(b-a)/2;Ledger l,r;
 if(threads>1&&b-a>=1024){
  std::ostringstream left,right;
  auto f=std::async(std::launch::async,[&]{return canonicalLedger(a,m,atlas,threads/2,left,emit);});
  r=canonicalLedger(m,b,atlas,threads-threads/2,right,emit);l=f.get();
  out<<left.str()<<right.str();
 }else{l=canonicalLedger(a,m,atlas,1,out,emit);r=canonicalLedger(m,b,atlas,1,out,emit);}
 auto cut=ledgerJoin(std::move(l.p),l.q,r.p,std::move(r.q));
 emit(out,product(cut.g,0,cut.g.size()));if(!out)throw std::runtime_error("trace write failed");
 return {std::move(cut.p),std::move(cut.q)};
}
struct StableForest {
 using Key=std::pair<unsigned,unsigned>;
 using Ptr=std::shared_ptr<const Node>;
 // A plan is a logical association tree. A tile is the exact midpoint
 // fold of its interval; composite children are immutable occurrences.
 // Cache execution order is not asserted by this plan.
 struct Plan {unsigned a,b;std::shared_ptr<const Plan> l,r;};
 using PlanPtr=std::shared_ptr<const Plan>;
 struct Entry {Ptr value;PlanPtr plan;size_t planBytes;};
 struct Stats {uint64_t joins=0,reused=0,leaves=0,hit=0,operandBits=0;};
 Atlas atlas{0};std::map<Key,Entry> cache;
 Entry last{};unsigned lastN=0;
 size_t budget,stableBytes=0,peakStableBytes=0;
 uint64_t evicted=0;Stats stats;
 static constexpr unsigned tile=256;
 enum class RetentionPolicy { span, bitWorkDensity };
 RetentionPolicy retentionPolicy;
 explicit StableForest(size_t bytes,RetentionPolicy policy=RetentionPolicy::span)
  :budget(bytes),retentionPolicy(policy){}
 // Proxy for saved bit-work: root coordinate bits times binary levels.
 // This is a heuristic, not measured cycles or an optimality assertion.
 static long double retentionDensity(Key k,const Entry& e){
  unsigned levels=0;for(unsigned n=k.second-k.first-1;n;n>>=1)++levels;
  return static_cast<long double>(bits(*e.value))*std::max(1u,levels)/payload(e);
 }
 static size_t payload(const Entry& e){
  const auto& n=*e.value;
  return sizeof(Entry)+sizeof(Key)+sizeof(Node)+e.planBytes+
   sizeof(mp_limb_t)*(mpz_size(n.x.p.get_mpz_t())+mpz_size(n.x.q.get_mpz_t())+mpz_size(n.x.t.get_mpz_t()))+
   sizeof(Factor)*(n.p.capacity()+n.q.capacity());
 }
 static bool aligned(unsigned a,unsigned b){auto n=b-a;return n&&!(n&(n-1))&&a%n==0;}
 static unsigned largest(unsigned n){unsigned p=1;while(p<=n/2)p*=2;return p;}
 static unsigned boundary(unsigned a,unsigned b){
  unsigned p=largest(b-a-1);while(a%p)p/=2;return a+p;
 }
 static size_t bits(const Node& n){return mpz_sizeinbase(n.x.p.get_mpz_t(),2)+mpz_sizeinbase(n.x.q.get_mpz_t(),2)+mpz_sizeinbase(n.x.t.get_mpz_t(),2);}
 // Worker-local candidates and counters; the admitted cache remains read-only
 // until all child jobs join. No duplicated cache mutation in async workers.
 struct Work {
  std::vector<std::pair<Key,Entry>> candidates;Stats stats;
  void absorb(Work&& w){
   stats.joins+=w.stats.joins;stats.reused+=w.stats.reused;stats.leaves+=w.stats.leaves;stats.hit+=w.stats.hit;stats.operandBits+=w.stats.operandBits;
   candidates.insert(candidates.end(),std::make_move_iterator(w.candidates.begin()),std::make_move_iterator(w.candidates.end()));
  }
 };
 void retain(Work& w,size_t limit){
  for(auto& c:w.candidates)cache.emplace(c.first,std::move(c.second));
  std::vector<Key> keys;for(const auto& c:cache)keys.push_back(c.first);
  if(retentionPolicy==RetentionPolicy::bitWorkDensity){
   std::map<Key,long double> scores;
   for(const auto& k:keys)scores.emplace(k,retentionDensity(k,cache.at(k)));
   std::sort(keys.begin(),keys.end(),[&](Key a,Key b){
    auto x=scores.at(a),y=scores.at(b);return x!=y?x>y:a<b;
   });
  }else std::sort(keys.begin(),keys.end(),[](Key a,Key b){auto x=a.second-a.first,y=b.second-b.first;return x!=y?x>y:a<b;});
  stableBytes=0;for(const auto& k:keys){auto it=cache.find(k);auto n=payload(it->second);if(n>limit-stableBytes){cache.erase(it);++evicted;}else stableBytes+=n;}
 }
 static void reused(Work& w,unsigned n){w.stats.reused+=n-1;++w.stats.hit;}
 static Entry join(Work& w,const Entry& l,const Entry& r){
  if(l.plan->b!=r.plan->a)throw std::logic_error("unordered forest join");
  ++w.stats.joins;w.stats.operandBits+=bits(*l.value)+bits(*r.value);
  return {std::make_shared<Node>(valuationJoinShared(*l.value,*r.value)),
          std::make_shared<Plan>(Plan{l.plan->a,r.plan->b,l.plan,r.plan}),
          sizeof(Plan)+l.planBytes+r.planBytes};
 }
 Entry range(unsigned a,unsigned b,unsigned threads,Work& w)const{
  if(a>=b)throw std::invalid_argument("empty forest interval");
  auto hit=cache.find({a,b});if(hit!=cache.end()){reused(w,b-a);return hit->second;}
  Entry e;
  if(b-a<=tile){
   w.stats.joins+=b-a-1;w.stats.leaves+=b-a;
   e={std::make_shared<Node>(walk(a,b,&atlas,threads,true)),std::make_shared<Plan>(Plan{a,b,{},{}}),sizeof(Plan)};
  }else{
   unsigned m=boundary(a,b);Entry l,r;
   if(threads>1&&b-a>=1024){
    auto task=std::async(std::launch::async,[&]{Work local;auto v=range(a,m,threads/2,local);return std::make_pair(std::move(v),std::move(local));});
    r=range(m,b,threads-threads/2,w);auto x=task.get();l=std::move(x.first);w.absorb(std::move(x.second));
   }else{l=range(a,m,1,w);r=range(m,b,1,w);}
   e=join(w,l,r);
  }
  if(b-a>=tile&&aligned(a,b)&&payload(e)<=budget)w.candidates.emplace_back(Key{a,b},e);
  return e;
 }
 // Build each newly encountered aligned tile once when the cache admits it.
 // A prior increasing prefix may be used directly instead of reassociating
 // the whole tree. Arbitrary smaller requests use the fixed-address forest.
 Entry request(unsigned n,bool append,unsigned threads=1){
  if(!n||n>10000000u||!threads||threads>4)throw std::invalid_argument("forest bounds");
  atlas.extend(6*n);Work w;Entry e;
  if(last.value&&lastN==n){reused(w,n);e=last;}
  else if(append&&last.value&&lastN<n){reused(w,lastN);e=join(w,last,range(lastN,n,threads,w));}
  else e=range(0,n,threads,w);
  return admit(n,w,std::move(e));
 }
 Entry admit(unsigned n,Work& w,Entry e){
  stats=w.stats;if(stats.joins+stats.reused!=n-1)throw std::logic_error("forest occurrence accounting");
  last={};lastN=0;
  // Charge the last root separately (conservatively double-count shared
  // plan references), and keep stable cache payload within allowance.
  auto cost=payload(e);if(cost<=budget){last=e;lastN=n;retain(w,budget-cost);}else retain(w,budget);
  peakStableBytes=std::max(peakStableBytes,stableBytes+(last.value?payload(last):0));
  if(stableBytes+(last.value?payload(last):0)>budget)throw std::logic_error("forest payload cap");
  return e;
 }
 // Plan only missing upper joins. Cached intervals and deterministic
 // midpoint tiles are terminal values, not expanded/recomputed. Each
 // level is ordered by source incidence, independent of backend order.
 using JoinOperands=std::pair<Ptr,Ptr>;
 struct FrontierSlot {unsigned a,b,level;size_t l,r;Entry value;};
 struct Frontier {
  std::vector<FrontierSlot> slots;
  std::vector<std::vector<size_t>> levels;
  size_t terminal(unsigned a,unsigned b,Entry e){
   size_t i=slots.size();slots.push_back({a,b,0,0,0,std::move(e)});return i;
  }
  size_t pair(size_t l,size_t r){
   if(slots[l].b!=slots[r].a)throw std::logic_error("frontier incidence");
   unsigned level=1+std::max(slots[l].level,slots[r].level);
   if(levels.size()<=level)levels.resize(level+1);
   size_t i=slots.size();slots.push_back({slots[l].a,slots[r].b,level,l,r,{}});
   levels[level].push_back(i);return i;
  }
 };
 size_t planRange(unsigned a,unsigned b,Frontier& plan,Work& w)const{
  if(a>=b)throw std::invalid_argument("empty frontier interval");
  auto hit=cache.find({a,b});
  if(hit!=cache.end()){reused(w,b-a);return plan.terminal(a,b,hit->second);}
  if(b-a<=tile){
   w.stats.joins+=b-a-1;w.stats.leaves+=b-a;
   Entry e{std::make_shared<Node>(walk(a,b,&atlas,1,true)),std::make_shared<Plan>(Plan{a,b,{},{}}),sizeof(Plan)};
   if(b-a>=tile&&aligned(a,b)&&payload(e)<=budget)w.candidates.emplace_back(Key{a,b},e);
   return plan.terminal(a,b,std::move(e));
  }
  unsigned m=boundary(a,b);auto l=planRange(a,m,plan,w),r=planRange(m,b,plan,w);
  return plan.pair(l,r);
 }
 // The supplied backend must return exact checked ordered Nodes, one
 // per input in order. It is not an authority on its own: the existing
 // independent root/trace verifier remains the publication boundary.
 // No cache publication until every requested join has succeeded.
 template<class BatchJoin>
 Entry requestBatched(unsigned n,bool append,size_t batchCap,BatchJoin&& execute){
  if(!n||n>10000000u||!batchCap||batchCap>1024)throw std::invalid_argument("forest batch bounds");
  atlas.extend(6*n);Work w;Frontier plan;size_t root;
  bool appended=false;
  if(last.value&&lastN==n){reused(w,n);return admit(n,w,last);}
  if(append&&last.value&&lastN<n){
   appended=true;reused(w,lastN);auto l=plan.terminal(0,lastN,last);auto r=planRange(lastN,n,plan,w);root=plan.pair(l,r);
  }else root=planRange(0,n,plan,w);
  for(size_t level=1;level<plan.levels.size();++level){
   const auto& row=plan.levels[level];
   for(size_t first=0;first<row.size();first+=batchCap){
    size_t end=std::min(row.size(),first+batchCap);
    std::vector<JoinOperands> inputs;inputs.reserve(end-first);
    for(size_t j=first;j<end;++j){
     const auto& e=plan.slots[row[j]];
     const auto& l=plan.slots[e.l].value;const auto& r=plan.slots[e.r].value;
     if(!l.value||!r.value)throw std::logic_error("unready forest frontier");
     inputs.emplace_back(l.value,r.value);
    }
    auto out=execute(inputs);
    if(out.size()!=inputs.size())throw std::logic_error("forest batch arity");
    for(size_t j=first;j<end;++j){
     auto& e=plan.slots[row[j]];
     auto& l=plan.slots[e.l].value;auto& r=plan.slots[e.r].value;
     ++w.stats.joins;w.stats.operandBits+=bits(*l.value)+bits(*r.value);
     e.value={std::make_shared<Node>(std::move(out[j-first])),
       std::make_shared<Plan>(Plan{e.a,e.b,l.plan,r.plan}),sizeof(Plan)+l.planBytes+r.planBytes};
     if(!(appended&&row[j]==root)&&e.b-e.a>=tile&&aligned(e.a,e.b)&&payload(e.value)<=budget)
      w.candidates.emplace_back(Key{e.a,e.b},e.value);
     l={};r={}; // each occurrence has exactly one parent
    }
   }
  }
  return admit(n,w,std::move(plan.slots[root].value));
 }
 // Ledger-only reconstruction of the actual association: no nonleaf
 // signed P/Q/T multiplication, factor materialization or trace emission.
 Ledger ledgerRange(unsigned a,unsigned b)const{
  if(a>=b)throw std::logic_error("invalid ledger interval");
  if(b-a==1){auto n=leaf(a,&atlas);return {std::move(n.p),std::move(n.q)};}
  auto m=a+(b-a)/2;auto l=ledgerRange(a,m),r=ledgerRange(m,b);
  auto c=ledgerJoin(std::move(l.p),l.q,r.p,std::move(r.q));
  return {std::move(c.p),std::move(c.q)};
 }
 Ledger reopenLedger(const PlanPtr& p)const{
  if(!p||p->a>=p->b)throw std::logic_error("invalid ledger plan");
  if(!p->l&&!p->r){
   if(p->b-p->a>tile)throw std::logic_error("invalid ledger tile");
   return ledgerRange(p->a,p->b);
  }
  if(!p->l||!p->r||p->l->a!=p->a||p->l->b!=p->r->a||p->r->b!=p->b)
   throw std::logic_error("invalid ledger incidence");
  auto l=reopenLedger(p->l),r=reopenLedger(p->r);
  auto c=ledgerJoin(std::move(l.p),l.q,r.p,std::move(r.q));
  return {std::move(c.p),std::move(c.q)};
 }
 // Reopen the actual logical association, not a different canonical tree.
 // A tile uses the original deterministic midpoint recursion. A composite
 // reuses the original ordered association and locally verified factors.
 Node reopen(const PlanPtr& p)const{
  if(!p->l&&!p->r)return walk(p->a,p->b,&atlas,1,true);
  if(!p->l||!p->r||p->l->a!=p->a||p->l->b!=p->r->a||p->r->b!=p->b)throw std::logic_error("invalid forest plan");
  return valuationJoin(reopen(p->l),reopen(p->r),nullptr);
 }
};
} // namespace paper9_valuation
