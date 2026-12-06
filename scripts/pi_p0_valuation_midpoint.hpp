#pragma once
// Shared literal valuation producer from check_pi_hyperfabric_split.cpp,
// donor blob af4d571b34b3dcdf3718f51e09fb089fae97acec.
// Requires original GMP quotient/residual owner already included.
#include <future>
#include <cstdint>
#include <sstream>
namespace paper9_valuation {
struct Factor {unsigned p,e;};
using Factors=vector<Factor>;
struct Node {Triple x;Factors p,q;};
static void addFactor(Factors& f,unsigned p,unsigned e){if(e)f.push_back({p,e});}
static void normalize(Factors& f){sort(f.begin(),f.end(),[](auto a,auto b){return a.p<b.p;});size_t k=0;for(auto v:f){if(k&&f[k-1].p==v.p)f[k-1].e+=v.e;else f[k++]=v;}f.resize(k);}
// Incremental SPF atlas. Existing entries never change; only new suffix
// slots are initialized/marked. Extend before launching any child worker.
struct Atlas {
 vector<unsigned> spf{0};
 explicit Atlas(unsigned n){extend(n);}
 void extend(unsigned n){
  const auto old=static_cast<unsigned>(spf.size()-1);
  if(n<=old)return;
  spf.resize(static_cast<size_t>(n)+1,0);
  const uint64_t first=uint64_t(old)+1;
  for(unsigned p=2;p<=old&&p<=n/p;++p)if(spf[p]==p){
   uint64_t start=std::max(uint64_t(p)*p,((first+p-1)/p)*p);
   for(uint64_t j=start;j<=n;j+=p)if(!spf[j])spf[j]=p;
  }
  // Old primes were visited in increasing order. New primes can only
  // mark multiples that have no smaller prime factor.
  for(uint64_t i=std::max(uint64_t(2),first);i<=n;++i)if(!spf[i]){
   spf[i]=static_cast<unsigned>(i);
   if(i<=n/i)for(uint64_t j=i*i;j<=n;j+=i)if(!spf[j])spf[j]=static_cast<unsigned>(i);
  }
 }
 void factor(Factors& f,unsigned n,unsigned mul=1)const{while(n>1){unsigned p=spf[n],e=0;do{n/=p;++e;}while(n>1&&spf[n]==p);addFactor(f,p,e*mul);}}
};
static Factors sumFactors(const Factors&a,const Factors&b){Factors out;out.reserve(a.size()+b.size());size_t i=0,j=0;while(i<a.size()||j<b.size()){if(j==b.size()||(i<a.size()&&a[i].p<b[j].p))out.push_back(a[i++]);else if(i==a.size()||b[j].p<a[i].p)out.push_back(b[j++]);else{out.push_back({a[i].p,a[i].e+b[j].e});++i;++j;}}return out;}
static Factors intersectRemove(Factors&a,Factors&b){Factors g;size_t i=0,j=0;while(i<a.size()&&j<b.size()){if(a[i].p<b[j].p)++i;else if(b[j].p<a[i].p)++j;else{auto e=min(a[i].e,b[j].e);g.push_back({a[i].p,e});a[i++].e-=e;b[j++].e-=e;}}auto zero=[](Factor x){return x.e==0;};a.erase(remove_if(a.begin(),a.end(),zero),a.end());b.erase(remove_if(b.begin(),b.end(),zero),b.end());return g;}
static Z product(const Factors& f,size_t a,size_t b){if(a==b)return 1;if(b-a==1){Z v;mpz_ui_pow_ui(v.get_mpz_t(),f[a].p,f[a].e);return v;}auto m=a+(b-a)/2;return product(f,a,m)*product(f,m,b);}
static void divide(Z& x,const Z& g){if(g!=1){if(!mpz_divisible_p(x.get_mpz_t(),g.get_mpz_t()))throw runtime_error("nonexact factor");mpz_divexact(x.get_mpz_t(),x.get_mpz_t(),g.get_mpz_t());}}
static Triple merge(Triple l,Triple r){mpz_mul(l.t.get_mpz_t(),l.t.get_mpz_t(),r.q.get_mpz_t());mpz_addmul(l.t.get_mpz_t(),l.p.get_mpz_t(),r.t.get_mpz_t());mpz_mul(l.p.get_mpz_t(),l.p.get_mpz_t(),r.p.get_mpz_t());mpz_mul(l.q.get_mpz_t(),l.q.get_mpz_t(),r.q.get_mpz_t());return l;}
static Node leaf(unsigned a,const Atlas* atlas){
Node n{split(a,a+1,2),{}, {}};if(a&&atlas){atlas->factor(n.p,2*a-1);atlas->factor(n.p,6*a-5);atlas->factor(n.p,6*a-1);addFactor(n.p,2,3);addFactor(n.p,3,1);atlas->factor(n.q,a,3);for(auto f:Factors{{2,18},{3,3},{5,3},{23,3},{29,3}})n.q.push_back(f);normalize(n.p);normalize(n.q);}return n;
}
// A single ordered valuation cut serves bigint joins and trace-only consumers.
struct LedgerCut {Factors g,p,q;};
static LedgerCut ledgerJoin(Factors lp,const Factors& lq,const Factors& rp,Factors rq){
 auto g=intersectRemove(lp,rq);return {std::move(g),sumFactors(lp,rp),sumFactors(lq,rq)};
}
static Node valuationJoin(Node l,Node r,Z* retained){
 auto cut=ledgerJoin(std::move(l.p),l.q,r.p,std::move(r.q));auto v=product(cut.g,0,cut.g.size());
 divide(l.x.p,v);divide(r.x.q,v);if(retained)*retained=v;
 return {merge(std::move(l.x),std::move(r.x)),std::move(cut.p),std::move(cut.q)};
}
// A cached child is immutable: only the two divided coordinates are copied.
static Node valuationJoinShared(const Node& l,const Node& r){
 auto cut=ledgerJoin(l.p,l.q,r.p,r.q);auto g=product(cut.g,0,cut.g.size());
 Z p=l.x.p,q=r.x.q;divide(p,g);divide(q,g);
 Triple t;mpz_mul(t.t.get_mpz_t(),l.x.t.get_mpz_t(),q.get_mpz_t());
 mpz_addmul(t.t.get_mpz_t(),p.get_mpz_t(),r.x.t.get_mpz_t());
 mpz_mul(t.p.get_mpz_t(),p.get_mpz_t(),r.x.p.get_mpz_t());
 mpz_mul(t.q.get_mpz_t(),l.x.q.get_mpz_t(),q.get_mpz_t());
 return {std::move(t),std::move(cut.p),std::move(cut.q)};
}
// Same midpoint tree. Distinct interval subtrees commute in evaluation
// order, NOT in multiplication order. Fixed child order at every join.
using FactorWriter=void(*)(std::ostream&,const Z&);
static Node walk(unsigned a,unsigned b,const Atlas* atlas,unsigned threads,bool reduced,std::ostream* trace=nullptr,FactorWriter emit=nullptr){
 if(trace&&!emit)throw runtime_error("missing factor writer");
 if(a==b)return {{1,1,0},{},{}};
 if(b-a==1)return leaf(a,atlas);
 unsigned m=a+(b-a)/2;Node l,r;
 if(threads>1&&b-a>=1024){
  // Each asynchronous child owns its private postorder stream. No shared writes.
  std::ostringstream lt(std::ios::out|std::ios::binary),rt(std::ios::out|std::ios::binary);
  auto task=async(launch::async,[=,&lt]{return walk(a,m,atlas,threads/2,reduced,trace?&lt:nullptr,emit);});
  r=walk(m,b,atlas,threads-threads/2,reduced,trace?&rt:nullptr,emit);l=task.get();
  if(trace){auto lbytes=lt.str(),rbytes=rt.str();trace->write(lbytes.data(),lbytes.size());trace->write(rbytes.data(),rbytes.size());}
 }else{l=walk(a,m,atlas,1,reduced,trace,emit);r=walk(m,b,atlas,1,reduced,trace,emit);}
 if(atlas){Z g;auto n=valuationJoin(std::move(l),std::move(r),trace?&g:nullptr);if(trace)emit(*trace,g);return n;}
 Z g=1;if(reduced){mpz_gcd(g.get_mpz_t(),l.x.p.get_mpz_t(),r.x.q.get_mpz_t());divide(l.x.p,g);divide(r.x.q,g);}
 if(trace)emit(*trace,g);
 return {merge(std::move(l.x),std::move(r.x)),{}, {}};
}
}
