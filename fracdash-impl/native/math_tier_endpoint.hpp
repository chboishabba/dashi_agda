#pragma once
// Exact CPU endpoint kernels; Paper9 scope/reopen and #1548 paid-step donors.
// Classical grouped permanent, matrix action, signed game bounds, LP and DPLL.
// Not extracted Agda, not GPU execution, not an asymptotic theorem.
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <climits>
#include <functional>
#include <iostream>
#include <map>
#include <optional>
#include <set>
#include <stdexcept>
#include <vector>
namespace dashi::native::math_tier {
using Z=mpz_class;
using V=std::vector<Z>;
using M=std::vector<V>;
using CNF=std::vector<V>;
inline void need(bool p,const char* m){if(!p)throw std::runtime_error(m);}
struct Work {size_t discovery=0,apply=0,lift=0,audit=0,failed=0,hits=0,states=0,peak=0,bytes=0;size_t total()const{return discovery+apply+lift+audit+failed;}};
inline Z dot(const V&a,const V&b,Work&w){need(a.size()==b.size(),"dot shape");Z v=0;for(size_t i=0;i<a.size();++i){mpz_addmul(v.get_mpz_t(),a[i].get_mpz_t(),b[i].get_mpz_t());++w.apply;}return v;}
inline V action(const M&a,const V&v,Work&w){V out;for(auto&r:a)out.push_back(dot(r,v,w));return out;}
inline V chain(const std::vector<M>&a,V v,Work&w){for(auto i=a.rbegin();i!=a.rend();++i)v=action(*i,v,w);return v;}
inline M product(const M&a,const M&b,Work&w){need(!b.empty(),"empty factor");M out(a.size(),V(b[0].size()));for(size_t j=0;j<b[0].size();++j){V col;for(auto&r:b){need(r.size()==b[0].size(),"ragged factor");col.push_back(r[j]);}for(size_t i=0;i<a.size();++i)out[i][j]=dot(a[i],col,w);}return out;}
struct Matching {Z reduced=1;V factors;Z absolute(Work&w)const{Z r=reduced;if(r==0)return r;for(auto&f:factors){r*=f;++w.lift;}return r;}Z modular(const Z&m,Work&w)const{need(m>1,"modulus");Z r;mpz_mod(r.get_mpz_t(),reduced.get_mpz_t(),m.get_mpz_t());for(auto&f:factors){r*=f;mpz_mod(r.get_mpz_t(),r.get_mpz_t(),m.get_mpz_t());++w.lift;}return r;}};
inline Matching permanent(M a,Work&w){size_t n=a.size();Matching out;for(auto&r:a){need(r.size()==n,"square");Z g=0;for(auto&x:r){mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),x.get_mpz_t());++w.discovery;}if(g>1){out.factors.push_back(g);for(auto&x:r){mpz_divexact(x.get_mpz_t(),x.get_mpz_t(),g.get_mpz_t());++w.apply;}}}for(size_t j=0;j<n;++j){Z g=0;for(auto&r:a){mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),r[j].get_mpz_t());++w.discovery;}if(g>1){out.factors.push_back(g);for(auto&r:a){mpz_divexact(r[j].get_mpz_t(),r[j].get_mpz_t(),g.get_mpz_t());++w.apply;}}}
 std::map<V,size_t> groups;for(size_t j=0;j<n;++j){V col;for(auto&r:a){col.push_back(r[j]);++w.discovery;}++groups[col];}std::vector<V> cols;std::vector<size_t> counts;for(auto&[c,k]:groups){cols.push_back(c);counts.push_back(k);}std::map<std::vector<size_t>,Z> memo;
 std::function<Z(size_t)> rec=[&](size_t r)->Z{if(r==n)return 1;if(auto it=memo.find(counts);it!=memo.end()){++w.hits;return it->second;}++w.states;Z s=0;for(size_t j=0;j<cols.size();++j){++w.discovery;if(!counts[j]||cols[j][r]==0)continue;Z k=counts[j];--counts[j];Z t=rec(r+1);++counts[j];s+=k*cols[j][r]*t;w.apply+=2;}memo.emplace(counts,s);w.peak=std::max(w.peak,memo.size());return s;};out.reduced=rec(0);return out;}
// Classical fraction-free Bareiss; exact division guards on every pivot.
inline Z determinant(M a,Work&w){size_t n=a.size();for(auto&r:a)need(r.size()==n,"square");if(!n)return 1;Z prev=1,sign=1;for(size_t k=0;k+1<n;++k){size_t p=k;while(p<n&&a[p][k]==0){++p;++w.discovery;}if(p==n)return 0;if(p!=k){std::swap(a[p],a[k]);sign=-sign;}Z pivot=a[k][k];for(size_t i=k+1;i<n;++i){for(size_t j=k+1;j<n;++j){Z num=a[i][j]*pivot-a[i][k]*a[k][j];need(mpz_divisible_p(num.get_mpz_t(),prev.get_mpz_t()),"Bareiss nonexact");mpz_divexact(a[i][j].get_mpz_t(),num.get_mpz_t(),prev.get_mpz_t());w.apply+=3;}a[i][k]=0;}prev=pivot;}return sign*a[n-1][n-1];}
struct Edge{size_t u,v;Z weight;std::vector<size_t> p;};
inline Z upper(const std::vector<Edge>&es,const std::vector<int>&a,Work&w){Z z=0;for(auto&e:es){++w.apply;if(a[e.u]<0||a[e.v]<0){if(e.weight>0)z+=e.weight;}else if(e.p[size_t(a[e.u])]==size_t(a[e.v]))z+=e.weight;}return z;}
struct Game{Z value;std::vector<int> witness;};
inline Game game(size_t n,size_t q,const std::vector<Edge>&es,Work&w){need(q>0&&q<=size_t(INT_MAX),"alphabet");std::vector<size_t> parent(n);for(size_t i=0;i<n;++i)parent[i]=i;auto root=[&](size_t i){while(i!=parent[i])i=parent[i];return i;};for(auto&e:es){need(e.u<n&&e.v<n&&e.p.size()==q,"edge");std::set<size_t> p(e.p.begin(),e.p.end());need(p.size()==q&&*p.rbegin()<q,"permutation");parent[root(e.u)]=root(e.v);++w.discovery;}std::map<size_t,std::vector<size_t>> parts;for(size_t i=0;i<n;++i)parts[root(i)].push_back(i);Game out{0,std::vector<int>(n,-1)};for(auto&[r,vs]:parts){std::vector<Edge> edges;for(auto&e:es){++w.discovery;if(root(e.u)==r)edges.push_back(e);}std::optional<Z> best;std::vector<int> a(n,-1),wit;std::function<void(size_t)> rec=[&](size_t i){++w.states;Z b=upper(edges,a,w);if(best&&b<=*best){++w.failed;return;}if(i==vs.size()){best=b;wit=a;return;}for(size_t x=0;x<q;++x){a[vs[i]]=int(x);rec(i+1);}a[vs[i]]=-1;};rec(0);need(bool(best),"no game witness");out.value+=*best;for(auto i:vs){out.witness[i]=wit[i];++w.lift;}}need(upper(es,out.witness,w)==out.value,"game witness");return out;}
struct LP {M a;V b,c,x,y,sl,sr;Z lo,hi;};
inline LP lp(M a,V b,V c,V x,V y,Work&w){need(a.size()==b.size()&&y.size()==b.size()&&x.size()==c.size(),"LP shape");LP p{a,b,c,x,y,b,V(c.size()),dot(c,x,w),dot(b,y,w)};for(size_t i=0;i<a.size();++i)p.sl[i]-=dot(a[i],x,w);for(size_t j=0;j<c.size();++j){V col;for(auto&r:a)col.push_back(r[j]);p.sr[j]=dot(col,y,w)-c[j];}return p;}
inline void update(LP&p,bool dual,size_t j,const Z&d,Work&w){if(!dual){need(j<p.x.size(),"x index");p.x[j]+=d;p.lo+=p.c[j]*d;for(size_t i=0;i<p.sl.size();++i){p.sl[i]-=p.a[i][j]*d;++w.apply;}}else{need(j<p.y.size(),"y index");p.y[j]+=d;p.hi+=p.b[j]*d;for(size_t i=0;i<p.sr.size();++i){p.sr[i]+=p.a[j][i]*d;++w.apply;}}}
inline bool verifyLP(const LP&p,const Z&tol,Work&w){need(tol>=0,"tolerance");auto q=lp(p.a,p.b,p.c,p.x,p.y,w);if(q.sl!=p.sl||q.sr!=p.sr||q.lo!=p.lo||q.hi!=p.hi)return false;for(auto v:{p.x,p.y,p.sl,p.sr})for(auto&z:v){++w.audit;if(z<0)return false;}return p.hi>=p.lo&&p.hi-p.lo<=tol;}
inline CNF canonical(CNF c,Work&w){CNF out;for(auto&r:c){for(auto&x:r){need(x!=0,"zero literal");++w.discovery;}std::sort(r.begin(),r.end());r.erase(std::unique(r.begin(),r.end()),r.end());bool taut=false;for(auto&x:r){++w.discovery;if(std::binary_search(r.begin(),r.end(),Z(-x)))taut=true;}if(!taut)out.push_back(std::move(r));}std::sort(out.begin(),out.end());out.erase(std::unique(out.begin(),out.end()),out.end());return out;}
inline CNF restrictCNF(const CNF&c,const Z&lit,Work&w){CNF out;for(auto&r:c){V v;bool sat=false;for(auto&x:r){++w.apply;if(x==lit)sat=true;else if(x!=-lit)v.push_back(x);}if(!sat)out.push_back(std::move(v));}return canonical(std::move(out),w);}
using Answer=std::optional<V>;
struct SAT{Work&w;size_t cap,budget;std::map<CNF,Answer> cache;SAT(Work&work,size_t c,size_t b):w(work),cap(c),budget(b){}
 size_t payload(const CNF&c,const Answer&a){size_t z=1;for(auto&r:c){++z;for(auto&x:r)z+=x.get_str().size()+1;}if(a)for(auto&x:*a)z+=x.get_str().size()+1;return z;}
 Answer rec(CNF c){V forced;for(;;){if(c.empty())return forced;if(c.front().empty())return {};auto i=std::find_if(c.begin(),c.end(),[](auto&r){return r.size()==1;});w.discovery+=c.size();if(i==c.end())break;Z l=i->front();forced.push_back(l);c=restrictCNF(c,l,w);}if(auto i=cache.find(c);i!=cache.end()){++w.hits;if(!i->second)return {};forced.insert(forced.end(),i->second->begin(),i->second->end());w.lift+=i->second->size();return forced;}++w.states;Answer ans;Z l=c.front().front();for(Z b:{l,Z(-l)}){auto a=rec(restrictCNF(c,b,w));if(a){a->insert(a->begin(),b);ans=std::move(a);break;}++w.failed;}size_t p=payload(c,ans);w.discovery+=p;if(cache.size()<cap&&p<=budget-w.bytes){cache.emplace(c,ans);w.bytes+=p;w.peak=std::max(w.peak,cache.size());}else ++w.failed;if(!ans)return {};forced.insert(forced.end(),ans->begin(),ans->end());return forced;}
 Answer solve(const CNF&source){auto a=rec(canonical(source,w));if(!a)return {};std::map<Z,bool> env;for(auto&l:*a){Z v=abs(l);auto [i,newkey]=env.emplace(v,l>0);need(newkey||i->second==(l>0),"inconsistent lift");++w.lift;}for(auto&r:source){bool sat=false;for(auto&l:r){++w.audit;Z v=abs(l);auto i=env.find(v);if((i!=env.end()&&i->second)==(l>0))sat=true;}need(sat,"source witness");}return a;}
};

} // namespace dashi::native::math_tier
