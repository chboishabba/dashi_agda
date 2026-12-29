#pragma once
// Classical Fourier-Motzkin elimination and LP alternatives, exact GMP.
// Source-bound certificates; exponential worst case, explicit resource refusal.
#include <gmpxx.h>
#include <vector>
#include <optional>
#include <stdexcept>
#include <algorithm>
namespace dashi::native::lp_certificate {
using Q=mpq_class; using V=std::vector<Q>; using M=std::vector<V>;
struct Limit{};
struct Work{size_t cap=100000,rows=0;void charge(){if(rows>=cap)throw Limit{};++rows;}};
inline Q dot(const V&a,const V&b){if(a.size()!=b.size())throw std::invalid_argument("shape");Q s=0;for(size_t i=0;i<a.size();++i)s+=a[i]*b[i];return s;}
inline bool nonnegative(const V&a){return std::all_of(a.begin(),a.end(),[](const Q&x){return x>=0;});}
inline bool feasible(const M&a,const V&b,const V&x){if(a.size()!=b.size())return false;for(size_t i=0;i<a.size();++i)if(a[i].size()!=x.size()||dot(a[i],x)>b[i])return false;return true;}
struct Row{V a;Q b;V proof;};
struct Feasibility{bool yes;V point;V contradiction;};
inline Feasibility eliminate(const std::vector<Row>&rows,size_t n,Work&w){
 for(auto&r:rows){if(std::all_of(r.a.begin(),r.a.end(),[](const Q&x){return x==0;})&&r.b<0)return {false,{},r.proof};}
 if(!n)return {true,{}, {}};
 std::vector<const Row*> lo,hi;std::vector<Row> next;
 for(auto&r:rows){if(r.a.back()<0)lo.push_back(&r);else if(r.a.back()>0)hi.push_back(&r);else{w.charge();Row s=r;s.a.pop_back();next.push_back(std::move(s));}}
 for(auto*l:lo)for(auto*h:hi){w.charge();Q u=h->a.back(),v=-l->a.back();Row s{V(n-1),u*l->b+v*h->b,V(l->proof.size())};for(size_t j=0;j+1<n;++j)s.a[j]=u*l->a[j]+v*h->a[j];for(size_t j=0;j<s.proof.size();++j)s.proof[j]=u*l->proof[j]+v*h->proof[j];next.push_back(std::move(s));}
 auto z=eliminate(next,n-1,w);if(!z.yes)return z;
 std::optional<Q> lower,upper;
 for(auto&r:rows){Q t=r.b;for(size_t j=0;j+1<n;++j)t-=r.a[j]*z.point[j];Q a=r.a.back();if(a<0){Q x=t/a;if(!lower||x>*lower)lower=x;}if(a>0){Q x=t/a;if(!upper||x<*upper)upper=x;}}
 if(lower&&upper&&*lower>*upper)throw std::logic_error("projection reconstruction");
 z.point.push_back(lower?*lower:upper?*upper:Q(0));return z;
}
inline Feasibility solve(const M&a,const V&b,size_t n,Work&w){if(a.size()!=b.size())throw std::invalid_argument("rows");std::vector<Row> rs;for(size_t i=0;i<a.size();++i){if(a[i].size()!=n)throw std::invalid_argument("columns");w.charge();V proof(a.size());proof[i]=1;rs.push_back({a[i],b[i],proof});}auto r=eliminate(rs,n,w);if(r.yes){if(!feasible(a,b,r.point))throw std::logic_error("invalid point");}else{if(r.contradiction.size()!=a.size()||!nonnegative(r.contradiction)||dot(b,r.contradiction)>=0)throw std::logic_error("invalid Farkas sign");for(size_t j=0;j<n;++j){Q t=0;for(size_t i=0;i<a.size();++i)t+=r.contradiction[i]*a[i][j];if(t!=0)throw std::logic_error("invalid Farkas row");}}return r;}
struct Source{M a;V b,c;};
enum class Kind{optimal,infeasible,unbounded,unresolved};
struct Result{Kind kind;V x,y,ray;};
inline V column(const Source&s,size_t j){V r;for(auto&a:s.a)r.push_back(a[j]);return r;}
inline bool verify(const Source&s,const Result&r){size_t n=s.c.size(),m=s.b.size();if(s.a.size()!=m)return false;for(auto&a:s.a)if(a.size()!=n)return false;
 if(r.kind==Kind::infeasible){if(r.y.size()!=m||!nonnegative(r.y)||dot(s.b,r.y)>=0)return false;for(size_t j=0;j<n;++j)if(dot(column(s,j),r.y)<0)return false;return true;}
 if(r.kind==Kind::unresolved)return false;
 if(r.x.size()!=n||!nonnegative(r.x)||!feasible(s.a,s.b,r.x))return false;
 if(r.kind==Kind::unbounded)return r.ray.size()==n&&nonnegative(r.ray)&&feasible(s.a,V(m),r.ray)&&dot(s.c,r.ray)>0;
 if(r.kind!=Kind::optimal||r.y.size()!=m||!nonnegative(r.y)||dot(s.c,r.x)!=dot(s.b,r.y))return false;
 for(size_t j=0;j<n;++j)if(dot(column(s,j),r.y)<s.c[j])return false;
 return true;
}
inline void addNonnegative(M&a,V&b,size_t n){for(size_t j=0;j<n;++j){V r(n);r[j]=-1;a.push_back(r);b.push_back(0);}}
inline Result produce(const Source&s,Work&w){size_t n=s.c.size(),m=s.b.size();if(s.a.size()!=m)throw std::invalid_argument("rows");for(auto&a:s.a)if(a.size()!=n)throw std::invalid_argument("columns");try{
 M a=s.a;V b=s.b;addNonnegative(a,b,n);auto p=solve(a,b,n,w);Result r{Kind::unresolved,{},{},{}};
 if(!p.yes){r={Kind::infeasible,{},V(p.contradiction.begin(),p.contradiction.begin()+m),{}};}
 else{M joint;V bounds;for(size_t i=0;i<m;++i){V row=s.a[i];row.resize(n+m);joint.push_back(row);bounds.push_back(s.b[i]);}for(size_t j=0;j<n;++j){V row(n+m);for(size_t i=0;i<m;++i)row[n+i]=-s.a[i][j];joint.push_back(row);bounds.push_back(-s.c[j]);}V gap(n+m);for(size_t j=0;j<n;++j)gap[j]=s.c[j];for(size_t i=0;i<m;++i)gap[n+i]=-s.b[i];joint.push_back(gap);bounds.push_back(0);for(auto&v:gap)v=-v;joint.push_back(gap);bounds.push_back(0);addNonnegative(joint,bounds,n+m);auto opt=solve(joint,bounds,n+m,w);
 if(opt.yes)r={Kind::optimal,V(opt.point.begin(),opt.point.begin()+n),V(opt.point.begin()+n,opt.point.end()),{}};
 else{M ray=s.a;V rb(m);V improve=s.c;for(auto&v:improve)v=-v;ray.push_back(improve);rb.push_back(-1);addNonnegative(ray,rb,n);auto d=solve(ray,rb,n,w);if(d.yes)r={Kind::unbounded,p.point,{},d.point};}}
 if(r.kind!=Kind::unresolved&&!verify(s,r))throw std::logic_error("invalid original endpoint certificate");
 return r;
 }catch(const Limit&){return {Kind::unresolved,{},{},{}};}}
} // namespace dashi::native::lp_certificate
