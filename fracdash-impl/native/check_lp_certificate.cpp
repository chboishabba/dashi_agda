#include "lp_certificate_exact.hpp"
#include <iostream>
using namespace dashi::native::lp_certificate;
void need(bool x){if(!x)throw std::runtime_error("check failed");}
int main(){try{size_t optimal=0,infeasible=0,unbounded=0,controls=0;auto run=[&](Source s,Kind k){Work w;auto r=produce(s,w);need(r.kind==k&&verify(s,r));return r;};
 for(int a=1;a<=8;++a)for(int b=0;b<=8;++b)for(int c=-3;c<=3;++c){Source s{{{a}},{b},{c}};auto r=run(s,Kind::optimal);Q val=c>0?Q(c*b,a):Q(0);val.canonicalize();need(dot(s.c,r.x)==val);++optimal;}
 for(int a=1;a<=9;++a)for(int b=1;b<=9;++b){Source s{{{a},{-a}},{0,-b},{1}};run(s,Kind::infeasible);++infeasible;Source u{{{-a}},{-b},{1}};run(u,Kind::unbounded);++unbounded;}
 for(int a=1;a<=4;++a)for(int b=1;b<=4;++b){Source s{{{2,1},{1,2}},{a,b},{1,1}};auto r=run(s,Kind::optimal);Q best=0;for(int i=0;i<=6*a;++i)for(int j=0;j<=6*b;++j){V x{Q(i,6),Q(j,6)};for(auto&v:x)v.canonicalize();if(feasible(s.a,s.b,x)&&dot(s.c,x)>best)best=dot(s.c,x);}need(dot(s.c,r.x)==best);++optimal;}
 Source s{{{2}},{1},{1}};auto r=run(s,Kind::optimal);need(r.x[0]==Q(1,2));r.y[0]=0;need(!verify(s,r));++controls;Work w{0};need(produce(s,w).kind==Kind::unresolved);++controls;Source e{{{}},{-1},{}};run(e,Kind::infeasible);++infeasible;run(Source{{},{},{1}},Kind::unbounded);++unbounded;run(Source{{},{},{}},Kind::optimal);++optimal;
 std::cout<<"PASS optimal="<<optimal<<" infeasible="<<infeasible<<" unbounded="<<unbounded<<" controls="<<controls<<'\n';return 0;}catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 1;}}
