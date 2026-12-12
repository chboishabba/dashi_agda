/* Johl Brown / DASHI. Exact CRT lowering and planner cost controls. */
#include "grh_fourier_coprime_row.h"
#include <assert.h>
#include <stdio.h>
#include <inttypes.h>
static uint64_t mul(uint64_t x,uint64_t y,uint64_t p){return (uint64_t)((__uint128_t)x*y%p);}
static uint64_t powm(uint64_t x,uint64_t n,uint64_t p){uint64_t r=1;for(;n;n>>=1,x=mul(x,x,p))if(n&1)r=mul(r,x,p);return r;}
typedef struct{uint64_t p,z,cost;unsigned L,calls,fail;} fixture;
static bool direct(void *ctx,const uint64_t *x,uint64_t *out,unsigned n,bool inv){fixture *f=ctx;++f->calls;if(f->fail&&f->calls==f->fail)return false;assert(f->L%n==0);unsigned step=f->L/n;if(inv)step=f->L-step;
 for(unsigned k=0;k<n;++k){uint64_t s=0;for(unsigned j=0;j<n;++j){s=(s+mul(x[j],powm(f->z,(uint64_t)step*j*k,f->p),f->p))%f->p;}out[k]=s;}
 f->cost+=(uint64_t)n*(2*n-1);return true;}
static uint64_t oracle(unsigned n,const uint64_t *ct,unsigned J,bool crt,uint64_t *memo){if(n<2)return 0;if(memo[n])return memo[n];uint64_t v=(uint64_t)n*(2*n-1);
 for(unsigned a=2;a<n;++a)if(n%a==0){unsigned b=n/a;uint64_t w=b*oracle(a,ct,J,crt,memo)+a*oracle(b,ct,J,crt,memo)+(crt&&jp_gcd(a,b)==1?0:n);if(w<v)v=w;}
 for(enum jp_kind k=JP_RADER;k<=JP_BLUESTEIN;k=(enum jp_kind)(k+1)){unsigned req,m;if(jp_requirement(n,k,&req,&m)&&J%req==0){uint64_t w=3*ct[m]+2*m+(k==JP_RADER?2*(n-1):2*n);if(w<v)v=w;}}
 return memo[n]=v;}
int main(void){unsigned pairs=0,controls=0;uint64_t coefficients=0,old=0,new=0;unsigned roots=0;uint64_t ct[JP_M+1];jp_ct_cost(ct);
 for(unsigned n=2;n<=240;++n){uint64_t p=n+1;while(!jp_prime((unsigned)p))p+=n;uint64_t z=1;
  for(uint64_t a=2;a<p;++a){z=powm(a,(p-1)/n,p);bool ok=powm(z,n,p)==1;for(unsigned r=2;r<=n;++r)if(n%r==0&&jp_prime(r)&&powm(z,n/r,p)==1)ok=false;if(ok)break;z=1;}assert(z!=1);++roots;
  uint64_t x[240],y[240],v[240];for(unsigned j=0;j<n;++j)x[j]=(17ull*j*j+3*j+11)%p;
  for(unsigned a=2;a<n;++a)if(n%a==0&&jp_gcd(a,n/a)==1){++pairs;for(unsigned inv=0;inv<2;++inv){fixture f={p,z,0,n,0,0};assert(jp_coprime_row(&f,direct,x,y,n,a,inv));unsigned b=n/a;assert(f.calls==a+b&&f.cost==(uint64_t)a*b*(2*b-1)+(uint64_t)b*a*(2*a-1));assert(direct(&f,x,v,n,inv));assert(!memcmp(y,v,n*sizeof *v));coefficients+=n;
   f.calls=0;f.fail=a+1;for(unsigned j=0;j<n;++j)y[j]=UINT64_MAX;assert(!jp_coprime_row(&f,direct,x,y,n,a,inv));for(unsigned j=0;j<n;++j)assert(y[j]==UINT64_MAX);++controls;
  }}
 }
 unsigned lengths[]={6,30,42,120,514,1018,1542,2046,2026,4072,4096};
 for(unsigned i=0;i<sizeof lengths/sizeof *lengths;++i){unsigned n=lengths[i];jp_plan p;assert(jp_choose(&n,1,JP_L,true,&p));uint64_t m[JP_N+1]={0},b[JP_N+1]={0};assert(p.score==oracle(n,ct,p.order,true,m));uint64_t previous=oracle(n,ct,p.order,false,b);assert(p.score<=previous);old+=previous;new+=p.score;printf("n=%u joint=%u previous=%"PRIu64" CRT=%"PRIu64"\n",n,p.order,previous,p.score);}
 jp_plan forced;unsigned n=1542;assert(jp_choose(&n,1,JP_L,true,&forced));printf("fallback fixture joint=%u\n",forced.order);assert(new<old);printf("PASS roots=%u coprime_splits=%u coefficients=%"PRIu64" refusal_controls=%u prior_model=%"PRIu64" new_model=%"PRIu64"\n",roots,pairs,coefficients,controls,old,new);
}
