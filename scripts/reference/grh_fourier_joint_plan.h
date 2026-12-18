/* Johl Brown / DASHI. Costed common-root planning for original cyclic axes.
 * Classical CT/Rader/Bluestein; no field authority is created here. */
#ifndef DASHI_FOURIER_JOINT_PLAN_H
#define DASHI_FOURIER_JOINT_PLAN_H
#include <stdbool.h>
#include <stdint.h>
#include <string.h>
#define JP_N 4096u
#define JP_M 8192u
#define JP_L (1u<<26)
enum jp_kind {JP_DIRECT,JP_CT,JP_RADER,JP_BLUESTEIN};
typedef struct {uint64_t cost;unsigned split;enum jp_kind kind;} jp_row;
typedef struct {unsigned order;uint64_t score;jp_row rows[JP_N+1];} jp_plan;
static unsigned jp_gcd(unsigned a,unsigned b){while(b){unsigned t=a%b;a=b;b=t;}return a;}
static bool jp_prime(unsigned n){if(n<2)return false;for(unsigned d=2;d<=n/d;++d)if(n%d==0)return false;return true;}
static bool jp_lcm(unsigned a,unsigned b,unsigned cap,unsigned *out){if(!a||!b)return false;uint64_t x=(uint64_t)(a/jp_gcd(a,b))*b;if(x>cap)return false;*out=(unsigned)x;return true;}
static bool jp_requirement(unsigned n,enum jp_kind k,unsigned *order,unsigned *m){
 if(n<2||n>JP_N)return false;
 unsigned h;if(k==JP_RADER&&jp_prime(n)){h=n;*m=n-1;}else if(k==JP_BLUESTEIN){h=2*n;*m=1;while(*m<2*n-1)*m*=2;}else return false;
 return jp_lcm(h,*m,JP_L,order);
}
/* Exact CT arithmetic count, including all twiddle products. */
static void jp_ct_cost(uint64_t c[JP_M+1]){
 c[0]=c[1]=0;for(unsigned n=2;n<=JP_M;++n){c[n]=(uint64_t)n*(2*n-1);
  for(unsigned a=2;a<=n/a;++a)if(n%a==0){unsigned b=n/a;uint64_t v=b*c[a]+a*c[b]+n;if(v<c[n])c[n]=v;}}
}
/* Coprime factor splits use Good–Thomas, with no twiddle products.
 * The convolution kernel cost stays pure CT, matching row_ct. */
/* Cost per invocation, conservatively charges one kernel FFT per convolution
 * invocation even though a resident execution can reuse it. Inverse row
 * normalization is outside this score. Raw inverse convolution costs match
 * forward (the sign only changes constants). */
static void jp_build(unsigned base,unsigned order,const uint64_t *ct,jp_plan *p){
 memset(p,0,sizeof *p);p->order=order;
 for(unsigned n=2;n<=base;++n)if(base%n==0){jp_row r={(uint64_t)n*(2*n-1),0,JP_DIRECT};
  for(unsigned a=2;a<=n/a;++a)if(n%a==0){unsigned b=n/a;uint64_t v=b*p->rows[a].cost+a*p->rows[b].cost+(jp_gcd(a,b)==1?0:n);if(v<r.cost)r=(jp_row){v,a,JP_CT};}
  for(enum jp_kind k=JP_RADER;k<=JP_BLUESTEIN;k=(enum jp_kind)(k+1)){unsigned req,m;if(!jp_requirement(n,k,&req,&m)||order%req)continue;
   uint64_t v=3*ct[m]+2*m+(k==JP_RADER?2*(n-1):2*n);if(v<r.cost)r=(jp_row){v,0,k};}
  p->rows[n]=r;}
}
static uint64_t jp_score(const jp_plan *p,const unsigned *axes,unsigned na,unsigned size){uint64_t s=0;for(unsigned i=0;i<na;++i)s+=(size/axes[i])*p->rows[axes[i]].cost;return s;}
/* Deterministic monotone greedy root extension. Re-solve all divisor rows
 * after each admissible extension. Not global joint-order optimization.
 * A strict improvement is required; bounded order and <=32 extensions. */
static bool jp_choose(const unsigned *axes,unsigned na,unsigned cap,bool expand,jp_plan *out){
 if(!out||(!axes&&na)||na>16||!cap||cap>JP_L)return false;
 unsigned base=1,size=1;for(unsigned i=0;i<na;++i){unsigned n=axes[i];if(!n||n>JP_N||size>JP_N/n||!jp_lcm(base,n,cap,&base))return false;size*=n;}
 uint64_t ct[JP_M+1];jp_ct_cost(ct);jp_plan current,candidate,best;jp_build(base,base,ct,&current);current.score=jp_score(&current,axes,na,size);
 if(expand)for(unsigned pass=0;pass<32;++pass){best=current;
  for(unsigned n=2;n<=base;++n)if(base%n==0)for(enum jp_kind k=JP_RADER;k<=JP_BLUESTEIN;k=(enum jp_kind)(k+1)){
   unsigned req,m,order;if(!jp_requirement(n,k,&req,&m)||!jp_lcm(current.order,req,cap,&order)||order==current.order)continue;
   jp_build(base,order,ct,&candidate);candidate.score=jp_score(&candidate,axes,na,size);
   if(candidate.score<best.score||(candidate.score==best.score&&candidate.score<current.score&&candidate.order<best.order))best=candidate;
  }
  if(best.score>=current.score)break;
  current=best;
 }
 *out=current;return true;
}
#endif
