/* Johl Brown / DASHI. Independent planner oracle and root scope controls. */
#include "grh_fourier_joint_plan.h"
#include <assert.h>
#include <stdio.h>
#include <inttypes.h>
static uint64_t oracle_ct(unsigned n,uint64_t *memo){if(n<2)return 0;if(memo[n])return memo[n];uint64_t c=(uint64_t)n*(2*n-1);for(unsigned a=2;a<n;++a)if(n%a==0){unsigned b=n/a;uint64_t v=b*oracle_ct(a,memo)+a*oracle_ct(b,memo)+n;if(v<c)c=v;}return memo[n]=c;}
static uint64_t check_row(const jp_plan *p,unsigned n,uint64_t *memo,unsigned *rader,unsigned *blue){if(n<2)return 0;jp_row r=p->rows[n];uint64_t c;
 if(r.kind==JP_DIRECT)c=(uint64_t)n*(2*n-1);
 else if(r.kind==JP_CT){assert(r.split>1&&r.split<n&&n%r.split==0);unsigned a=r.split,b=n/a;c=b*check_row(p,a,memo,rader,blue)+a*check_row(p,b,memo,rader,blue)+(jp_gcd(a,b)==1?0:n);}
 else{unsigned req,m;assert(jp_requirement(n,r.kind,&req,&m)&&p->order%req==0);c=3*oracle_ct(m,memo)+2*m+(r.kind==JP_RADER?2*(n-1):2*n);if(r.kind==JP_RADER)++*rader;else ++*blue;}
 assert(c==r.cost);return c;}
int main(void){uint64_t ct[JP_M+1],memo[JP_M+1]={0};jp_ct_cost(ct);for(unsigned n=1;n<=JP_M;++n)assert(ct[n]==oracle_ct(n,memo));
 const unsigned shapes[][4]={{0},{2,16},{2,243},{42},{120},{514},{1018},{1024},{2046},{2,1024},{2,3,5,7},{4096},{1000},{2049},{127},{257},{509},{997},{2018},{2,121}};
 const unsigned lengths[]={0,2,2,1,1,1,1,1,1,2,4,1,1,1,1,1,1,1,1,2};unsigned selected=0,rader=0,blue=0;uint64_t old=0,new=0;
 for(unsigned i=0;i<sizeof lengths/sizeof *lengths;++i){jp_plan a,b,c;unsigned n=1,L=1;for(unsigned j=0;j<lengths[i];++j){n*=shapes[i][j];assert(jp_lcm(L,shapes[i][j],JP_L,&L));}
  assert(jp_choose(shapes[i],lengths[i],JP_L,false,&a)&&jp_choose(shapes[i],lengths[i],JP_L,true,&b)&&jp_choose(shapes[i],lengths[i],L,true,&c));assert(a.order==L&&b.order%L==0&&c.order==L&&c.score==a.score&&b.score<=a.score);
  uint64_t sum=0,base=0;for(unsigned j=0;j<lengths[i];++j){unsigned k=shapes[i][j];sum+=(n/k)*check_row(&b,k,memo,&rader,&blue);base+=(n/k)*ct[k];}assert(sum==b.score&&a.score<=base);old+=base;new+=sum;selected+=b.score<a.score;
  printf("shape=%u base=%u joint=%u CT=%"PRIu64" selected=%"PRIu64"\n",i,L,b.order,base,sum);
 }
 jp_plan bad;unsigned zero=0,huge=4097,two[]={64,128};assert(!jp_choose(&zero,1,JP_L,true,&bad)&&!jp_choose(&huge,1,JP_L,true,&bad)&&!jp_choose(two,2,JP_L,true,&bad)&&!jp_choose(two,1,32,true,&bad));
 assert(selected&&rader&&blue&&new<old);printf("PASS ct_costs=%u shapes=%zu expanded=%u rader_nodes=%u bluestein_nodes=%u baseline=%"PRIu64" planned=%"PRIu64" refusals=4\n",JP_M,sizeof lengths/sizeof *lengths,selected,rader,blue,old,new);
}
