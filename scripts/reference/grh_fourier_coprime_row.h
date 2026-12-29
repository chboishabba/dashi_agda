/* Johl Brown / DASHI. Exact Good–Thomas row with canonical child roots.
 * Classical CRT factorization, no new field admission. */
#ifndef DASHI_FOURIER_COPRIME_ROW_H
#define DASHI_FOURIER_COPRIME_ROW_H
#include "grh_fourier_joint_plan.h"
typedef bool (*jp_child_row)(void *,const uint64_t *,uint64_t *,unsigned,bool);
/* Child callback uses the canonical root z^(L/len), with the same direction
 * as the parent. The output is published only on successful completion. */
static bool jp_coprime_row(void *ctx,jp_child_row child,const uint64_t *x,uint64_t *out,unsigned n,unsigned a,bool inv){
 if(!child||!x||!out||n>JP_N||a<2||a>=n||n%a)return false;
 unsigned b=n/a;if(jp_gcd(a,b)!=1)return false;
 unsigned ea=b,eb=a;while(ea%a!=1)ea+=b;while(eb%b!=1)eb+=a;
 unsigned room=a>b?a:b;uint64_t rows[n],in[room],v[room],result[n];
 for(unsigned i=0;i<a;++i){
  for(unsigned j=0;j<b;++j)in[j]=x[((uint64_t)i*ea+(uint64_t)j*eb)%n];
  if(!child(ctx,in,rows+i*b,b,inv))return false;
 }
 for(unsigned t=0;t<b;++t){
  unsigned t0=(unsigned)((uint64_t)t*(eb/a)%b);
  for(unsigned i=0;i<a;++i)in[i]=rows[i*b+t0];
  if(!child(ctx,in,v,a,inv))return false;
  for(unsigned r=0;r<a;++r){unsigned k=(unsigned)(((uint64_t)r*ea+(uint64_t)t*eb)%n);result[k]=v[(uint64_t)r*(ea/b)%a];}
 }
 memcpy(out,result,n*sizeof *out);return true;
}
#endif
