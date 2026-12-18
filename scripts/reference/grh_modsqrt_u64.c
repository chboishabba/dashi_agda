/* DASHI research reference: prime-input Tonelli-Shanks, not a primality test.
 * Compile: cc -std=c11 -O2 -Wall -Wextra -Werror -DDASHI_TEST grh_modsqrt_u64.c -o test
 * Requires unsigned __int128. All modular products, including final verification, counted.
 * GRH/LLS is used only to guarantee the bounded nonresidue search succeeds.
 */
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <inttypes.h>
#include <assert.h>

typedef enum { ROOT, NONSQUARE, EXHAUSTED, INVALID } status;
typedef struct { uint64_t root, products, probes, rounds; } receipt;
static unsigned bits(uint64_t n) { unsigned b=0; while(n){++b;n>>=1;} return b; }
static uint64_t mul(uint64_t a,uint64_t b,uint64_t p,receipt *r){++r->products;return (uint64_t)(((__uint128_t)a*b)%p);}
static uint64_t power(uint64_t a,uint64_t n,uint64_t p,receipt *r){uint64_t v=1;while(n){if(n&1)v=mul(v,a,p,r);n>>=1;if(n)a=mul(a,a,p,r);}return v;}
static status finish(uint64_t v,uint64_t a,uint64_t p,receipt *r){if(mul(v,v,p,r)!=a)return INVALID;r->root=v;return ROOT;}
/* Precondition: p is a certified prime. Cap is a public search budget. */
status dashi_modsqrt(uint64_t p,uint64_t a,uint64_t cap,receipt *r){
    *r=(receipt){0}; if(p<2)return INVALID; a%=p;
    if(p==2||a==0)return finish(a,a,p,r);
    if(!(p&1))return INVALID;
    uint64_t e=power(a,p/2,p,r); if(e!=1)return e==p-1?NONSQUARE:INVALID;
    uint64_t d=p-1; unsigned m=0;while(!(d&1)){d>>=1;++m;}
    uint64_t t=power(a,d,p,r),v=power(a,(d+1)/2,p,r);
    if(t==1)return finish(v,a,p,r);
    unsigned b=bits(p); uint64_t limit=(uint64_t)b*b;
    if(cap<limit)limit=cap;
    if(p-1<limit)limit=p-1;
    uint64_t z=0;
    for(uint64_t n=2;n<=limit;++n){++r->probes;if(power(n,p/2,p,r)==p-1){z=n;break;}}
    if(!z)return EXHAUSTED;
    uint64_t c=power(z,d,p,r);
    while(t!=1){
        uint64_t u=t; unsigned i=0;
        while(u!=1 && i<m){u=mul(u,u,p,r);++i;}
        if(i==0||i>=m)return INVALID;
        uint64_t w=c;for(unsigned j=0;j<m-i-1;++j)w=mul(w,w,p,r);
        c=mul(w,w,p,r);v=mul(v,w,p,r);t=mul(t,c,p,r);m=i;++r->rounds;
    }
    return finish(v,a,p,r);
}
#ifdef DASHI_TEST
static bool trial_prime(uint64_t p){if(p<2)return false;for(uint64_t d=2;d<=p/d;++d)if(p%d==0)return false;return true;}
static void clock_check(uint64_t p,receipt r){uint64_t b=bits(p);assert(r.probes<=b*b);assert(r.rounds<=b);assert(r.products<=2*b*(b*b+4)+2*b*b+3*b+1);}
int main(void){
    uint64_t cases=0,roots=0,rejects=0;receipt r;
    for(uint64_t p=2;p<=521;++p){if(!trial_prime(p))continue;bool sq[522]={0};for(uint64_t a=0;a<p;++a)sq[a*a%p]=true;
        for(uint64_t a=0;a<p;++a){status st=dashi_modsqrt(p,a,UINT64_MAX,&r);assert(st==(sq[a]?ROOT:NONSQUARE));if(st==ROOT){assert(r.root*r.root%p==a);++roots;}else ++rejects;clock_check(p,r);++cases;}}
    assert(dashi_modsqrt(17,4,0,&r)==EXHAUSTED);assert(dashi_modsqrt(0,1,0,&r)==INVALID);assert(dashi_modsqrt(4,1,0,&r)==INVALID);
    const uint64_t ps[]={UINT64_C(2305843009213693951),UINT64_C(18446744073709551557)};
    for(unsigned j=0;j<2;++j){uint64_t p=ps[j];for(uint64_t i=1;i<=64;++i){uint64_t y=p-i,a=(uint64_t)(((__uint128_t)y*y)%p);assert(dashi_modsqrt(p,a,UINT64_MAX,&r)==ROOT);assert(((__uint128_t)r.root*r.root)%p==a);clock_check(p,r);}}
    printf("PASS exhaustive=%"PRIu64" roots=%"PRIu64" nonsquares=%"PRIu64" wide=128 controls=3\n",cases,roots,rejects);return 0;
}
#endif
