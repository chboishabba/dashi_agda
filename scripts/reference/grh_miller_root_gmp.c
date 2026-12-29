/* DASHI variable-precision research reference, GMP 6.x. Not constant time.
 * Completed Miller scan is conditional on Bach; root completeness on LLS.
 * Build: cc -std=c11 -O2 -Wall -Wextra -Werror -DDASHI_TEST grh_miller_root_gmp.c -lgmp
 */
#include <gmp.h>
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <inttypes.h>
#include <assert.h>
#include <limits.h>
_Static_assert(ULONG_MAX >= UINT64_MAX, "64-bit unsigned long required");
#define MAX_BITS 65535UL

typedef enum { REJECTED, FIELD_INCOMPLETE, ROOT_CONDITIONAL, NONSQUARE_CONDITIONAL, ROOT_INCOMPLETE, INVALID } status;
typedef struct { uint64_t prime_products, root_products, bases, probes, rounds, witness; } receipt;
static void mul(mpz_t r,const mpz_t a,const mpz_t b,const mpz_t p,uint64_t *c){mpz_mul(r,a,b);mpz_mod(r,r,p);++*c;}
static void power(mpz_t r,const mpz_t a,const mpz_t e,const mpz_t p,uint64_t *c){
    mpz_t v,x;mpz_inits(v,x,NULL);mpz_set_ui(v,1);mpz_mod(x,a,p);
    size_t k=mpz_sizeinbase(e,2);
    for(size_t i=0;i<k;++i){if(mpz_tstbit(e,i))mul(v,v,x,p,c);if(i+1<k)mul(x,x,x,p,c);}
    mpz_set(r,v);mpz_clears(v,x,NULL);
}
/* a is canonical; d is odd part of p-1. */
static bool strong(const mpz_t p,const mpz_t pm,const mpz_t d,unsigned long s,unsigned long a,uint64_t *c){
    mpz_t x,z;mpz_inits(x,z,NULL);mpz_set_ui(z,a);power(x,z,d,p,c);
    bool ok=mpz_cmp_ui(x,1)==0||mpz_cmp(x,pm)==0;
    for(unsigned long i=1;!ok&&i<s;++i){mul(x,x,x,p,c);if(mpz_cmp(x,pm)==0)ok=true;else if(mpz_cmp_ui(x,1)==0)break;}
    mpz_clears(x,z,NULL);return ok;
}
status dashi_gmp_root(mpz_t root,const mpz_t p,const mpz_t input,unsigned long prime_cap,unsigned long root_cap,receipt *r){
    *r=(receipt){0};mpz_set_ui(root,0);
    if(mpz_cmp_ui(p,2)<0)return REJECTED;
    unsigned long b=mpz_sizeinbase(p,2);if(b>MAX_BITS)return FIELD_INCOMPLETE;
    if(mpz_cmp_ui(p,2)==0){mpz_mod(root,input,p);return ROOT_CONDITIONAL;}
    if(mpz_even_p(p)){r->witness=2;return REJECTED;}
    mpz_t pm,d,a,e,t,v,c,w,u,z;mpz_inits(pm,d,a,e,t,v,c,w,u,z,NULL);
    status result=INVALID;
    mpz_sub_ui(pm,p,1);unsigned long s=mpz_scan1(pm,0);mpz_fdiv_q_2exp(d,pm,s);
    unsigned long limit=2*b*b;if(mpz_cmp_ui(pm,limit)<0)limit=mpz_get_ui(pm);
    for(unsigned long n=2;n<=limit&&n<=prime_cap;++n){++r->bases;if(!strong(p,pm,d,s,n,&r->prime_products)){r->witness=n;result=REJECTED;goto done;}}
    if(prime_cap<limit){result=FIELD_INCOMPLETE;goto done;}
    mpz_mod(a,input,p);if(mpz_sgn(a)==0){result=ROOT_CONDITIONAL;goto done;}
    mpz_fdiv_q_2exp(e,pm,1);power(t,a,e,p,&r->root_products);
    if(mpz_cmp_ui(t,1)){result=mpz_cmp(t,pm)==0?NONSQUARE_CONDITIONAL:INVALID;goto done;}
    power(t,a,d,p,&r->root_products);mpz_add_ui(u,d,1);mpz_fdiv_q_2exp(u,u,1);power(v,a,u,p,&r->root_products);
    if(mpz_cmp_ui(t,1)){
        unsigned long lim=b*b;if(root_cap<lim)lim=root_cap;if(mpz_cmp_ui(pm,lim)<0)lim=mpz_get_ui(pm);
        bool found=false;
        for(unsigned long n=2;n<=lim;++n){++r->probes;mpz_set_ui(z,n);power(u,z,e,p,&r->root_products);if(mpz_cmp(u,pm)==0){found=true;break;}}
        if(!found){result=ROOT_INCOMPLETE;goto done;}
        power(c,z,d,p,&r->root_products);unsigned long m=s;
        while(mpz_cmp_ui(t,1)){
            mpz_set(u,t);unsigned long i=0;
            while(mpz_cmp_ui(u,1)&&i<m){mul(u,u,u,p,&r->root_products);++i;}
            if(!i||i>=m)goto done;
            mpz_set(w,c);for(unsigned long j=0;j<m-i-1;++j)mul(w,w,w,p,&r->root_products);
            mul(c,w,w,p,&r->root_products);mul(v,v,w,p,&r->root_products);mul(t,t,c,p,&r->root_products);m=i;++r->rounds;
        }
    }
    mul(u,v,v,p,&r->root_products);if(mpz_cmp(u,a)==0){mpz_set(root,v);result=ROOT_CONDITIONAL;}
done:
    mpz_clears(pm,d,a,e,t,v,c,w,u,z,NULL);return result;
}
#ifdef DASHI_TEST
static void clock_check(const mpz_t p,const receipt *r){uint64_t b=mpz_sizeinbase(p,2);assert(r->bases<=2*b*b);assert(r->prime_products<=6*b*b*b);assert(r->probes<=b*b);assert(r->rounds<=b);assert(r->root_products<=2*b*(b*b+4)+2*b*b+3*b+1);}
static bool prime_small(unsigned n){if(n<2)return false;for(unsigned d=2;d<=n/d;++d)if(n%d==0)return false;return true;}
int main(void){
    mpz_t p,a,v,y,u;mpz_inits(p,a,v,y,u,NULL);receipt r;unsigned field=0,small=0,wide=0;
    for(unsigned n=0;n<=10000;++n){mpz_set_ui(p,n);mpz_set_ui(a,0);status st=dashi_gmp_root(v,p,a,ULONG_MAX,ULONG_MAX,&r);assert(st==(prime_small(n)?ROOT_CONDITIONAL:REJECTED));clock_check(p,&r);++field;}
    for(unsigned n=2;n<=97;++n)if(prime_small(n)){mpz_set_ui(p,n);bool sq[98]={0};for(unsigned j=0;j<n;++j)sq[j*j%n]=true;for(unsigned j=0;j<n;++j){mpz_set_ui(a,j);status st=dashi_gmp_root(v,p,a,ULONG_MAX,ULONG_MAX,&r);assert(st==(sq[j]?ROOT_CONDITIONAL:NONSQUARE_CONDITIONAL));if(st==ROOT_CONDITIONAL){mpz_mul(u,v,v);mpz_mod(u,u,p);assert(mpz_cmp(u,a)==0);}clock_check(p,&r);++small;}}
    const char *ps[]={"18446744073709551629","618970019642690137449562111","170141183460469231731687303715884105727"};
    for(unsigned j=0;j<3;++j){assert(mpz_set_str(p,ps[j],10)==0);assert(mpz_probab_prime_p(p,32)>0);mpz_sub_ui(y,p,31);mpz_mul(a,y,y);mpz_pow_ui(u,p,3);mpz_sub(a,a,u);assert(dashi_gmp_root(v,p,a,ULONG_MAX,ULONG_MAX,&r)==ROOT_CONDITIONAL);mpz_mul(u,v,v);mpz_mod(u,u,p);mpz_mod(a,a,p);assert(mpz_cmp(u,a)==0);clock_check(p,&r);++wide;}
    mpz_set_ui(p,17);mpz_set_ui(a,4);assert(dashi_gmp_root(v,p,a,1,ULONG_MAX,&r)==FIELD_INCOMPLETE&&r.root_products==0);assert(dashi_gmp_root(v,p,a,ULONG_MAX,0,&r)==ROOT_INCOMPLETE);mpz_set_ui(p,341);assert(dashi_gmp_root(v,p,a,ULONG_MAX,ULONG_MAX,&r)==REJECTED&&r.root_products==0);
    mpz_set_ui(p,1);mpz_mul_2exp(p,p,MAX_BITS);assert(dashi_gmp_root(v,p,a,ULONG_MAX,ULONG_MAX,&r)==FIELD_INCOMPLETE&&r.root_products==0);
    printf("PASS field=%u small_roots=%u wide=%u controls=4\n",field,small,wide);mpz_clears(p,a,v,y,u,NULL);return 0;
}
#endif
