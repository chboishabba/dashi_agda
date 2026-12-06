/* Research reference. Include the existing prime-input root implementation.
 * Conditional success is never labelled a certified prime. */
#include "grh_modsqrt_u64.c"

typedef enum { NOT_PRIME, CONDITIONAL_PASS, INCOMPLETE } miller_status;
typedef struct { uint64_t witness, products, probes, limit; } miller_receipt;
static bool strong_pass(uint64_t n,uint64_t a,uint64_t d,unsigned s,receipt *r){
    uint64_t x=power(a,d,n,r);
    if(x==1||x==n-1)return true;
    for(unsigned j=1;j<s;++j){x=mul(x,x,n,r);if(x==n-1)return true;if(x==1)return false;}
    return false;
}
miller_status dashi_miller(uint64_t n,uint64_t cap,miller_receipt *out){
    *out=(miller_receipt){0};
    if(n<2)return NOT_PRIME;
    if(n==2)return CONDITIONAL_PASS;
    if(!(n&1)){out->witness=2;return NOT_PRIME;}
    uint64_t b=bits(n),limit=2*b*b;
    if(limit>n-1)limit=n-1;
    out->limit=limit;
    uint64_t d=n-1;unsigned s=0;while(!(d&1)){d>>=1;++s;}
    receipt r={0};
    for(uint64_t a=2;a<=limit && a<=cap;++a){
        ++out->probes;
        if(!strong_pass(n,a,d,s,&r)){out->witness=a;out->products=r.products;return NOT_PRIME;}
    }
    out->products=r.products;
    return cap>=limit?CONDITIONAL_PASS:INCOMPLETE;
}
typedef enum { FIELD_REJECTED, FIELD_INCOMPLETE, ROOT_CONDITIONAL, NONSQUARE_CONDITIONAL, ROOT_INCOMPLETE, ROOT_INVALID } field_status;
field_status dashi_miller_root(uint64_t n,uint64_t a,uint64_t prime_cap,uint64_t root_cap,miller_receipt *m,receipt *r){
    *r=(receipt){0};
    miller_status v=dashi_miller(n,prime_cap,m);
    if(v==NOT_PRIME)return FIELD_REJECTED;
    if(v==INCOMPLETE)return FIELD_INCOMPLETE;
    switch(dashi_modsqrt(n,a,root_cap,r)){
        case ROOT:return ROOT_CONDITIONAL;
        case NONSQUARE:return NONSQUARE_CONDITIONAL;
        case EXHAUSTED:return ROOT_INCOMPLETE;
        default:return ROOT_INVALID;
    }
}
#ifdef DASHI_MILLER_TEST
#define N 100000
static bool sieve[N+1];
static void check_clock(uint64_t n,miller_receipt r){uint64_t b=bits(n);assert(r.probes<=2*b*b);assert(r.products<=6*b*b*b);}
int main(void){
    for(unsigned i=2;i<=N;++i)if(!sieve[i]&&i<=N/i)for(unsigned j=i*i;j<=N;j+=i)sieve[j]=true;
    uint64_t np=0,nc=0,rootcases=0; miller_receipt m; receipt r;
    for(uint64_t n=0;n<=N;++n){
        bool prime=n>=2&&!sieve[n];miller_status st=dashi_miller(n,UINT64_MAX,&m);
        assert(st==(prime?CONDITIONAL_PASS:NOT_PRIME));check_clock(n,m);
        if(prime)++np;else ++nc;
        if(n<=521 && prime){bool sq[522]={0};for(uint64_t y=0;y<n;++y)sq[y*y%n]=true;
            for(uint64_t a=0;a<n;++a){field_status f=dashi_miller_root(n,a,UINT64_MAX,UINT64_MAX,&m,&r);
                assert(f==(sq[a]?ROOT_CONDITIONAL:NONSQUARE_CONDITIONAL));
                if(f==ROOT_CONDITIONAL)assert(r.root*r.root%n==a);
                ++rootcases;}}
    }
    uint64_t composites[]={341,561,1105,1729,2047,1373653,3215031751ULL,341550071728321ULL,3825123056546413051ULL,UINT64_MAX};
    for(unsigned i=0;i<sizeof composites/sizeof *composites;++i){assert(dashi_miller(composites[i],UINT64_MAX,&m)==NOT_PRIME);assert(m.witness>=2);check_clock(composites[i],m);}
    uint64_t primes[]={2305843009213693951ULL,18446744073709551557ULL};
    for(unsigned i=0;i<2;++i){uint64_t p=primes[i],y=p-31,a=(uint64_t)(((__uint128_t)y*y)%p);assert(dashi_miller_root(p,a,UINT64_MAX,UINT64_MAX,&m,&r)==ROOT_CONDITIONAL);assert(((__uint128_t)r.root*r.root)%p==a);check_clock(p,m);}
    assert(dashi_miller_root(17,4,1,UINT64_MAX,&m,&r)==FIELD_INCOMPLETE && r.products==0);
    assert(dashi_miller_root(17,4,UINT64_MAX,0,&m,&r)==ROOT_INCOMPLETE);
    assert(dashi_miller_root(341,4,UINT64_MAX,UINT64_MAX,&m,&r)==FIELD_REJECTED && r.products==0);
    printf("PASS primes=%"PRIu64" nonprimes=%"PRIu64" rootscope=%"PRIu64" hard_composites=10 wide=2 controls=3\n",np,nc,rootcases);
}
#endif
