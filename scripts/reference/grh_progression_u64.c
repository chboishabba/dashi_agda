/* DASHI / Johl Brown: public progression acquisition and replay.
 * Reuses existing Miller/roots kernels. Sinclair (2011) seven-base
 * finite-range authority, Forisek/Jancina (2015), CEUR 1326 pp. 19-29.
 * GMP replay independently evaluates witnesses; not a kernel proof of
 * the finite-range theorem. No GRH dependency in this uint64_t lane.
 * Build: cc -std=c11 -O2 -Wall -Wextra -Werror -DDASHI_PROGRESSION_TEST grh_progression_u64.c -lgmp
 */
#include "grh_miller_u64.c"
#include <gmp.h>
#include <limits.h>
#include <stddef.h>
_Static_assert(ULONG_MAX >= UINT64_MAX, "64-bit unsigned long required for GMP replay");
static const uint64_t bases64[]={2,325,9375,28178,450775,9780504,1795265022};
typedef enum { P64_SMALL_REJECT, P64_FACTOR, P64_STRONG_REJECT, P64_PRIME } p64_kind;
typedef struct { uint64_t n,witness; p64_kind kind; } p64_receipt;
static void split64(uint64_t n,uint64_t *d,unsigned *s){*d=n-1;*s=0;while(!(*d&1)){*d>>=1;++*s;}}
p64_receipt dashi_prime64(uint64_t n,uint64_t *products){
    receipt r={0};*products=0;
    if(n<2)return (p64_receipt){n,0,P64_SMALL_REJECT};
    if(n==2)return (p64_receipt){n,0,P64_PRIME};
    if(!(n&1))return (p64_receipt){n,2,P64_FACTOR};
    uint64_t d;unsigned s;split64(n,&d,&s);
    for(size_t i=0;i<sizeof bases64/sizeof *bases64;++i){
        uint64_t a=bases64[i]%n;if(!a)continue;
        if(!strong_pass(n,a,d,s,&r)){*products=r.products;return (p64_receipt){n,a,P64_STRONG_REJECT};}
    }
    *products=r.products;return (p64_receipt){n,0,P64_PRIME};
}
/* Independent GMP modular-power replay, not the producer's strong_pass. */
static bool gmp_strong(uint64_t n,uint64_t a){
    mpz_t N,A,D,X,M;mpz_inits(N,A,D,X,M,NULL);
    mpz_set_ui(N,n);mpz_set_ui(A,a);mpz_sub_ui(M,N,1);
    unsigned long s=mpz_scan1(M,0);mpz_fdiv_q_2exp(D,M,s);
    mpz_powm(X,A,D,N);
    bool pass=mpz_cmp_ui(X,1)==0||mpz_cmp(X,M)==0;
    for(unsigned long j=1;!pass&&j<s;++j){mpz_mul(X,X,X);mpz_mod(X,X,N);pass=mpz_cmp(X,M)==0;}
    mpz_clears(N,A,D,X,M,NULL);return pass;
}
bool dashi_verify_prime64(p64_receipt r){
    uint64_t n=r.n,a=r.witness;
    switch(r.kind){
        case P64_SMALL_REJECT:return n<2&&a==0;
        case P64_FACTOR:return a>1&&a<n&&n%a==0;
        case P64_STRONG_REJECT:return n>2&&(n&1)&&a>1&&a<n&&!gmp_strong(n,a);
        case P64_PRIME:
            if(a||n<2)return false;
            if(n==2)return true;
            if(!(n&1))return false;
            for(size_t i=0;i<sizeof bases64/sizeof *bases64;++i){uint64_t b=bases64[i]%n;if(b&&!gmp_strong(n,b))return false;}
            return true;
        default:return false;
    }
}
typedef struct {uint64_t q,a,lo,hi;} progression_query;
/* Zero cursor is exhaustion only; live candidates are >=2. */
typedef struct {progression_query query;uint64_t next,checked,count;} progression_state;
typedef struct {progression_query query;uint64_t start,next;size_t len;} progression_page;
static bool same_query(progression_query a,progression_query b){return a.q==b.q&&a.a==b.a&&a.lo==b.lo&&a.hi==b.hi;}
static uint64_t first64(progression_query q){
    if(q.lo==q.hi)return 0;
    uint64_t s=q.lo+1;if(s<2)s=2;if(s>q.hi)return 0;
    uint64_t r=s%q.q,delta=q.a>=r?q.a-r:q.q-(r-q.a);
    return delta>q.hi-s?0:s+delta;
}
static uint64_t next64(progression_query q,uint64_t n){return q.q>q.hi-n?0:n+q.q;}
bool dashi_progression_begin(progression_query q,progression_state *s){
    if(!q.q||q.lo>q.hi)return false;
    q.a%=q.q;*s=(progression_state){q,first64(q),0,0};return true;
}
/* Caller owns array of cap records. This is a candidate budget, not time. */
progression_page dashi_progression_page(const progression_state *s,p64_receipt *out,size_t cap){
    progression_page p={s->query,s->next,s->next,0};
    while(p.next&&p.len<cap){uint64_t products;out[p.len++]=dashi_prime64(p.next,&products);p.next=next64(p.query,p.next);}
    return p;
}
/* State must originate at begin and advance ONLY via successful replay.
 * Never deserialize an untrusted state as established coverage. Atomic
 * rejection: no changes even if a later record or end cursor is invalid. */
bool dashi_progression_verify(progression_state *s,progression_page p,const p64_receipt *r,size_t capacity){
    if(!same_query(s->query,p.query)||p.start!=s->next||p.len>capacity||(p.len&&!r))return false;
    progression_state v=*s;
    for(size_t i=0;i<p.len;++i){
        if(!v.next||r[i].n!=v.next||!dashi_verify_prime64(r[i]))return false;
        if(v.checked==UINT64_MAX)return false;
        ++v.checked;if(r[i].kind==P64_PRIME)++v.count;
        v.next=next64(v.query,v.next);
    }
    if(v.next!=p.next)return false;
    *s=v;return true;
}
bool dashi_progression_count(const progression_state *s,uint64_t *count){if(s->next)return false;*count=s->count;return true;}
bool dashi_progression_exists(progression_query q,p64_receipt r){return q.q&&q.lo<r.n&&r.n<=q.hi&&r.n%q.q==q.a%q.q&&r.kind==P64_PRIME&&dashi_verify_prime64(r);}

#ifdef DASHI_PROGRESSION_TEST
#define LIMIT 200000
static bool composite[LIMIT+1];
static bool oracle(uint64_t n){return n>=2&&!composite[n];}
static bool state_eq(progression_state a,progression_state b){return same_query(a.query,b.query)&&a.next==b.next&&a.checked==b.checked&&a.count==b.count;}
int main(void){
    for(unsigned i=2;i<=LIMIT/i;++i)if(!composite[i])for(unsigned j=i*i;j<=LIMIT;j+=i)composite[j]=true;
    uint64_t products,total_products=0,primes=0;
    for(uint64_t n=0;n<=LIMIT;++n){p64_receipt r=dashi_prime64(n,&products);assert(dashi_verify_prime64(r));assert((r.kind==P64_PRIME)==oracle(n));total_products+=products;primes+=r.kind==P64_PRIME;}
    const uint64_t wide[]={341,561,1105,1729,2047,1373653,3215031751ULL,341550071728321ULL,3825123056546413051ULL,UINT64_MAX,2305843009213693951ULL,18446744073709551557ULL};
    for(size_t i=0;i<sizeof wide/sizeof *wide;++i){p64_receipt r=dashi_prime64(wide[i],&products);assert(dashi_verify_prime64(r));assert((r.kind==P64_PRIME)==(i>=10));}
    uint64_t intervals=0,pages=0,decisions=0,baseline=0,mutations=0;
    const uint64_t ranges[][2]={{0,128},{19,97},{97,97},{99,101}};
    p64_receipt buf[7];
    for(uint64_t q=1;q<=64;++q)for(uint64_t a=0;a<q;++a)for(size_t j=0;j<4;++j){
        progression_query query={q,a,ranges[j][0],ranges[j][1]};progression_state s;assert(dashi_progression_begin(query,&s));
        uint64_t expected=0,candidates=0,count=0;
        for(uint64_t n=query.lo+1;n<=query.hi;++n)if(n>=2){++baseline;if(n%q==a){++candidates;expected+=oracle(n);}}
        assert(dashi_progression_count(&s,&count)==(s.next==0));
        while(s.next){
            progression_page p=dashi_progression_page(&s,buf,7);assert(p.len>0);
            progression_state before=s;progression_page bad=p;bad.next=p.next?0:2;
            assert(!dashi_progression_verify(&s,bad,buf,7)&&state_eq(s,before));++mutations;
            bad=p;bad.query.a^=1;assert(!dashi_progression_verify(&s,bad,buf,7)&&state_eq(s,before));++mutations;
            p64_receipt saved=buf[0];buf[0].n^=1;assert(!dashi_progression_verify(&s,p,buf,7)&&state_eq(s,before));buf[0]=saved;++mutations;
            buf[0].kind=P64_FACTOR;buf[0].witness=1;assert(!dashi_progression_verify(&s,p,buf,7)&&state_eq(s,before));buf[0]=saved;++mutations;
            for(size_t k=0;k<p.len;++k)assert(dashi_progression_exists(query,buf[k])==oracle(buf[k].n));
            assert(dashi_progression_verify(&s,p,buf,7));++pages;
            assert(!dashi_progression_verify(&s,p,buf,7));++mutations;
        }
        assert(dashi_progression_count(&s,&count)&&count==expected&&s.checked==candidates);decisions+=s.checked;++intervals;
    }
    progression_state s;assert(!dashi_progression_begin((progression_query){0,0,0,1},&s));
    assert(!dashi_progression_begin((progression_query){1,0,2,1},&s));
    assert(dashi_progression_begin((progression_query){8,1,0,9},&s));progression_page p=dashi_progression_page(&s,buf,0);assert(p.len==0&&p.next==9&&dashi_progression_verify(&s,p,buf,0));
    p=dashi_progression_page(&s,buf,7);assert(dashi_progression_verify(&s,p,buf,7)&&s.count==0&&s.checked==1&&!s.next);
    assert(dashi_progression_begin((progression_query){2,0,UINT64_MAX-2,UINT64_MAX},&s));p=dashi_progression_page(&s,buf,7);assert(dashi_progression_verify(&s,p,buf,7)&&s.checked==1&&!s.next);
    assert(dashi_progression_begin((progression_query){UINT64_MAX,UINT64_MAX-1,0,9},&s)&&!s.next);
    assert(!dashi_verify_prime64((p64_receipt){341,0,P64_PRIME}));assert(!dashi_verify_prime64((p64_receipt){17,2,P64_STRONG_REJECT}));
    printf("PASS sieve=%u primes=%"PRIu64" products=%"PRIu64" wide=12 intervals=%"PRIu64" pages=%"PRIu64" decisions=%"PRIu64" baseline=%"PRIu64" rejected_mutations=%"PRIu64" edge_controls=8\n",LIMIT+1,primes,total_products,intervals,pages,decisions,baseline,mutations);
}
#endif
