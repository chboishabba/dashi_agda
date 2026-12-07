/* DASHI / Johl Brown: scoped verified prime-count reuse. Classical residue
 * folding and C3 character orthogonality. All bins count actual primes,
 * not Mangoldt weights. Includes original progression replay owner.
 * Build: cc -std=c11 -O2 -Wall -Wextra -Werror -DDASHI_HISTOGRAM_TEST grh_progression_histogram_u64.c -lgmp
 */
#include "grh_progression_u64.c"
#include <string.h>
typedef struct {progression_state coverage;size_t modulus;uint64_t *bins;} count_cache;
/* Caller owns exclusive storage for the lifetime of cache; no external writes. */
bool dashi_cache_begin(count_cache *c,uint64_t lo,uint64_t hi,size_t q,uint64_t *bins,size_t capacity){
    if(!q||q>capacity||q>SIZE_MAX/sizeof *bins||!bins)return false;
    progression_state s;if(!dashi_progression_begin((progression_query){1,0,lo,hi},&s))return false;
    memset(bins,0,q*sizeof *bins);*c=(count_cache){s,q,bins};return true;
}
bool dashi_cache_verify(count_cache *c,progression_page p,const p64_receipt *r,size_t capacity){
    progression_state v=c->coverage;
    if(!dashi_progression_verify(&v,p,r,capacity))return false;
    /* Total prime count <= total covered candidates < 2^64, so bins
     * cannot overflow under the exclusive-storage invariant. */
    for(size_t i=0;i<p.len;++i)if(r[i].kind==P64_PRIME)++c->bins[r[i].n%c->modulus];
    c->coverage=v;return true;
}
bool dashi_cache_count(const count_cache *c,size_t q,uint64_t a,uint64_t *out){
    if(c->coverage.next||!q||c->modulus%q)return false;
    uint64_t n=0;size_t i=(size_t)(a%q);
    for(;;){n+=c->bins[i];if(q>=c->modulus-i)break;i+=q;}
    *out=n;return true;
}
/* Actual C3 fibre of (Z/9Z)^* over (Z/3Z)^*: representative +/-1,
 * multiply by 4 (order three). Evaluate chi(4)=omega in Z[omega],
 * storing the real basis coefficients of 1,omega; omega^2=-1-omega.
 * Wide signed coefficients prevent overflow during inverse. */
typedef struct {uint64_t mass;__int128 re,im;} c3_mark;
static c3_mark mark3(uint64_t f0,uint64_t f1,uint64_t f2){return (c3_mark){f0+f1+f2,(__int128)f0-f2,(__int128)f1-f2};}
bool dashi_cache_mark9(const count_cache *c,bool negative,c3_mark *out){
    uint64_t f0,f1,f2;unsigned r=negative?8:1;
    if(!dashi_cache_count(c,9,r,&f0)||!dashi_cache_count(c,9,4*r%9,&f1)||!dashi_cache_count(c,9,7*r%9,&f2))return false;
    *out=mark3(f0,f1,f2);return true;
}
bool dashi_reopen3(c3_mark m,uint64_t out[3]){
    /* Mark input must be a bounded coefficient difference. */
    __int128 b=m.mass;if(m.re < -b||m.re>b||m.im < -b||m.im>b)return false;
    __int128 num=b-m.re-m.im;if(num<0||num%3)return false;
    __int128 f2=num/3,f0=f2+m.re,f1=f2+m.im;
    if(f0<0||f1<0||f0>b||f1>b||f2>b)return false;
    out[0]=(uint64_t)f0;out[1]=(uint64_t)f1;out[2]=(uint64_t)f2;return true;
}
#ifdef DASHI_HISTOGRAM_TEST
static bool trial(uint64_t n){if(n<2)return false;for(uint64_t d=2;d<=n/d;++d)if(n%d==0)return false;return true;}
int main(void){
    const size_t Q=360;uint64_t bins[360];p64_receipt page[128];uint64_t checks=0,queries=0,decisions=0,baseline=0,marks=0;
    const uint64_t ranges[][2]={{0,10000},{23,2000},{100,100},{999,1001}};
    for(size_t t=0;t<4;++t){
        uint64_t lo=ranges[t][0],hi=ranges[t][1],v;count_cache c;assert(dashi_cache_begin(&c,lo,hi,Q,bins,Q));
        assert(dashi_cache_count(&c,1,0,&v)==(!c.coverage.next));
        while(c.coverage.next){progression_page p=dashi_progression_page(&c.coverage,page,128);progression_page bad=p;bad.next=p.next?0:2;uint64_t saved[360];memcpy(saved,bins,sizeof bins);assert(!dashi_cache_verify(&c,bad,page,128));assert(!memcmp(saved,bins,sizeof bins));++checks;assert(dashi_cache_verify(&c,p,page,128));}
        decisions+=c.coverage.checked;
        for(size_t q=1;q<=Q;++q)if(Q%q==0)for(size_t a=0;a<q;++a){uint64_t expected=0;for(uint64_t n=lo+1;n<=hi;++n)if(n>=2&&n%q==a){++baseline;expected+=trial(n);}assert(dashi_cache_count(&c,q,a,&v)&&v==expected);++queries;}
        assert(!dashi_cache_count(&c,7,0,&v));
        for(unsigned neg=0;neg<2;++neg){c3_mark m;uint64_t f[3];assert(dashi_cache_mark9(&c,neg,&m)&&dashi_reopen3(m,f));unsigned a=neg?8:1;for(unsigned j=0;j<3;++j){assert(dashi_cache_count(&c,9,a,&v)&&v==f[j]);a=4*a%9;++marks;}}
    }
    uint64_t out[3];assert(!dashi_reopen3((c3_mark){1,0,0},out));assert(!dashi_reopen3((c3_mark){0,1,0},out));
    /* Total mass alone is insufficient for child class. Two phase
     * coordinates are necessary for arbitrary real three-cell counts. */
    for(uint64_t a=0;a<20;++a)for(uint64_t b=0;b<20;++b)for(uint64_t c=0;c<20;++c){assert(dashi_reopen3(mark3(a,b,c),out)&&out[0]==a&&out[1]==b&&out[2]==c);++marks;}
    printf("PASS queries=%"PRIu64" decisions=%"PRIu64" repeated_class_baseline=%"PRIu64" rejected_pages=%"PRIu64" phase_reopen=%"PRIu64"\n",queries,decisions,baseline,checks,marks);
}
#endif
