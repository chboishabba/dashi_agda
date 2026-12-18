/* Johl Brown / DASHI: demand-masked conductor acquisition on verified primes.
 * Reuses the original deterministic u64 producer and independent GMP verifier.
 * Classical residue partitions, sorted union traversal, memoized finite folds.
 * Build: cc -std=c11 -O2 -Wall -Wextra -Werror -DDASHI_DEMAND_TEST grh_progression_demand_u64.c -lgmp
 */
#include "grh_progression_histogram_u64.c"
#define DASHI_DEMAND_MAX 4096u

typedef struct {size_t q; uint64_t a;} demand_class;
typedef struct {
    uint64_t lo,hi,next,epoch,checked;
    size_t Q,nactive;
    uint64_t bins[DASHI_DEMAND_MAX];
    bool done[DASHI_DEMAND_MAX];
    size_t active[DASHI_DEMAND_MAX];
} demand_cache;
typedef struct {uint64_t lo,hi,epoch,start,next;size_t Q,len;} demand_page;

bool dashi_demand_begin(demand_cache *c,uint64_t lo,uint64_t hi,size_t Q){
    if(!Q||Q>DASHI_DEMAND_MAX||lo>hi)return false;
    memset(c,0,sizeof *c);c->lo=lo;c->hi=hi;c->Q=Q;return true;
}
static bool valid_class(const demand_cache *c,demand_class d){return d.q&&c->Q%d.q==0;}
/* First active residue at or after n, with checked interval arithmetic. */
static uint64_t demand_at(const demand_cache *c,uint64_t n){
    if(!c->nactive||n>c->hi)return 0;
    size_t r=(size_t)(n%c->Q),l=0,h=c->nactive;
    while(l<h){size_t m=l+(h-l)/2;if(c->active[m]<r)l=m+1;else h=m;}
    size_t gap=l<c->nactive?c->active[l]-r:c->Q-r+c->active[0];
    return gap>c->hi-n?0:n+gap;
}
static uint64_t demand_next(const demand_cache *c,uint64_t n){return n==c->hi?0:demand_at(c,n+1);}
static void demand_finish(demand_cache *c){
    for(size_t j=0;j<c->nactive;++j)c->done[c->active[j]]=true;
    c->nactive=0;
}
/* Compile union of requested fibres minus already completed fibres.
 * A live round cannot be replaced. No partial class is advertised complete. */
bool dashi_demand_plan(demand_cache *c,const demand_class *d,size_t n){
    if(c->next||c->epoch==UINT64_MAX||(n&&!d))return false;
    for(size_t i=0;i<n;++i)if(!valid_class(c,d[i]))return false;
    bool mask[DASHI_DEMAND_MAX]={0};
    for(size_t i=0;i<n;++i)for(size_t r=(size_t)(d[i].a%d[i].q);r<c->Q;r+=d[i].q)
        if(!c->done[r])mask[r]=true;
    c->nactive=0;
    for(size_t r=0;r<c->Q;++r)if(mask[r])c->active[c->nactive++]=r;
    ++c->epoch;
    c->next=c->lo==c->hi?0:demand_at(c,c->lo<1?2:c->lo+1);
    if(!c->next)demand_finish(c);
    return true;
}
demand_page dashi_demand_page(const demand_cache *c,p64_receipt *out,size_t cap){
    demand_page p={c->lo,c->hi,c->epoch,c->next,c->next,c->Q,0};
    while(p.next&&p.len<cap){uint64_t products;out[p.len++]=dashi_prime64(p.next,&products);p.next=demand_next(c,p.next);}
    return p;
}
/* Admit all records before mutating bins. State is trusted only if built
 * by begin/plan/verify; caller must not mutate it or race the receipt array. */
bool dashi_demand_verify(demand_cache *c,demand_page p,const p64_receipt *r,size_t cap){
    if(p.lo!=c->lo||p.hi!=c->hi||p.Q!=c->Q||p.epoch!=c->epoch||p.start!=c->next||p.len>cap||(p.len&&!r))return false;
    uint64_t next=c->next;
    for(size_t j=0;j<p.len;++j){
        if(!next||r[j].n!=next||!dashi_verify_prime64(r[j]))return false;
        next=demand_next(c,next);
    }
    if(next!=p.next||p.len>UINT64_MAX-c->checked)return false;
    for(size_t j=0;j<p.len;++j)if(r[j].kind==P64_PRIME)++c->bins[r[j].n%c->Q];
    c->checked+=p.len;c->next=next;if(!next)demand_finish(c);return true;
}
/* A query is available exactly when all its fine bins are covered. */
bool dashi_demand_count(const demand_cache *c,demand_class d,uint64_t *out){
    if(!valid_class(c,d))return false;
    uint64_t sum=0;
    for(size_t r=(size_t)(d.a%d.q);r<c->Q;r+=d.q){if(!c->done[r])return false;sum+=c->bins[r];}
    *out=sum;return true;
}
/* Additive C3 fibre q -> 3q, at every admitted depth and residue.
 * This is not a multiplicative character on a nonunit residue. */
bool dashi_demand_mark3(const demand_cache *c,demand_class d,c3_mark *out){
    if(!valid_class(c,d)||d.q>c->Q/3||c->Q%(3*d.q))return false;
    uint64_t f[3],a=d.a%d.q;
    for(size_t j=0;j<3;++j)if(!dashi_demand_count(c,(demand_class){3*d.q,a+j*d.q},&f[j]))return false;
    *out=mark3(f[0],f[1],f[2]);return true;
}
#ifdef DASHI_DEMAND_TEST
static bool trial_demand(uint64_t n){if(n<2)return false;for(uint64_t d=2;d<=n/d;++d)if(n%d==0)return false;return true;}
static uint64_t oracle_count(uint64_t lo,uint64_t hi,demand_class d){uint64_t v=0;for(uint64_t n=lo;n<hi;){++n;if(n%d.q==d.a%d.q&&trial_demand(n))++v;}return v;}
static void run_round(demand_cache *c,uint64_t *pages,uint64_t *rejects){
    p64_receipt r[31];demand_cache before;
    while(c->next){
        demand_page p=dashi_demand_page(c,r,31);assert(p.len);before=*c;
        demand_page bad=p;bad.next=p.next?0:2;
        assert(!dashi_demand_verify(c,bad,r,31)&&!memcmp(c,&before,sizeof *c));++*rejects;
        bad=p;bad.epoch^=1;assert(!dashi_demand_verify(c,bad,r,31)&&!memcmp(c,&before,sizeof *c));++*rejects;
        p64_receipt saved=r[p.len-1];r[p.len-1].n^=1;
        assert(!dashi_demand_verify(c,p,r,31)&&!memcmp(c,&before,sizeof *c));++*rejects;r[p.len-1]=saved;
        assert(dashi_demand_verify(c,p,r,31));++*pages;
        assert(!dashi_demand_verify(c,p,r,31));++*rejects;
    }
}
int main(void){
    demand_cache c;uint64_t pages=0,rejects=0,queries=0,marks=0,acquired=0,baseline=0,full=0;
    const demand_class batches[][4]={{{9,1},{27,4},{5,2},{9,1}},{{27,10},{15,2},{9,4},{5,2}},{{3,1},{27,1},{15,0},{9,4}}};
    for(uint64_t t=0;t<6;++t){uint64_t lo=t*17,hi=lo+2000,v;assert(dashi_demand_begin(&c,lo,hi,135));full+=hi-(lo<1?1:lo);
        for(size_t b=0;b<3;++b){
            assert(dashi_demand_plan(&c,batches[b],4));
            if(c.next)assert(!dashi_demand_plan(&c,batches[b],4));
            assert(!dashi_demand_count(&c,(demand_class){1,0},&v));
            if(b==1)assert(dashi_demand_count(&c,(demand_class){9,1},&v)&&v==oracle_count(lo,hi,(demand_class){9,1}));
            run_round(&c,&pages,&rejects);
            for(size_t k=0;k<4;++k){demand_class d=batches[b][k];assert(dashi_demand_count(&c,d,&v)&&v==oracle_count(lo,hi,d));++queries;
                for(uint64_t n=lo+1;n<=hi;++n)if(n>=2&&n%d.q==d.a%d.q)++baseline;}
        }
        acquired+=c.checked;uint64_t union_count=0;
        for(uint64_t n=lo+1;n<=hi;++n)if(n>=2&&c.done[n%c.Q])++union_count;
        assert(c.checked==union_count);
        for(size_t q=1;q<=135;++q)if(135%q==0)for(uint64_t a=0;a<q;++a){demand_class d={q,a};bool covered=true;for(size_t r=a;r<135;r+=q)covered&=c.done[r];assert(dashi_demand_count(&c,d,&v)==covered);if(covered){assert(v==oracle_count(lo,hi,d));++queries;}c3_mark m;uint64_t f[3];if(dashi_demand_mark3(&c,d,&m)){assert(dashi_reopen3(m,f));for(size_t j=0;j<3;++j)assert(f[j]==oracle_count(lo,hi,(demand_class){q*3,a+j*q}));++marks;}}
        assert(!dashi_demand_plan(&c,(demand_class[]){{7,0}},1));
        uint64_t saved=c.checked;assert(dashi_demand_plan(&c,batches[0],4)&&!c.next&&c.checked==saved);
        assert(dashi_demand_plan(&c,(demand_class[]){{1,0}},1));run_round(&c,&pages,&rejects);assert(dashi_demand_count(&c,(demand_class){1,0},&v)&&v==oracle_count(lo,hi,(demand_class){1,0}));assert(c.checked==hi-(lo<1?1:lo));
    }
    assert(dashi_demand_begin(&c,UINT64_MAX-2,UINT64_MAX,2));assert(dashi_demand_plan(&c,(demand_class[]){{2,0}},1));run_round(&c,&pages,&rejects);assert(c.checked==1);
    assert(dashi_demand_begin(&c,9,9,27));assert(dashi_demand_plan(&c,(demand_class[]){{1,0}},1)&&!c.next);uint64_t z=1;assert(dashi_demand_count(&c,(demand_class){1,0},&z)&&!z);
    printf("PASS queries=%"PRIu64" marks=%"PRIu64" pages=%"PRIu64" rejected=%"PRIu64" sparse_acquired=%"PRIu64" separate=%"PRIu64" full=%"PRIu64"\n",queries,marks,pages,rejects,acquired,baseline,full);
}
#endif
