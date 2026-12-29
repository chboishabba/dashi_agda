/* Johl Brown / DASHI. Certified dynamic auxiliary field and native CT lowering
 * of the original global unit chart. Donor: #1576 dashi_fourier_plan.py,
 * Cooley-Tukey row/twiddle/scatter recurrence. Classical FFT/Pocklington/CRT.
 * Build: cc -std=c11 -O2 -Wall -Wextra -Werror -DDASHI_DYNAMIC_TEST grh_character_dynamic.c -lgmp
 */
#include "grh_pocklington_restart.c"
#define DASHI_CHARACTER_EXTERNAL_POCK
#include "grh_character_crt_exact.c"
#include <time.h>
#include <inttypes.h>
_Static_assert(ULONG_MAX>=UINT64_MAX,"LP64 GMP conversion required");
#define FIELD_ATTEMPTS 4096u
#define ROOT_ATTEMPTS 4096u
/* Joint root authority does not require a joint-sized phase table. */
#define DYNAMIC_ROW_MAX 8192u
#define DYNAMIC_JOINT_MAX (1u<<26)
typedef struct {uint64_t p,z,bound;unsigned order;} dynamic_field;
typedef struct {uint64_t mul,add;} dynamic_cost;
typedef struct {unsigned split[DYNAMIC_ROW_MAX+1];uint64_t cost[DYNAMIC_ROW_MAX+1];} ct_plan;
typedef struct {dynamic_field field;uint64_t powers[DYNAMIC_ROW_MAX];ct_plan plan;} dynamic_exec;
static uint64_t dm(uint64_t x,uint64_t y,uint64_t p){return (uint64_t)((__uint128_t)x*y%p);}
static uint64_t da(uint64_t x,uint64_t y,uint64_t p){return (uint64_t)(((__uint128_t)x+y)%p);}
static uint64_t dp(uint64_t x,uint64_t e,uint64_t p){uint64_t r=1;for(;e;e>>=1,x=dm(x,x,p))if(e&1)r=dm(r,x,p);return r;}
static unsigned chart_order(const unit_chart *c){unsigned L=1;for(unsigned a=0;a<c->axes;++a)L=L/gcd_u(L,c->radix[a])*c->radix[a];return L;}
static bool exact_root(uint64_t p,uint64_t z,unsigned L){
    if(p<3||!L||L>DYNAMIC_JOINT_MAX||z<1||z>=p||(p-1)%L||dp(z,L,p)!=1)return false;
    unsigned r=L;for(unsigned d=2;d<=r/d;++d)if(r%d==0){if(dp(z,L/d,p)==1)return false;while(r%d==0)r/=d;}return r==1||dp(z,L/r,p)!=1;
}
/* Search P=1+k*lcm(2,L)>bound; probable-prime screen is only a heuristic.
 * Positive result requires original Pocklington discovery and verification.
 * No mutation of output on failure; fresh owned proof on success. */
bool dashi_dynamic_select_joint(unsigned L,uint64_t bound,unsigned attempts,unsigned roots,dynamic_field *out,pock_dag *proof){
    if(!out||!proof||!L||L>DYNAMIC_JOINT_MAX||!attempts||attempts>FIELD_ATTEMPTS||!roots||roots>ROOT_ATTEMPTS)return false;
    uint64_t stride=L%2?2u*L:L,k=bound/stride;if(!k)k=1;
    mpz_t n;mpz_init(n);pock_dag *g=malloc(sizeof *g);if(!g){mpz_clear(n);return false;}bool ok=false;
    for(unsigned i=0;i<attempts;++i,++k){if(k>(UINT64_MAX-1)/stride)break;uint64_t p=1+k*stride;if(p<=bound)continue;
        mpz_set_ui(n,p);if(!mpz_probab_prime_p(n,12))continue;
        if(!dashi_pock_discover(n,65536,200000,64,g))continue;
        for(unsigned a=2;a<=roots+1&&a<p;++a){uint64_t z=dp(a,(p-1)/L,p);if(!exact_root(p,z,L))continue;
            *out=(dynamic_field){p,z,bound,L};*proof=*g;g->len=0;ok=true;break;}
        dashi_pock_clear(g);if(ok)break;
    }free(g);mpz_clear(n);return ok;
}
/* Preserve the original conductor selector contract. */
bool dashi_dynamic_select(unsigned L,uint64_t bound,unsigned attempts,unsigned roots,dynamic_field *out,pock_dag *proof){
    return L<=CRT_MAX&&dashi_dynamic_select_joint(L,bound,attempts,roots,out,proof);
}
/* Build an admitted immutable execution value. The caller must not mutate it
 * after construction. The root must have exact L-order, not merely z^L=1. */
bool dashi_dynamic_begin(dynamic_exec *e,dynamic_field f,const pock_dag *proof){
    if(!e||!proof||!proof->len||proof->len>POCK_NODES||f.p<=f.bound||f.order>DYNAMIC_ROW_MAX||!dashi_pock_verify(proof)||mpz_cmp_ui(proof->nodes[proof->len-1].n,f.p)||!exact_root(f.p,f.z,f.order))return false;
    memset(e,0,sizeof *e);e->field=f;e->powers[0]=1;for(unsigned i=1;i<f.order;++i)e->powers[i]=dm(e->powers[i-1],f.z,f.p);
    /* Coarse cost plan: direct mul+add vs recursive CT plus n twiddles.
     * Original #1576 recurrence; no Rader/Bluestein or CRT split yet. */
    for(unsigned n=2;n<=f.order;++n){if(f.order%n)continue;e->plan.cost[n]=(uint64_t)n*(2*n-1);
        for(unsigned a=2;a<n;++a)if(n%a==0){unsigned b=n/a;uint64_t c=b*e->plan.cost[a]+a*e->plan.cost[b]+n;
            if(c<e->plan.cost[n]){e->plan.cost[n]=c;e->plan.split[n]=a;}}}
    return true;
}
static uint64_t phase(const dynamic_exec *e,uint64_t k){return e->powers[k%e->field.order];}
static uint64_t cm(dynamic_cost *c,uint64_t x,uint64_t y,uint64_t p){++c->mul;return dm(x,y,p);}
static uint64_t ca(dynamic_cost *c,uint64_t x,uint64_t y,uint64_t p){++c->add;return da(x,y,p);}
static void row_direct(const dynamic_exec *e,const uint64_t *x,uint64_t *out,unsigned n,unsigned step,dynamic_cost *c){
    for(unsigned k=0;k<n;++k){uint64_t sum=0;for(unsigned j=0;j<n;++j){uint64_t v=cm(c,x[j],phase(e,(uint64_t)step*j*k),e->field.p);sum=j?ca(c,sum,v,e->field.p):v;}out[k]=sum;}
}
/* x[j+b*i] -> a-point rows, multiply by z^(r*j), b-point columns,
 * output index r+a*t. Scratch is O(n) per active level (geometric sum). */
static void row_ct(const dynamic_exec *e,const uint64_t *x,uint64_t *out,unsigned n,unsigned step,dynamic_cost *c){
    if(n==1){out[0]=x[0];return;}unsigned a=e->plan.split[n];if(!a){row_direct(e,x,out,n,step,c);return;}unsigned b=n/a,L=e->field.order;
    uint64_t rows[n],in[a>b?a:b],v[a>b?a:b];
    for(unsigned j=0;j<b;++j){for(unsigned i=0;i<a;++i)in[i]=x[j+b*i];row_ct(e,in,rows+j*a,a,(step*b)%L,c);}
    for(unsigned r=0;r<a;++r){for(unsigned j=0;j<b;++j)in[j]=cm(c,rows[j*a+r],phase(e,(uint64_t)step*r*j),e->field.p);
        row_ct(e,in,v,b,(step*a)%L,c);for(unsigned t=0;t<b;++t)out[r+a*t]=v[t];}
}
static bool dynamic_transform(const dynamic_exec *e,const unit_chart *c,uint64_t *v,bool inv,bool fast,dynamic_cost *cost){
    unsigned L=e->field.order;uint64_t p=e->field.p;*cost=(dynamic_cost){0,0};if(L%chart_order(c))return false;
    for(unsigned i=0;i<c->n;++i)if(v[i]>=p)return false;
    uint64_t in[CRT_MAX],out[CRT_MAX];unsigned stride=1;
    for(unsigned a=0;a<c->axes;++a){unsigned m=c->radix[a],block=m*stride,step=L/m;if(inv)step=L-step;
        for(unsigned base=0;base<c->n;base+=block)for(unsigned s=0;s<stride;++s){for(unsigned j=0;j<m;++j)in[j]=v[base+s+j*stride];
            if(fast)row_ct(e,in,out,m,step,cost);else row_direct(e,in,out,m,step,cost);
            for(unsigned k=0;k<m;++k)v[base+s+k*stride]=out[k];}stride=block;}
    if(inv){uint64_t scale=dp(c->n,p-2,p);for(unsigned i=0;i<c->n;++i)v[i]=cm(cost,v[i],scale,p);}return true;
}
/* Actual character pullback in exact phase-address space, independent of P.
 * Evaluate the coarse phase on each reduced fine generator. No discrete log. */
static bool inflate_phase(const unit_chart *fine,const unit_chart *coarse,unsigned L,unsigned k,unsigned *out){
    if(fine->q%coarse->q||k>=coarse->n||L%chart_order(fine)||L%chart_order(coarse))return false;
    unsigned index=0,stride=1;
    for(unsigned a=0;a<fine->axes;++a){int x=coarse->index[fine->gen[a]%coarse->q];if(x<0)return false;unsigned y=(unsigned)x,kk=k;uint64_t exponent=0;
        for(unsigned b=0;b<coarse->axes;++b){unsigned m=coarse->radix[b];exponent+=(uint64_t)(L/m)*(kk%m)*(y%m);kk/=m;y/=m;}
        unsigned step=L/fine->radix[a],r=(unsigned)(exponent%L);if(r%step)return false;index+=(r/step)*stride;stride*=fine->radix[a];}
    *out=index;return true;
}
static bool mass_ok(const dynamic_exec *e,const unit_chart *c,const uint64_t *hist){uint64_t total=0;for(unsigned i=0;i<c->q;++i){if(hist[i]>e->field.bound-total)return false;total+=hist[i];}return true;}
/* Public scope is the chart modulus, reconstructed rather than caller chart. */
bool dashi_dynamic_forward(const dynamic_exec *e,unsigned Q,const uint64_t *hist,uint64_t *out,dynamic_cost *cost){
    unit_chart c;if(!chart_any(Q,&c)||e->field.order%chart_order(&c)||!mass_ok(e,&c,hist))return false;
    for(unsigned i=0;i<c.n;++i)out[i]=hist[c.residue[i]];
    return dynamic_transform(e,&c,out,false,true,cost);
}
/* Matching histogram and spectrum are trusted internal outputs of forward.
 * Not a proof of an arbitrary externally supplied spectrum. */
bool dashi_dynamic_project(const dynamic_exec *e,unsigned Q,unsigned q,const uint64_t *hist,const uint64_t *spectrum,uint64_t *out,dynamic_cost *cost){
    unit_chart fine,coarse;if(!chart_any(Q,&fine)||!chart_any(q,&coarse)||Q%q||!mass_ok(e,&fine,hist))return false;
    uint64_t v[CRT_MAX],result[CRT_MAX]={0};for(unsigned k=0;k<coarse.n;++k){unsigned j;if(!inflate_phase(&fine,&coarse,e->field.order,k,&j))return false;v[k]=spectrum[j];}
    if(!dynamic_transform(e,&coarse,v,true,true,cost))return false;
    for(unsigned i=0;i<coarse.n;++i){if(v[i]>e->field.bound)return false;result[coarse.residue[i]]=v[i];}
    for(unsigned i=0;i<Q;++i)if(fine.index[i]<0){unsigned r=i%q;if(hist[i]>e->field.bound-result[r])return false;result[r]+=hist[i];}
    memcpy(out,result,q*sizeof *out);return true;
}
#ifdef DASHI_DYNAMIC_TEST
static bool prime_trial(unsigned n){if(n<2)return false;for(unsigned d=2;d<=n/d;++d)if(n%d==0)return false;return true;}
static double now(void){struct timespec t;assert(clock_gettime(CLOCK_MONOTONIC,&t)==0);return t.tv_sec+t.tv_nsec*1e-9;}
int main(void){
    assert(field_admit());unit_chart c,coarse;assert(!chart(49,&c));assert(chart_any(49,&c));assert(chart(135,&c));
    uint64_t legacy[CRT_MAX]={0},oldspec[CRT_MAX],oldout[CRT_MAX];legacy[1]=7;assert(forward_counts(&c,legacy,oldspec));assert(chart(9,&coarse)&&project(&c,&coarse,oldspec,legacy,oldout)&&oldout[1]==7);
    const unsigned qs[]={1,8,9,27,49,121,343,29,47,97,135,360,1800,4096};uint64_t modes=0,folds=0,fastops=0,directops=0,fields=0;double ft=0,dt=0;
    pock_dag *proof=malloc(sizeof *proof);assert(proof);dynamic_exec e;dynamic_field f;
    assert(!dashi_dynamic_select(0,1000,4096,4096,&f,proof));assert(!dashi_dynamic_select(42,UINT64_MAX,4096,4096,&f,proof));assert(!dashi_dynamic_select(42,1000,0,4096,&f,proof));
    for(size_t t=0;t<sizeof qs/sizeof *qs;++t){unsigned Q=qs[t];assert(chart_any(Q,&c));unsigned L=chart_order(&c);uint64_t hist[CRT_MAX]={0},x[CRT_MAX],y[CRT_MAX],z[CRT_MAX],out[CRT_MAX],ref[CRT_MAX];
        for(unsigned n=2;n<=5000;++n)if(prime_trial(n))++hist[n%Q];
        assert(dashi_dynamic_select(L,5000,4096,4096,&f,proof));assert(dashi_dynamic_begin(&e,f,proof));++fields;dynamic_field bad=f;bad.z=0;assert(!dashi_dynamic_begin(&e,bad,proof));bad=f;bad.p+=2;assert(!dashi_dynamic_begin(&e,bad,proof));
        dynamic_cost fast,direct,back;assert(dashi_dynamic_forward(&e,Q,hist,x,&fast));for(unsigned i=0;i<c.n;++i)y[i]=hist[c.residue[i]];assert(dynamic_transform(&e,&c,y,false,false,&direct));
        for(unsigned i=0;i<c.n;++i){assert(x[i]==y[i]);++modes;}fastops+=fast.mul+fast.add;directops+=direct.mul+direct.add;memcpy(z,x,c.n*sizeof *z);assert(dynamic_transform(&e,&c,z,true,true,&back));for(unsigned i=0;i<c.n;++i)assert(z[i]==hist[c.residue[i]]);
        for(unsigned q=1;q<=Q;++q)if(Q%q==0){assert(dashi_dynamic_project(&e,Q,q,hist,x,out,&back));memset(ref,0,q*sizeof *ref);for(unsigned n=2;n<=5000;++n)if(prime_trial(n))++ref[n%q];for(unsigned a=0;a<q;++a){assert(ref[a]==out[a]);++folds;}}
        if(Q==4096){for(unsigned run=0;run<10;++run){for(unsigned i=0;i<c.n;++i)y[i]=z[i]=hist[c.residue[i]];double t0=now();assert(dynamic_transform(&e,&c,y,false,true,&fast));ft+=now()-t0;t0=now();assert(dynamic_transform(&e,&c,z,false,false,&direct));dt+=now()-t0;assert(!memcmp(y,z,c.n*sizeof *y));}printf("Q=4096 P=%"PRIu64" L=%u fast_ops=%"PRIu64" direct_ops=%"PRIu64" fast_s=%.6f direct_s=%.6f runs=10\n",f.p,L,fast.mul+fast.add,direct.mul+direct.add,ft,dt);}
        hist[0]=f.bound+1;assert(!dashi_dynamic_forward(&e,Q,hist,x,&fast));dashi_pock_clear(proof);
    }
    /* Large count bound beyond original fixed field; exact reconstruction. */
    assert(chart_any(49,&c));assert(dashi_dynamic_select(chart_order(&c),UINT64_C(1000000000000),4096,4096,&f,proof));assert(dashi_dynamic_begin(&e,f,proof));uint64_t h[CRT_MAX]={0},v[CRT_MAX],r[CRT_MAX];h[1]=UINT64_C(999999999999);h[7]=1;dynamic_cost ct;assert(dashi_dynamic_forward(&e,49,h,v,&ct)&&dashi_dynamic_project(&e,49,7,h,v,r,&ct)&&r[1]==h[1]&&r[0]==1);dashi_pock_clear(proof);free(proof);
    printf("PASS fields=%"PRIu64" modes=%"PRIu64" folds=%"PRIu64" fast_ops=%"PRIu64" direct_ops=%"PRIu64" large_bound=1\n",fields,modes,folds,fastops,directops);
}
#endif
