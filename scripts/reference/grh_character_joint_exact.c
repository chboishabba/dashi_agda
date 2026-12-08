/* Johl Brown / DASHI. Original conductor chart -> costed joint-root rows.
 * All arithmetic stays in one independently certified field. Reuse the
 * original CT, Rader, Bluestein, Pocklington and phase inflation owners.
 * cc -std=c11 -O2 -Wall -Wextra -Werror -Wno-unused-function -DDASHI_JOINT_TEST grh_character_joint_exact.c -lgmp
 */
#include "grh_fourier_convolution_exact.c"
#include "grh_fourier_coprime_row.h"
#define JOINT_KERNEL_CAP 128u
typedef struct {dynamic_cost run,setup;uint64_t rader,bluestein,kernels;} joint_stats;
typedef struct {
    unit_chart chart;
    dynamic_field joint;
    dynamic_exec primary;
    pock_dag proof;
    jp_plan plan;
    conv_plan *cache[2][JP_N+1];
    unsigned cached;
    bool fallback,ready;
    uint64_t hist[CRT_MAX],spectrum[CRT_MAX];
} joint_consumer;
static void joint_add(dynamic_cost *a,dynamic_cost b){a->mul+=b.mul;a->add+=b.add;}
void dashi_joint_close(joint_consumer *c){
    if(!c)return;
    for(unsigned i=0;i<2;++i)for(unsigned n=0;n<=JP_N;++n)free(c->cache[i][n]);
    dashi_pock_clear(&c->proof);free(c);
}
/* No existing spectrum can cross a field reselection. If the enlarged
 * bounded field search fails, discard its proposed plan and re-solve
 * at the original chart order, using the original selector. */
joint_consumer *dashi_joint_open(unsigned Q,const uint64_t *hist,uint64_t bound,unsigned order_cap,bool expand,unsigned attempts){
    unit_chart chart;if(!hist||!chart_any(Q,&chart))return NULL;
    uint64_t total=0;for(unsigned i=0;i<Q;++i){if(hist[i]>bound-total)return NULL;total+=hist[i];}
    joint_consumer *c=calloc(1,sizeof *c);if(!c)return NULL;dashi_pock_init(&c->proof);
    unsigned L=chart_order(&chart);c->chart=chart;
    if(!jp_choose(chart.radix,chart.axes,order_cap,expand,&c->plan))goto fail;
    if(!dashi_dynamic_select_joint(c->plan.order,bound,attempts,ROOT_ATTEMPTS,&c->joint,&c->proof)){
        if(c->plan.order==L||!jp_choose(chart.radix,chart.axes,L,false,&c->plan)||
           !dashi_dynamic_select(L,bound,attempts,ROOT_ATTEMPTS,&c->joint,&c->proof))goto fail;
        c->fallback=true;
    }
    dynamic_field f={c->joint.p,dp(c->joint.z,c->joint.order/L,c->joint.p),bound,L};
    if(!dashi_dynamic_begin(&c->primary,f,&c->proof))goto fail;
    memcpy(c->hist,hist,Q*sizeof *hist);return c;
 fail:dashi_joint_close(c);return NULL;
}
/* Direction-specific kernels are prepared once, in the same admitted
 * field and with the same primary phase as the original chart. */
static conv_plan *joint_kernel(joint_consumer *c,unsigned n,enum jp_kind kind,bool inv,joint_stats *s){
    conv_plan **slot=&c->cache[inv?1:0][n];if(*slot)return *slot;
    if(c->cached>=JOINT_KERNEL_CAP)return NULL;
    conv_plan *p=malloc(sizeof *p);if(!p)return NULL;
    dynamic_cost setup;conv_kind k=kind==JP_RADER?CONV_RADER:CONV_BLUESTEIN;
    if(!dashi_conv_prepare(p,n,k,inv,c->joint,&c->proof,&setup)){free(p);return NULL;}
    unsigned L=c->primary.field.order;
    if(p->primary.field.z!=phase(&c->primary,L/n)){free(p);return NULL;}
    *slot=p;++c->cached;++s->kernels;joint_add(&s->setup,setup);return p;
}
static bool joint_row(joint_consumer *,const uint64_t *,uint64_t *,unsigned,bool,joint_stats *);
typedef struct {joint_consumer *consumer;joint_stats *stats;} joint_child_context;
static bool joint_child(void *ctx,const uint64_t *x,uint64_t *out,unsigned n,bool inv){
    joint_child_context *child=ctx;return joint_row(child->consumer,x,out,n,inv,child->stats);
}
static bool joint_row(joint_consumer *c,const uint64_t *x,uint64_t *out,unsigned n,bool inv,joint_stats *s){
    unsigned L=c->primary.field.order;if(!n||L%n)return false;
    if(n==1){out[0]=x[0];return true;}
    jp_row plan=c->plan.rows[n];unsigned step=L/n;if(inv)step=L-step;
    if(plan.kind==JP_DIRECT){row_direct(&c->primary,x,out,n,step,&s->run);return true;}
    if(plan.kind==JP_RADER||plan.kind==JP_BLUESTEIN){
        conv_plan *p=joint_kernel(c,n,plan.kind,inv,s);dynamic_cost work;
        if(!p||!dashi_conv_run_raw(p,x,out,&work))return false;
        joint_add(&s->run,work);if(plan.kind==JP_RADER)++s->rader;else ++s->bluestein;return true;
    }
    unsigned a=plan.split;if(plan.kind!=JP_CT||a<2||a>=n||n%a)return false;
    unsigned b=n/a;
    if(jp_gcd(a,b)==1){joint_child_context child={c,s};return jp_coprime_row(&child,joint_child,x,out,n,a,inv);}
    unsigned room=a>b?a:b;uint64_t rows[n],in[room],v[room];
    for(unsigned j=0;j<b;++j){for(unsigned i=0;i<a;++i)in[i]=x[j+b*i];
        if(!joint_row(c,in,rows+j*a,a,inv,s))return false;}
    for(unsigned r=0;r<a;++r){for(unsigned j=0;j<b;++j)in[j]=cm(&s->run,rows[j*a+r],phase(&c->primary,(uint64_t)step*r*j),c->joint.p);
        if(!joint_row(c,in,v,b,inv,s))return false;
        for(unsigned t=0;t<b;++t)out[r+a*t]=v[t];}
    return true;
}
static bool joint_transform(joint_consumer *c,const unit_chart *chart,uint64_t *v,bool inv,joint_stats *stats){
    if(c->primary.field.order%chart_order(chart))return false;
    joint_stats s={0};uint64_t in[CRT_MAX],out[CRT_MAX];unsigned stride=1;
    for(unsigned i=0;i<chart->n;++i)if(v[i]>=c->joint.p)return false;
    for(unsigned a=0;a<chart->axes;++a){unsigned m=chart->radix[a],block=m*stride;
        for(unsigned base=0;base<chart->n;base+=block)for(unsigned t=0;t<stride;++t){
            for(unsigned j=0;j<m;++j)in[j]=v[base+t+j*stride];
            if(!joint_row(c,in,out,m,inv,&s))return false;
            for(unsigned k=0;k<m;++k)v[base+t+k*stride]=out[k];}
        stride=block;}
    if(inv){uint64_t scale=dp(chart->n,c->joint.p-2,c->joint.p);for(unsigned i=0;i<chart->n;++i)v[i]=cm(&s.run,v[i],scale,c->joint.p);}
    *stats=s;return true;
}
/* Outputs are published only on success; independently admitted kernels
 * may remain cached after a refused transform. */
bool dashi_joint_forward(joint_consumer *c,uint64_t *out,joint_stats *stats){
    if(!c||!out||!stats)return false;
    uint64_t v[CRT_MAX];for(unsigned i=0;i<c->chart.n;++i)v[i]=c->hist[c->chart.residue[i]];
    if(!joint_transform(c,&c->chart,v,false,stats))return false;
    memcpy(c->spectrum,v,c->chart.n*sizeof *v);memcpy(out,v,c->chart.n*sizeof *v);c->ready=true;return true;
}
bool dashi_joint_project(joint_consumer *c,unsigned q,uint64_t *out,joint_stats *stats){
    unit_chart coarse;if(!c||!out||!stats||!c->ready||!q||c->chart.q%q||!chart_any(q,&coarse))return false;
    uint64_t v[CRT_MAX],result[CRT_MAX]={0};joint_stats s;
    for(unsigned k=0;k<coarse.n;++k){unsigned j;if(!inflate_phase(&c->chart,&coarse,c->primary.field.order,k,&j))return false;v[k]=c->spectrum[j];}
    if(!joint_transform(c,&coarse,v,true,&s))return false;
    for(unsigned i=0;i<coarse.n;++i){if(v[i]>c->joint.bound)return false;result[coarse.residue[i]]=v[i];}
    for(unsigned i=0;i<c->chart.q;++i)if(c->chart.index[i]<0){unsigned r=i%q;if(c->hist[i]>c->joint.bound-result[r])return false;result[r]+=c->hist[i];}
    memcpy(out,result,q*sizeof *out);*stats=s;return true;
}
#ifdef DASHI_JOINT_TEST
int main(void){
    const unsigned qs[]={1,8,49,121,343,1031,1543,2039,2027,4073,4096};
    uint64_t hist[CRT_MAX],v[CRT_MAX],ref[CRT_MAX],projected[CRT_MAX],want[CRT_MAX],modes=0,counts=0,rader=0,blue=0,cold=0,warm=0,model=0;
    unsigned selected=0;
    for(size_t t=0;t<sizeof qs/sizeof *qs;++t){unsigned Q=qs[t];memset(hist,0,sizeof hist);for(unsigned n=2;n<=5000;++n)if(small_prime(n))++hist[n%Q];
        joint_consumer *c=dashi_joint_open(Q,hist,5000,JP_L,true,FIELD_ATTEMPTS);assert(c);
        joint_stats s,again;dynamic_cost direct;assert(!dashi_joint_project(c,1,projected,&s));assert(dashi_joint_forward(c,v,&s));
        for(unsigned i=0;i<c->chart.n;++i)ref[i]=hist[c->chart.residue[i]];
        assert(dynamic_transform(&c->primary,&c->chart,ref,false,false,&direct));assert(!memcmp(v,ref,c->chart.n*sizeof *v));modes+=c->chart.n;
        uint64_t work=s.run.mul+s.run.add+s.setup.mul+s.setup.add;assert(work<=c->plan.score);cold+=work;model+=c->plan.score;rader+=s.rader;blue+=s.bluestein;
        assert(dashi_joint_forward(c,v,&again)&&!again.kernels&&!again.setup.mul&&!again.setup.add&&!memcmp(v,ref,c->chart.n*sizeof *v));warm+=again.run.mul+again.run.add;
        for(unsigned q=1;q<=Q;++q)if(Q%q==0){assert(dashi_joint_project(c,q,projected,&s));memset(want,0,q*sizeof *want);for(unsigned n=0;n<Q;++n)want[n%q]+=hist[n];
            assert(!memcmp(want,projected,q*sizeof *want));counts+=q;}
        selected+=c->joint.order!=c->primary.field.order;assert(!dashi_joint_project(c,0,projected,&s));
        printf("Q=%u order=%u joint=%u rader=%"PRIu64" bluestein=%"PRIu64" warm=%"PRIu64" direct=%"PRIu64"\n",Q,c->primary.field.order,c->joint.order,again.rader,again.bluestein,again.run.mul+again.run.add,direct.mul+direct.add);
        dashi_joint_close(c);
    }
    /* Explicit root-cap refusal and nonexpanded reference lane. */
    memset(hist,0,sizeof hist);hist[1]=1;assert(!dashi_joint_open(1543,hist,0,JP_L,true,FIELD_ATTEMPTS));assert(!dashi_joint_open(1543,hist,1,8,true,FIELD_ATTEMPTS));
    joint_consumer *c=dashi_joint_open(1543,hist,5000,JP_L,false,FIELD_ATTEMPTS);assert(c&&c->joint.order==c->primary.field.order);joint_stats s;assert(dashi_joint_forward(c,v,&s)&&dashi_joint_project(c,1543,projected,&s)&&!memcmp(hist,projected,1543*sizeof *hist));dashi_joint_close(c);
    /* For Q=1543 the enlarged order is 197376. With one attempt and
     * B=1542 the enlarged candidate 197377 is composite, while base
     * candidate 1543 is prime. Exercise actual bounded-search fallback. */
    c=dashi_joint_open(1543,hist,1542,JP_L,true,1);assert(c&&c->fallback&&c->joint.p==1543&&c->joint.order==1542);
    assert(dashi_joint_forward(c,v,&s)&&dashi_joint_project(c,1543,projected,&s)&&!memcmp(hist,projected,1543*sizeof *hist));dashi_joint_close(c);
    assert(selected&&rader&&blue&&warm<=cold&&cold<=model);
    printf("PASS modes=%"PRIu64" counts=%"PRIu64" expanded=%u rader_rows=%"PRIu64" bluestein_rows=%"PRIu64" cold=%"PRIu64" warm=%"PRIu64" model=%"PRIu64" fallback=1\n",modes,counts,selected,rader,blue,cold,warm,model);
}
#endif
