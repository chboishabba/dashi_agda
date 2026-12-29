/* Johl Brown / DASHI. Certified Rader and Bluestein cyclic lowering.
 * Classical convolution identities; reuse #1576 Fourier plan and the
 * original Pocklington/CT executor. Public arithmetic research reference.
 * cc -std=c11 -O2 -Wall -Wextra -Werror -Wno-unused-function -DDASHI_CONV_TEST grh_fourier_convolution_exact.c -lgmp
 */
#include "grh_character_dynamic.c"
typedef enum {CONV_RADER=1,CONV_BLUESTEIN=2} conv_kind;
typedef struct {
    dynamic_exec primary, convolution;
    unsigned n,m,g;conv_kind kind;bool inverse;
    uint64_t kernel[DYNAMIC_ROW_MAX],chirp[CRT_MAX];unsigned permutation[CRT_MAX];
} conv_plan;
static bool small_prime(unsigned n){if(n<2)return false;for(unsigned d=2;d<=n/d;++d)if(n%d==0)return false;return true;}
/* Determine actual joint order, not merely the primary DFT order. */
bool dashi_conv_requirement(unsigned n,conv_kind kind,unsigned *joint,unsigned *length){
    if(!joint||!length||n<2||n>CRT_MAX)return false;
    unsigned h,m;if(kind==CONV_RADER){if(!small_prime(n))return false;h=n;m=n-1;}
    else if(kind==CONV_BLUESTEIN){h=2*n;m=1;while(m<2*n-1)m*=2;}
    else return false;
    uint64_t L=(uint64_t)(h/gcd_u(h,m))*m;if(L>DYNAMIC_JOINT_MAX||m>DYNAMIC_ROW_MAX)return false;
    *joint=(unsigned)L;*length=m;return true;
}
static unsigned primitive(unsigned n){
    for(unsigned a=1;a<n;++a){if(dp(a,n-1,n)!=1)continue;unsigned r=n-1;bool ok=true;
        for(unsigned d=2;d<=r/d;++d)if(r%d==0){if(dp(a,(n-1)/d,n)==1){ok=false;break;}while(r%d==0)r/=d;}
        if(ok&&(r==1||dp(a,(n-1)/r,n)!=1))return a;}
    return 0;
}
/* Caller supplies joint field and proof. Both subroots are derived from
 * the same admitted root, so Bluestein's chirp squares to the primary phase.
 * Direction is fixed in the immutable plan. Fresh output only on success. */
bool dashi_conv_prepare(conv_plan *out,unsigned n,conv_kind kind,bool inv,dynamic_field f,const pock_dag *proof,dynamic_cost *setup){
    unsigned L,m;if(!out||!setup||!proof||!dashi_conv_requirement(n,kind,&L,&m)||!f.order||f.order%L||f.p<=f.bound||!exact_root(f.p,f.z,f.order))return false;
    conv_plan *p=calloc(1,sizeof *p);if(!p)return false;
    dynamic_field primary={f.p,dp(f.z,f.order/n,f.p),f.bound,n},conv={f.p,dp(f.z,f.order/m,f.p),f.bound,m};
    bool ok=dashi_dynamic_begin(&p->primary,primary,proof)&&dashi_dynamic_begin(&p->convolution,conv,proof);
    if(!ok){free(p);return false;}
    p->n=n;p->m=m;p->kind=kind;p->inverse=inv;dynamic_cost cost={0,0};uint64_t b[DYNAMIC_ROW_MAX]={0};
    if(kind==CONV_RADER){p->g=primitive(n);if(!p->g){free(p);return false;}unsigned v=1;
        for(unsigned j=0;j<m;++j){p->permutation[j]=v;b[j]=phase(&p->primary,inv?n-v:v);v=(unsigned)((uint64_t)v*p->g%n);}
    }else{
        unsigned h=2*n;uint64_t v=dp(f.z,f.order/h,f.p);if(inv)v=dp(v,f.p-2,f.p);
        /* Cache the actual chirp and the padded signed-difference kernel. */
        if(!exact_root(f.p,v,h)||dm(v,v,f.p)!=phase(&p->primary,inv?n-1:1)){free(p);return false;}
        b[0]=1;for(unsigned j=0;j<n;++j){unsigned sq=(unsigned)((uint64_t)j*j%h);p->chirp[j]=dp(v,sq,f.p);
            if(j)b[j]=b[m-j]=dp(v,(h-sq)%h,f.p);}
    }
    row_ct(&p->convolution,b,p->kernel,m,1%m,&cost);
    *out=*p;*setup=cost;free(p);return true;
}
/* Execute original CT cyclic convolution with cached transformed kernel.
 * Warm counters include all actual modular products/additions in the row
 * kernels, not field/certificate/phase setup or memory movement. */
static bool dashi_conv_run_mode(const conv_plan *p,const uint64_t *x,uint64_t *out,dynamic_cost *cost,bool normalize){
    if(!p||!x||!out||!cost)return false;
    unsigned n=p->n,m=p->m;uint64_t P=p->primary.field.p;
    for(unsigned j=0;j<n;++j)if(x[j]>=P)return false;
    uint64_t a[DYNAMIC_ROW_MAX]={0},v[DYNAMIC_ROW_MAX],c[DYNAMIC_ROW_MAX],result[CRT_MAX];dynamic_cost t={0,0};
    if(p->kind==CONV_RADER){for(unsigned j=0;j<m;++j)a[j]=x[p->permutation[(m-j)%m]];}
    else for(unsigned j=0;j<n;++j)a[j]=cm(&t,x[j],p->chirp[j],P);
    row_ct(&p->convolution,a,v,m,1%m,&t);
    for(unsigned j=0;j<m;++j)v[j]=cm(&t,v[j],p->kernel[j],P);
    row_ct(&p->convolution,v,c,m,(m-1)%m,&t);
    uint64_t scale=dp(m,P-2,P);for(unsigned j=0;j<m;++j)c[j]=cm(&t,c[j],scale,P);
    if(p->kind==CONV_RADER){uint64_t dc=x[0];for(unsigned j=1;j<n;++j)dc=ca(&t,dc,x[j],P);result[0]=dc;
        for(unsigned j=0;j<m;++j)result[p->permutation[j]]=ca(&t,x[0],c[j],P);}
    else for(unsigned j=0;j<n;++j)result[j]=cm(&t,c[j],p->chirp[j],P);
    if(p->inverse&&normalize){scale=dp(n,P-2,P);for(unsigned j=0;j<n;++j)result[j]=cm(&t,result[j],scale,P);}
    memcpy(out,result,n*sizeof *out);*cost=t;return true;
}
/* Tensor consumers normalize once after all cyclic axes. */
bool dashi_conv_run_raw(const conv_plan *p,const uint64_t *x,uint64_t *out,dynamic_cost *cost){return dashi_conv_run_mode(p,x,out,cost,false);}
bool dashi_conv_run(const conv_plan *p,const uint64_t *x,uint64_t *out,dynamic_cost *cost){return dashi_conv_run_mode(p,x,out,cost,true);}
#ifdef DASHI_CONV_TEST
int main(void){
    const unsigned ns[]={2,3,5,7,11,17,29,47,61,97,127,257,509,16,27,63,90,256,1000,2049,4096};
    pock_dag *proof=malloc(sizeof *proof);conv_plan *plan=malloc(sizeof *plan);assert(proof&&plan);
    uint64_t x[CRT_MAX],y[CRT_MAX],z[CRT_MAX],back[CRT_MAX];unsigned plans=0,refusals=0;uint64_t comparisons=0,roundtrips=0;
    unsigned joint,m;assert(!dashi_conv_requirement(9,CONV_RADER,&joint,&m));++refusals;assert(!dashi_conv_requirement(4097,CONV_BLUESTEIN,&joint,&m));++refusals;
    assert(!dashi_conv_requirement(1,CONV_BLUESTEIN,&joint,&m));++refusals;
    for(size_t i=0;i<sizeof ns/sizeof *ns;++i){unsigned n=ns[i];for(conv_kind kind=CONV_RADER;kind<=CONV_BLUESTEIN;kind=(conv_kind)(kind+1)){
        if(!dashi_conv_requirement(n,kind,&joint,&m))continue;
        dynamic_field f;assert(dashi_dynamic_select_joint(joint,UINT64_C(1000000000000),4096,4096,&f,proof));assert(dashi_pock_verify(proof));
        dynamic_cost setup,warm,direct,backcost;assert(dashi_conv_prepare(plan,n,kind,false,f,proof,&setup));++plans;
        for(unsigned j=0;j<n;++j)x[j]=(UINT64_C(999999999997)+17ull*j*j+3*j)%f.p;
        assert(dashi_conv_run(plan,x,y,&warm));direct=(dynamic_cost){0,0};row_direct(&plan->primary,x,z,n,1,&direct);
        for(unsigned j=0;j<n;++j){assert(y[j]==z[j]);++comparisons;}
        /* Check same cached kernel with a distinct input, including aliasing. */
        for(unsigned j=0;j<n;++j)x[j]=(7ull*j+11)%f.p;
        memcpy(back,x,n*sizeof *x);assert(dashi_conv_run(plan,back,back,&warm));direct=(dynamic_cost){0,0};row_direct(&plan->primary,x,z,n,1,&direct);
        for(unsigned j=0;j<n;++j){assert(back[j]==z[j]);++comparisons;}
        if(n==257||n==1000||n==4096)printf("n=%u kind=%u P=%"PRIu64" joint=%u convolution=%u setup_ops=%"PRIu64" warm_ops=%"PRIu64" direct_ops=%"PRIu64"\n",n,kind,f.p,joint,m,setup.mul+setup.add,warm.mul+warm.add,direct.mul+direct.add);
        assert(dashi_conv_prepare(plan,n,kind,true,f,proof,&setup));++plans;assert(dashi_conv_run(plan,back,y,&backcost));
        direct=(dynamic_cost){0,0};row_direct(&plan->primary,back,z,n,n-1,&direct);uint64_t inv=dp(n,f.p-2,f.p);
        for(unsigned j=0;j<n;++j){assert(y[j]==dm(z[j],inv,f.p)&&y[j]==x[j]);++comparisons;++roundtrips;}
        dynamic_field bad=f;bad.z=1;assert(!dashi_conv_prepare(plan,n,kind,false,bad,proof,&setup));++refusals;
        bad=f;bad.p+=2;assert(!dashi_conv_prepare(plan,n,kind,false,bad,proof,&setup));++refusals;
        x[0]=f.p;y[0]=123;assert(!dashi_conv_run(plan,x,y,&warm)&&y[0]==123);++refusals;
        dashi_pock_clear(proof);
    }}
    /* Joint order larger than row storage must never be admitted as a table. */
    dynamic_field f;assert(dashi_dynamic_select_joint(16384,1000,4096,4096,&f,proof));assert(!dashi_dynamic_begin(&plan->primary,f,proof));++refusals;dashi_pock_clear(proof);
    printf("PASS plans=%u comparisons=%"PRIu64" roundtrips=%"PRIu64" refusals=%u\n",plans,comparisons,roundtrips,refusals);free(plan);free(proof);
}
#endif
