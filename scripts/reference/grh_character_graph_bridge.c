/* Johl Brown / DASHI. C ABI bridge to the existing certified dynamic executor.
 * No new prime/field authority. The C++ consumer replays the exported DAG.
 * Compile separately as C11 and link the original V3 graph consumer with GMP.
 */
#include "grh_character_joint_exact.c"
/* The joint owner chooses the immutable field before graph compilation.
 * Histograms are checked independently by the graph constructor; the
 * zero histogram here is only for field/plan acquisition. */
typedef joint_consumer graph_field;
void *dashi_graph_open(unsigned Q,uint64_t bound){
    uint64_t zero[CRT_MAX]={0};return dashi_joint_open(Q,zero,bound,JP_L,true,FIELD_ATTEMPTS);
}
void dashi_graph_close(void *handle){dashi_joint_close(handle);}
uint64_t dashi_graph_prime(const void *h){return ((const graph_field*)h)->joint.p;}
unsigned dashi_graph_order(const void *h){return ((const graph_field*)h)->primary.field.order;}
unsigned dashi_graph_joint_order(const void *h){return ((const graph_field*)h)->joint.order;}
uint64_t dashi_graph_phase(const void *h,uint64_t k){return phase(&((const graph_field*)h)->primary,k);}
unsigned dashi_graph_split(const void *h,unsigned n){const graph_field *g=h;return n<=JP_N&&g->plan.rows[n].kind==JP_CT?g->plan.rows[n].split:0;}
unsigned dashi_graph_kind(const void *h,unsigned n){
    const graph_field *g=h;if(n>JP_N)return 0;
    enum jp_kind k=g->plan.rows[n].kind;return k==JP_RADER?CONV_RADER:k==JP_BLUESTEIN?CONV_BLUESTEIN:0;
}
/* Kernel handle remains owned by this immutable field and native plan.
 * Copy only the actual admitted arrays; no graph-provided scalar authority. */
const void *dashi_graph_kernel(void *h,unsigned n){
    graph_field *g=h;if(!dashi_graph_kind(h,n))return NULL;
    joint_stats s={0};return joint_kernel(g,n,g->plan.rows[n].kind,false,&s);
}
unsigned dashi_graph_kernel_length(const void *h){return ((const conv_plan*)h)->m;}
uint64_t dashi_graph_kernel_scale(const void *h){const conv_plan *p=h;return dp(p->m,p->primary.field.p-2,p->primary.field.p);}
void dashi_graph_kernel_copy(const void *h,unsigned *perm,uint64_t *chirp,uint64_t *spectrum,uint64_t *phases,unsigned *splits){
    const conv_plan *p=h;
    if(p->kind==CONV_RADER)memcpy(perm,p->permutation,p->m*sizeof *perm);
    else memcpy(chirp,p->chirp,p->n*sizeof *chirp);
    memcpy(spectrum,p->kernel,p->m*sizeof *spectrum);
    memcpy(phases,p->convolution.powers,p->m*sizeof *phases);
    memcpy(splits,p->convolution.plan.split,(p->m+1)*sizeof *splits);
}
size_t dashi_graph_nodes(const void *h){return ((const graph_field*)h)->proof.len;}
size_t dashi_graph_node(const void *h,size_t i,mpz_ptr n){const graph_field *g=h;assert(i<g->proof.len);mpz_set(n,g->proof.nodes[i].n);return g->proof.nodes[i].len;}
void dashi_graph_factor(const void *h,size_t i,size_t j,size_t *child,unsigned *exp,unsigned long *witness){const graph_field *g=h;assert(i<g->proof.len&&j<g->proof.nodes[i].len);pock_factor f=g->proof.nodes[i].factors[j];*child=f.child;*exp=f.exponent;*witness=f.witness;}
int dashi_graph_inflate(const void *h,unsigned q,unsigned k,unsigned *out){const graph_field *g=h;unit_chart c;return chart_any(q,&c)&&inflate_phase(&g->chart,&c,g->primary.field.order,k,out);}
int dashi_graph_reference(const void *h,const uint64_t *hist,uint64_t *out){const graph_field *g=h;const unit_chart *c=&g->chart;dynamic_cost cost;if(!mass_ok(&g->primary,c,hist))return 0;for(unsigned i=0;i<c->n;++i)out[i]=hist[c->residue[i]];return dynamic_transform(&g->primary,c,out,false,false,&cost);}
/* Complete public progression -> exact histogram. Scope is independently
 * supplied, and no partial count or caller-provided cursor is admitted.
 * Input bytes must be immutable during the two passes. */
int dashi_graph_histogram(const unsigned char *bytes,size_t len,uint64_t lo,uint64_t hi,unsigned Q,uint64_t *out,size_t cap){
    if(!out||!Q||Q>CRT_MAX||cap<Q||lo>hi)return 0;
    mpz_t q,a,l,h,n,e;mpz_inits(q,a,l,h,n,e,NULL);mpz_set_ui(q,1);mpz_set_ui(l,lo);mpz_set_ui(h,hi);
    pock_progression scope,s;bool ok=false,complete=false;
    if(!dashi_pock_progression_init(&scope,q,a,l,h))goto done;
    if(dashi_restart_replay(bytes,len,&scope,&s)){complete=!s.live;dashi_pock_progression_clear(&s);}dashi_pock_progression_clear(&scope);if(!complete)goto done;
    reader r={bytes,len,0};unsigned char magic[4];uint32_t nodes,k,v,nr;uint64_t bins[CRT_MAX]={0};
    if(!take(&r,magic,4))goto done;
    for(unsigned i=0;i<4;++i)if(!get_nat(&r,n))goto done;
    if(!get32(&r,&nodes))goto done;
    for(uint32_t i=0;i<nodes;++i){if(!get_nat(&r,n)||!get32(&r,&k))goto done;for(uint32_t j=0;j<k;++j)for(unsigned t=0;t<3;++t)if(!get32(&r,&v))goto done;}
    if(!get32(&r,&nr))goto done;
    for(uint32_t i=0;i<nr;++i){if(!get32(&r,&k)||!get_nat(&r,n))goto done;if(k==RESTART_PRIME){if(!get32(&r,&v))goto done;++bins[mpz_fdiv_ui(n,Q)];}else if(!get_nat(&r,e))goto done;}
    if(r.pos!=r.len)goto done;
    memcpy(out,bins,Q*sizeof *out);ok=true;
 done:mpz_clears(q,a,l,h,n,e,NULL);return ok;
}
#ifdef DASHI_GRAPH_FIXTURE
/* Bounded public test data: actual certificate/divisor receipts through 500. */
size_t dashi_graph_fixture(unsigned char *out,size_t cap,unsigned nr){
    if(nr>499)return 0;
    pock_dag *g=malloc(sizeof *g);if(!g)return 0;dashi_pock_init(g);
    mpz_t q,a,l,h,n[499],e[499];mpz_inits(q,a,l,h,NULL);mpz_set_ui(q,1);mpz_set_ui(h,500);
    restart_record rr[499];size_t used=0;unsigned initialized=0;bool valid=true;
    for(unsigned i=0;i<nr;++i){unsigned v=i+2;mpz_init_set_ui(n[i],v);mpz_init(e[i]);++initialized;
        unsigned d;for(d=2;d<=v/d&&v%d;++d){}
        if(d<=v/d){mpz_set_ui(e[i],d);rr[i]=(restart_record){RESTART_DIVISOR,0,n[i],e[i]};continue;}
        pock_factor f[POCK_FACTORS];size_t nf=0;unsigned rem=v-1;
        for(size_t j=0;j<g->len&&rem>1;++j){unsigned long p=mpz_get_ui(g->nodes[j].n);unsigned exp=0;while(rem%p==0){rem/=p;++exp;}if(exp)f[nf++]=(pock_factor){j,exp,0};}
        if(rem!=1||!dashi_pock_append(g,n[i],f,nf,64)){valid=false;break;}
        rr[i]=(restart_record){RESTART_PRIME,(uint32_t)(g->len-1),n[i],NULL};
    }
    pock_progression s;if(valid&&dashi_pock_progression_init(&s,q,a,l,h)){if(!dashi_restart_encode(out,cap,&used,&s,g,rr,nr))used=0;dashi_pock_progression_clear(&s);}
    for(unsigned i=0;i<initialized;++i)mpz_clears(n[i],e[i],NULL);
    mpz_clears(q,a,l,h,NULL);dashi_pock_clear(g);free(g);return used;
}
#endif
