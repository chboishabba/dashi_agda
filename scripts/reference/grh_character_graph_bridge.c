/* Johl Brown / DASHI. C ABI bridge to the existing certified dynamic executor.
 * No new prime/field authority. The C++ consumer replays the exported DAG.
 * Compile separately as C11 and link the original V3 graph consumer with GMP.
 */
#include "grh_character_dynamic.c"
typedef struct {dynamic_exec exec;pock_dag proof;unsigned Q;} graph_field;
void *dashi_graph_open(unsigned Q,uint64_t bound){
    unit_chart c;if(!chart_any(Q,&c))return NULL;
    graph_field *g=malloc(sizeof *g);if(!g)return NULL;dynamic_field f;
    if(!dashi_dynamic_select(chart_order(&c),bound,4096,4096,&f,&g->proof)){free(g);return NULL;}
    if(!dashi_dynamic_begin(&g->exec,f,&g->proof)){dashi_pock_clear(&g->proof);free(g);return NULL;}
    g->Q=Q;return g;
}
void dashi_graph_close(void *handle){graph_field *g=handle;if(g){dashi_pock_clear(&g->proof);free(g);}}
uint64_t dashi_graph_prime(const void *h){return ((const graph_field*)h)->exec.field.p;}
unsigned dashi_graph_order(const void *h){return ((const graph_field*)h)->exec.field.order;}
uint64_t dashi_graph_phase(const void *h,uint64_t k){return phase(&((const graph_field*)h)->exec,k);}
unsigned dashi_graph_split(const void *h,unsigned n){const graph_field *g=h;return n<=CRT_MAX?g->exec.plan.split[n]:0;}
size_t dashi_graph_nodes(const void *h){return ((const graph_field*)h)->proof.len;}
size_t dashi_graph_node(const void *h,size_t i,mpz_ptr n){const graph_field *g=h;assert(i<g->proof.len);mpz_set(n,g->proof.nodes[i].n);return g->proof.nodes[i].len;}
void dashi_graph_factor(const void *h,size_t i,size_t j,size_t *child,unsigned *exp,unsigned long *witness){const graph_field *g=h;assert(i<g->proof.len&&j<g->proof.nodes[i].len);pock_factor f=g->proof.nodes[i].factors[j];*child=f.child;*exp=f.exponent;*witness=f.witness;}
int dashi_graph_inflate(const void *h,unsigned q,unsigned k,unsigned *out){const graph_field *g=h;unit_chart f,c;return chart_any(g->Q,&f)&&chart_any(q,&c)&&inflate_phase(&f,&c,g->exec.field.order,k,out);}
int dashi_graph_reference(const void *h,const uint64_t *hist,uint64_t *out){const graph_field *g=h;unit_chart c;dynamic_cost cost;if(!chart_any(g->Q,&c)||!mass_ok(&g->exec,&c,hist))return 0;for(unsigned i=0;i<c.n;++i)out[i]=hist[c.residue[i]];return dynamic_transform(&g->exec,&c,out,false,false,&cost);}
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
