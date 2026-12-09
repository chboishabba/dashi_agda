/* Johl Brown / DASHI. Pocklington partial-factor certificate DAG.
 * Classical Pocklington criterion; GMP integer arithmetic. Positive
 * admission does not use GRH or a probable-prime test. Public arithmetic only.
 * Build: cc -std=c11 -O2 -Wall -Wextra -Werror -DDASHI_POCK_TEST grh_pocklington_gmp.c -lgmp
 */
#include <gmp.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <assert.h>
#define POCK_BITS 4096u
#define POCK_NODES 512u
#define POCK_FACTORS 64u
#define POCK_WITNESS_CAP 65536ul

typedef struct {size_t child;unsigned exponent;unsigned long witness;} pock_factor;
typedef struct {mpz_t n;size_t len;pock_factor factors[POCK_FACTORS];} pock_node;
typedef struct {pock_node nodes[POCK_NODES];size_t len;} pock_dag;
static bool bounded(mpz_srcptr n){return mpz_cmp_ui(n,2)>=0&&mpz_sizeinbase(n,2)<=POCK_BITS;}
void dashi_pock_init(pock_dag *g){g->len=0;}
void dashi_pock_clear(pock_dag *g){while(g->len)mpz_clear(g->nodes[--g->len].n);}
/* Consume factor powers by division, never materialize an unbounded power. */
static bool shape(const pock_dag *g,size_t i){
    const pock_node *v=&g->nodes[i];if(!bounded(v->n)||v->len>POCK_FACTORS)return false;
    if(i&&mpz_cmp(g->nodes[i-1].n,v->n)>=0)return false;
    if(mpz_cmp_ui(v->n,2)==0)return i==0&&v->len==0;
    if(mpz_even_p(v->n)||!v->len)return false;
    mpz_t left,F;mpz_inits(left,F,NULL);mpz_sub_ui(left,v->n,1);mpz_set_ui(F,1);
    bool ok=false;
    for(size_t j=0;j<v->len;++j){pock_factor f=v->factors[j];
        if(f.child>=i||(j&&v->factors[j-1].child>=f.child)||!f.exponent||f.exponent>mpz_sizeinbase(v->n,2))goto done;
        mpz_srcptr q=g->nodes[f.child].n;
        for(unsigned e=0;e<f.exponent;++e){if(!mpz_divisible_p(left,q))goto done;mpz_divexact(left,left,q);mpz_mul(F,F,q);}
    }
    mpz_mul(F,F,F);ok=mpz_cmp(F,v->n)>0;
 done:mpz_clears(left,F,NULL);return ok;
}
/* Independent verification of a supplied witness: no producer search. */
static bool witness_ok(mpz_srcptr n,mpz_srcptr q,unsigned long a){
    if(a<2||mpz_cmp_ui(n,a)<=0)return false;
    mpz_t A,E,R,G;mpz_inits(A,E,R,G,NULL);mpz_set_ui(A,a);mpz_sub_ui(E,n,1);
    mpz_powm(R,A,E,n);bool ok=mpz_cmp_ui(R,1)==0;
    if(ok){mpz_divexact(E,E,q);mpz_powm(R,A,E,n);mpz_sub_ui(R,R,1);mpz_gcd(G,R,n);ok=mpz_cmp_ui(G,1)==0;}
    mpz_clears(A,E,R,G,NULL);return ok;
}
bool dashi_pock_verify(const pock_dag *g){
    if(!g->len||g->len>POCK_NODES)return false;
    for(size_t i=0;i<g->len;++i){const pock_node *v=&g->nodes[i];if(!shape(g,i))return false;
        for(size_t j=0;j<v->len;++j)if(!witness_ok(v->n,g->nodes[v->factors[j].child].n,v->factors[j].witness))return false;}
    return true;
}
/* Supplied factor plan references earlier certified nodes. No factoring
 * oracle or completeness promise. Failure rolls back; never says composite. */
bool dashi_pock_append(pock_dag *g,mpz_srcptr n,const pock_factor *f,size_t len,unsigned long cap){
    if(g->len>=POCK_NODES||len>POCK_FACTORS||(len&&!f)||cap>POCK_WITNESS_CAP||!bounded(n))return false;
    if(g->len&&!dashi_pock_verify(g))return false;
    size_t i=g->len++;pock_node *v=&g->nodes[i];mpz_init_set(v->n,n);v->len=len;
    for(size_t j=0;j<len;++j){v->factors[j]=f[j];v->factors[j].witness=0;}
    if(!shape(g,i))goto fail;
    for(size_t j=0;j<len;++j){pock_factor *t=&v->factors[j];
        for(unsigned long a=2;a<=cap&&mpz_cmp_ui(n,a)>0;++a)if(witness_ok(n,g->nodes[t->child].n,a)){t->witness=a;break;}
        if(!t->witness)goto fail;
    }
    return true;
 fail:mpz_clear(v->n);--g->len;return false;
}
/* A proof-backed progression consumes each selected candidate in order.
 * Refusal/incomplete proof leaves state unchanged; no conditional passes. */
typedef struct {mpz_t q,a,lo,hi,next;uint64_t checked,count;bool live;} pock_progression;
bool dashi_pock_progression_init(pock_progression *s,mpz_srcptr q,mpz_srcptr a,mpz_srcptr lo,mpz_srcptr hi){
    if(mpz_sgn(q)<=0||mpz_sgn(lo)<0||mpz_cmp(lo,hi)>0||mpz_sizeinbase(q,2)>POCK_BITS||mpz_sizeinbase(hi,2)>POCK_BITS)return false;
    mpz_inits(s->q,s->a,s->lo,s->hi,s->next,NULL);mpz_set(s->q,q);mpz_mod(s->a,a,q);mpz_set(s->lo,lo);mpz_set(s->hi,hi);
    mpz_add_ui(s->next,lo,1);if(mpz_cmp_ui(s->next,2)<0)mpz_set_ui(s->next,2);
    mpz_t d;mpz_init(d);mpz_sub(d,s->a,s->next);mpz_mod(d,d,q);mpz_add(s->next,s->next,d);mpz_clear(d);
    s->live=mpz_cmp(s->next,hi)<=0;s->checked=s->count=0;return true;
}
void dashi_pock_progression_clear(pock_progression *s){mpz_clears(s->q,s->a,s->lo,s->hi,s->next,NULL);}
static bool can_step(const pock_progression *s,mpz_srcptr n){return s->live&&s->checked<UINT64_MAX&&mpz_cmp(s->next,n)==0;}
static void step(pock_progression *s,bool prime){++s->checked;if(prime)++s->count;mpz_add(s->next,s->next,s->q);s->live=mpz_cmp(s->next,s->hi)<=0;}
bool dashi_pock_progression_prime(pock_progression *s,const pock_dag *g,size_t root){
    if(!g->len||g->len>POCK_NODES||root>=g->len||!can_step(s,g->nodes[root].n)||!dashi_pock_verify(g))return false;
    step(s,true);return true;
}
bool dashi_pock_progression_composite(pock_progression *s,mpz_srcptr n,mpz_srcptr divisor){
    if(!can_step(s,n)||mpz_cmp_ui(divisor,1)<=0||mpz_cmp(divisor,n)>=0||!mpz_divisible_p(n,divisor))return false;
    step(s,false);return true;
}
bool dashi_pock_progression_count(const pock_progression *s,uint64_t *out){if(s->live)return false;*out=s->count;return true;}
#ifdef DASHI_POCK_TEST
static bool trial(unsigned n){if(n<2)return false;for(unsigned d=2;d<=n/d;++d)if(n%d==0)return false;return true;}
int main(void){
    pock_dag g;dashi_pock_init(&g);mpz_t n,q,a,lo,hi,x;mpz_inits(n,q,a,lo,hi,x,NULL);
    unsigned small=0,refused=0;for(unsigned v=2;v<=1000;++v){mpz_set_ui(n,v);pock_factor f[POCK_FACTORS];size_t len=0;unsigned r=v-1;
        for(size_t j=0;j<g.len&&r>1;++j){unsigned long p=mpz_get_ui(g.nodes[j].n);if(r%p)continue;unsigned e=0;while(r%p==0){r/=p;++e;}f[len++]=(pock_factor){j,e,0};}
        assert(r==1);bool ok=dashi_pock_append(&g,n,f,len,64);assert(ok==trial(v));if(ok)++small;else ++refused;
    }
    const char *wide[]={"461168601842738790401","8301034833169298227219","235740534824852689067704321","7145929705339707732730866756067132440577","23968962472124452452679193896798396925626886825787596756167719889638017835466753"};
    unsigned exps[]={64,1,80,128,256};size_t first=g.len;
    for(size_t j=0;j<5;++j){assert(mpz_set_str(n,wide[j],10)==0);pock_factor f={j==1?first:0,exps[j],0};assert(!dashi_pock_append(&g,n,&f,1,1));assert(dashi_pock_append(&g,n,&f,1,64));}
    assert(dashi_pock_verify(&g));pock_factor saved=g.nodes[first].factors[0];
    g.nodes[first].factors[0].exponent=1;assert(!dashi_pock_verify(&g));g.nodes[first].factors[0]=saved;
    g.nodes[first].factors[0].child=first;assert(!dashi_pock_verify(&g));g.nodes[first].factors[0]=saved;
    g.nodes[first].factors[0].witness=1;assert(!dashi_pock_verify(&g));g.nodes[first].factors[0]=saved;
    g.nodes[first].factors[1]=saved;g.nodes[first].len=2;assert(!dashi_pock_verify(&g));g.nodes[first].len=1;
    mpz_set(n,g.nodes[first].n);mpz_set_ui(q,2);mpz_set_ui(a,1);mpz_sub_ui(lo,n,2);mpz_add_ui(hi,n,2);
    pock_progression s;assert(dashi_pock_progression_init(&s,q,a,lo,hi));uint64_t count;
    assert(!dashi_pock_progression_count(&s,&count));assert(!dashi_pock_progression_prime(&s,&g,first+1)&&s.checked==0);
    assert(dashi_pock_progression_prime(&s,&g,first));assert(!dashi_pock_progression_prime(&s,&g,first));
    mpz_add_ui(x,n,2);mpz_set_ui(a,2);assert(!dashi_pock_progression_composite(&s,x,a)&&s.checked==1);
    mpz_set_ui(a,13);assert(dashi_pock_progression_composite(&s,x,a));assert(dashi_pock_progression_count(&s,&count)&&count==1&&s.checked==2);
    dashi_pock_progression_clear(&s);assert(dashi_pock_verify(&g));
    printf("PASS small_primes=%u small_refusals=%u wide=5 nodes=%zu mutations=4 wide_progression=2\n",small,refused,g.len);
    dashi_pock_clear(&g);mpz_clears(n,q,a,lo,hi,x,NULL);return 0;
}
#endif
