/* Johl Brown / DASHI: canonical proof transcript and bounded dependency discovery.
 * Reuses the existing Pocklington DAG and strict progression receiver.
 * No GRH, probable-prime promotion, or trusted serialized cursor.
 * cc -std=c11 -O2 -Wall -Wextra -Werror -DDASHI_RESTART_TEST grh_pocklington_restart.c -lgmp
 */
#define _POSIX_C_SOURCE 200809L
#include "grh_pocklington_gmp.c"
#include <string.h>
#include <stdlib.h>
#include <limits.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <errno.h>
#define RESTART_BYTES (4u*1024u*1024u)
#define RESTART_RECORDS 8192u
#define DISCOVERY_DEPTH 64u
#define DISCOVERY_TRIAL_CAP 65536ul

typedef struct {const unsigned char *p;size_t len,pos;} reader;
typedef struct {unsigned char *p;size_t cap,pos;} writer;
static bool emit(writer *w,const void *p,size_t n){if(n>w->cap-w->pos)return false;memcpy(w->p+w->pos,p,n);w->pos+=n;return true;}
static bool take(reader *r,void *p,size_t n){if(n>r->len-r->pos)return false;memcpy(p,r->p+r->pos,n);r->pos+=n;return true;}
static bool put32(writer *w,uint32_t x){unsigned char a[4];for(unsigned i=0;i<4;++i)a[i]=(unsigned char)(x>>(24-8*i));return emit(w,a,4);}
static bool get32(reader *r,uint32_t *x){unsigned char a[4];if(!take(r,a,4))return false;*x=0;for(unsigned i=0;i<4;++i)*x=(*x<<8)|a[i];return true;}
static bool put_nat(writer *w,mpz_srcptr n){unsigned char buf[POCK_BITS/8];size_t k=0;if(mpz_sgn(n)<0||mpz_sizeinbase(n,2)>POCK_BITS)return false;mpz_export(buf,&k,1,1,1,0,n);return put32(w,(uint32_t)k)&&emit(w,buf,k);}
static bool get_nat(reader *r,mpz_ptr n){uint32_t k;unsigned char buf[POCK_BITS/8];if(!get32(r,&k)||k>sizeof buf||!take(r,buf,k)||(k&&buf[0]==0))return false;mpz_import(n,k,1,1,1,0,buf);return true;}
/* Strong rejection is unconditional by Fermat and the prime-field roots of unity. */
static bool strong_reject(mpz_srcptr n,mpz_srcptr a){
    if(mpz_cmp_ui(n,3)<0||mpz_even_p(n)||mpz_cmp_ui(a,1)<=0||mpz_cmp(a,n)>=0)return false;
    mpz_t d,m,x;mpz_inits(d,m,x,NULL);mpz_sub_ui(m,n,1);mp_bitcnt_t s=mpz_scan1(m,0);mpz_fdiv_q_2exp(d,m,s);mpz_powm(x,a,d,n);
    bool pass=mpz_cmp_ui(x,1)==0||mpz_cmp(x,m)==0;
    for(mp_bitcnt_t j=1;!pass&&j<s;++j){mpz_mul(x,x,x);mpz_mod(x,x,n);if(mpz_cmp(x,m)==0)pass=true;else if(mpz_cmp_ui(x,1)==0)break;}
    mpz_clears(d,m,x,NULL);return !pass;
}
typedef enum {RESTART_PRIME=1,RESTART_DIVISOR=2,RESTART_STRONG=3} restart_kind;
typedef struct {restart_kind kind;uint32_t root;mpz_srcptr n,evidence;} restart_record;
/* Serialize a complete prefix of receipts, not counters or a continuation claim.
 * Certificate graph is immutable within this snapshot. The reader checks it. */
bool dashi_restart_encode(unsigned char *out,size_t capacity,size_t *used,const pock_progression *scope,const pock_dag *g,const restart_record *records,size_t nr){
    if(!out||!used||capacity>RESTART_BYTES||nr>RESTART_RECORDS||(nr&&!records)||g->len>POCK_NODES||(g->len&&!dashi_pock_verify(g)))return false;
    writer w={out,capacity,0};if(!emit(&w,"DPR1",4)||!put_nat(&w,scope->q)||!put_nat(&w,scope->a)||!put_nat(&w,scope->lo)||!put_nat(&w,scope->hi)||!put32(&w,(uint32_t)g->len))return false;
    for(size_t i=0;i<g->len;++i){const pock_node *v=&g->nodes[i];if(!put_nat(&w,v->n)||!put32(&w,(uint32_t)v->len))return false;for(size_t j=0;j<v->len;++j){pock_factor f=v->factors[j];if(f.witness>UINT32_MAX||!put32(&w,(uint32_t)f.child)||!put32(&w,f.exponent)||!put32(&w,(uint32_t)f.witness))return false;}}
    if(!put32(&w,(uint32_t)nr))return false;
    for(size_t i=0;i<nr;++i){const restart_record *v=&records[i];if(!v->n||!put32(&w,v->kind)||!put_nat(&w,v->n))return false;if(v->kind==RESTART_PRIME){if(!put32(&w,v->root))return false;}else if(v->kind==RESTART_DIVISOR||v->kind==RESTART_STRONG){if(!v->evidence||!put_nat(&w,v->evidence))return false;}else return false;}
    *used=w.pos;return true;
}
/* Expected scope is independently initialized by the caller. On success the
 * returned state owns initialized GMP values; on refusal out is untouched.
 * No saved cursor/counter is ever deserialized. A shorter valid prefix may
 * replay, so callers needing anti-rollback must retain an external anchor. */
bool dashi_restart_replay(const unsigned char *bytes,size_t len,const pock_progression *expected,pock_progression *out){
    if(!bytes||!out||out==expected||len>RESTART_BYTES)return false;
    reader r={bytes,len,0};unsigned char magic[4];uint32_t count,k,kind,root;bool ok=false,live=false;
    pock_dag *g=malloc(sizeof *g);if(!g)return false;dashi_pock_init(g);
    pock_progression s;mpz_t n,e;mpz_inits(n,e,NULL);
    if(!take(&r,magic,4)||memcmp(magic,"DPR1",4))goto done;
    mpz_srcptr scope[]={expected->q,expected->a,expected->lo,expected->hi};
    for(unsigned i=0;i<4;++i)if(!get_nat(&r,n)||mpz_cmp(n,scope[i]))goto done;
    if(!get32(&r,&count)||count>POCK_NODES)goto done;
    for(uint32_t i=0;i<count;++i){if(!get_nat(&r,n)||!get32(&r,&k)||k>POCK_FACTORS)goto done;pock_node *v=&g->nodes[g->len++];mpz_init_set(v->n,n);v->len=k;
        for(uint32_t j=0;j<k;++j){uint32_t child,exponent,witness;if(!get32(&r,&child)||!get32(&r,&exponent)||!get32(&r,&witness))goto done;v->factors[j]=(pock_factor){child,exponent,witness};}}
    if(g->len&&!dashi_pock_verify(g))goto done;
    if(!dashi_pock_progression_init(&s,scope[0],scope[1],scope[2],scope[3]))goto done;
    live=true;if(!get32(&r,&count)||count>RESTART_RECORDS)goto done;
    for(uint32_t i=0;i<count;++i){if(!get32(&r,&kind)||!get_nat(&r,n)||!can_step(&s,n))goto done;
        if(kind==RESTART_PRIME){if(!get32(&r,&root)||root>=g->len||mpz_cmp(n,g->nodes[root].n))goto done;step(&s,true);}
        else if(kind==RESTART_DIVISOR){if(!get_nat(&r,e)||!dashi_pock_progression_composite(&s,n,e))goto done;}
        else if(kind==RESTART_STRONG){if(!get_nat(&r,e)||!strong_reject(n,e))goto done;step(&s,false);}
        else goto done;
    }
    if(r.pos!=r.len)goto done;
    *out=s;live=false;ok=true;
 done:if(live)dashi_pock_progression_clear(&s);mpz_clears(n,e,NULL);dashi_pock_clear(g);free(g);return ok;
}
/* Linux/POSIX local checkpoint publication: replay first, write a fresh
 * same-directory file, fsync file, rename, fsync parent. A failed parent
 * fsync after rename is a distinct uncertain-durability result. */
typedef enum {PUBLISH_REFUSED,PUBLISH_RENAMED_UNSYNCED,PUBLISH_DURABLE} publish_status;
static bool write_all(int fd,const unsigned char *b,size_t n){while(n){ssize_t k=write(fd,b,n);if(k<0&&errno==EINTR)continue;if(k<=0)return false;b+=k;n-=(size_t)k;}return true;}
publish_status dashi_restart_publish(const char *path,const unsigned char *bytes,size_t len,const pock_progression *expected,uint64_t min_checked){
    if(!path||!*path||strlen(path)>4096)return PUBLISH_REFUSED;
    pock_progression s;if(!dashi_restart_replay(bytes,len,expected,&s))return PUBLISH_REFUSED;
    bool fresh=s.checked>=min_checked;dashi_pock_progression_clear(&s);if(!fresh)return PUBLISH_REFUSED;
    char tmp[4120],dir[4098];size_t plen=strlen(path);memcpy(tmp,path,plen);strcpy(tmp+plen,".tmp.XXXXXX");
    const char *slash=strrchr(path,'/');if(!slash)strcpy(dir,".");else{size_t k=(size_t)(slash-path);if(!k)k=1;memcpy(dir,path,k);dir[k]=0;}
    int parent=open(dir,O_RDONLY|O_DIRECTORY);if(parent<0)return PUBLISH_REFUSED;
    int fd=mkstemp(tmp);if(fd<0){close(parent);return PUBLISH_REFUSED;}
    bool ok=write_all(fd,bytes,len)&&fsync(fd)==0;if(close(fd)!=0)ok=false;
    if(!ok||rename(tmp,path)!=0){unlink(tmp);close(parent);return PUBLISH_REFUSED;}
    ok=fsync(parent)==0;close(parent);return ok?PUBLISH_DURABLE:PUBLISH_RENAMED_UNSYNCED;
}
bool dashi_restart_load(const char *path,const pock_progression *expected,uint64_t min_checked,pock_progression *out){
    if(!path||!out||out==expected)return false;
    int fd=open(path,O_RDONLY|O_NOFOLLOW|O_NONBLOCK);if(fd<0)return false;
    struct stat st;bool ok=false;unsigned char *buf=NULL;
    if(fstat(fd,&st)!=0||!S_ISREG(st.st_mode)||st.st_size<0||(uintmax_t)st.st_size>RESTART_BYTES)goto done;
    size_t len=(size_t)st.st_size,pos=0;buf=malloc(len?len:1);if(!buf)goto done;
    while(pos<len){ssize_t k=read(fd,buf+pos,len-pos);if(k<0&&errno==EINTR)continue;if(k<=0)goto done;pos+=(size_t)k;}
    unsigned char extra;ssize_t k;do{k=read(fd,&extra,1);}while(k<0&&errno==EINTR);if(k!=0)goto done;
    pock_progression s;if(!dashi_restart_replay(buf,len,expected,&s))goto done;
    if(s.checked<min_checked){dashi_pock_progression_clear(&s);goto done;}
    *out=s;ok=true;
 done:free(buf);close(fd);return ok;
}
/* Discover a fresh certificate dependency closure under a shared trial budget.
 * Stop factoring n-1 as soon as the candidate factor product exceeds sqrt(n).
 * A remaining large cofactor is only a candidate, never an assumed prime.
 * Sort the dependency closure and replay the original append verifier. */
typedef struct {mpz_t labels[POCK_NODES];size_t len;unsigned long trials,limit;} discovery;
static bool enough(mpz_srcptr F,mpz_srcptr n,mpz_ptr tmp){mpz_mul(tmp,F,F);return mpz_cmp(tmp,n)>0;}
static bool collect(discovery *d,mpz_srcptr n,unsigned depth){
    if(depth>=DISCOVERY_DEPTH||!bounded(n))return false;
    for(size_t i=0;i<d->len;++i)if(!mpz_cmp(d->labels[i],n))return true;
    if(d->len==POCK_NODES)return false;
    if(mpz_cmp_ui(n,2)==0){mpz_init_set(d->labels[d->len++],n);return true;}
    if(mpz_even_p(n))return false;
    mpz_t rem,F,tmp,q;mpz_inits(rem,F,tmp,q,NULL);mpz_sub_ui(rem,n,1);mpz_set_ui(F,1);bool ok=false;
    for(unsigned long t=2;t<=d->limit&&!enough(F,n,tmp)&&mpz_cmp_ui(rem,1)>0;++t){
        if(!d->trials)goto done;
        --d->trials;if(!mpz_divisible_ui_p(rem,t))continue;
        mpz_set_ui(q,t);if(!collect(d,q,depth+1))goto done;
        do{mpz_divexact_ui(rem,rem,t);mpz_mul_ui(F,F,t);}while(mpz_divisible_ui_p(rem,t));
    }
    if(!enough(F,n,tmp)&&mpz_cmp_ui(rem,1)>0){if(!collect(d,rem,depth+1))goto done;mpz_mul(F,F,rem);}
    if(!enough(F,n,tmp)||d->len==POCK_NODES)goto done;
    mpz_init_set(d->labels[d->len++],n);ok=true;
 done:mpz_clears(rem,F,tmp,q,NULL);return ok;
}
/* Fresh output only; caller owns returned DAG on success. Failure leaves out
 * untouched. Budget bounds divisor probes, not wall time or all GMP work. */
bool dashi_pock_discover(mpz_srcptr n,unsigned long trial_limit,unsigned long trials,unsigned long witness_cap,pock_dag *out){
    if(!out||trial_limit>DISCOVERY_TRIAL_CAP||witness_cap>POCK_WITNESS_CAP)return false;
    discovery d={.len=0,.trials=trials,.limit=trial_limit};pock_dag *g=malloc(sizeof *g);if(!g)return false;dashi_pock_init(g);
    bool ok=false;if(!collect(&d,n,0))goto done;
    for(size_t i=1;i<d.len;++i)for(size_t j=i;j&&mpz_cmp(d.labels[j-1],d.labels[j])>0;--j)mpz_swap(d.labels[j-1],d.labels[j]);
    for(size_t i=0;i<d.len;++i){pock_factor f[POCK_FACTORS];size_t nf=0;mpz_t rem,F,tmp;mpz_inits(rem,F,tmp,NULL);mpz_sub_ui(rem,d.labels[i],1);mpz_set_ui(F,1);
        for(size_t j=0;j<g->len&&!enough(F,d.labels[i],tmp)&&nf<POCK_FACTORS;++j){unsigned exp=0;while(mpz_divisible_p(rem,g->nodes[j].n)){mpz_divexact(rem,rem,g->nodes[j].n);mpz_mul(F,F,g->nodes[j].n);++exp;}if(exp)f[nf++]=(pock_factor){j,exp,0};}
        mpz_clears(rem,F,tmp,NULL);if(!dashi_pock_append(g,d.labels[i],f,nf,witness_cap))goto done;
    }
    if(!g->len||mpz_cmp(g->nodes[g->len-1].n,n)||!dashi_pock_verify(g))goto done;
    *out=*g;g->len=0;ok=true;
 done:for(size_t i=0;i<d.len;++i)mpz_clear(d.labels[i]);dashi_pock_clear(g);free(g);return ok;
}
#ifdef DASHI_RESTART_TEST
static bool oracle(unsigned n){if(n<2)return false;for(unsigned d=2;d<=n/d;++d)if(n%d==0)return false;return true;}
int main(void){
    pock_dag *g=malloc(sizeof *g);assert(g);mpz_t n,q,a,lo,hi,x,e;mpz_inits(n,q,a,lo,hi,x,e,NULL);unsigned primes=0,refused=0;
    for(unsigned i=2;i<=1000;++i){mpz_set_ui(n,i);bool ok=dashi_pock_discover(n,64,10000,64,g);assert(ok==oracle(i));if(ok){assert(dashi_pock_verify(g));dashi_pock_clear(g);++primes;}else ++refused;}
    mpz_set_str(n,"8301034833169298227219",10);assert(!dashi_pock_discover(n,2,0,64,g));assert(dashi_pock_discover(n,65536,200000,64,g));assert(dashi_pock_verify(g));size_t wide_nodes=g->len;assert(wide_nodes>=3);dashi_pock_clear(g);
    mpz_set_str(n,"461168601842738790401",10);assert(dashi_pock_discover(n,2,10,64,g));
    mpz_set_ui(q,2);mpz_set_ui(a,1);mpz_sub_ui(lo,n,2);mpz_add_ui(hi,n,2);mpz_add_ui(x,n,2);mpz_set_ui(e,13);
    pock_progression expected,s;assert(dashi_pock_progression_init(&expected,q,a,lo,hi));
    restart_record rr[]={{RESTART_PRIME,(uint32_t)(g->len-1),n,NULL},{RESTART_DIVISOR,0,x,e}};
    unsigned char *buf=malloc(RESTART_BYTES);assert(buf);size_t len;
    for(size_t k=0;k<=2;++k){assert(dashi_restart_encode(buf,RESTART_BYTES,&len,&expected,g,rr,k));assert(dashi_restart_replay(buf,len,&expected,&s));assert(s.checked==k&&s.count==(k?1:0)&&s.live==(k<2));dashi_pock_progression_clear(&s);}
    size_t trunc=0;for(size_t k=0;k<len;++k){assert(!dashi_restart_replay(buf,k,&expected,&s));++trunc;}
    buf[len]=0;assert(!dashi_restart_replay(buf,len+1,&expected,&s));buf[0]^=1;assert(!dashi_restart_replay(buf,len,&expected,&s));buf[0]^=1;
    mpz_add_ui(expected.hi,expected.hi,1);assert(!dashi_restart_replay(buf,len,&expected,&s));mpz_sub_ui(expected.hi,expected.hi,1);
    rr[0].root=0;assert(dashi_restart_encode(buf,RESTART_BYTES,&len,&expected,g,rr,2));assert(!dashi_restart_replay(buf,len,&expected,&s));rr[0].root=(uint32_t)(g->len-1);
    mpz_set_ui(e,2);assert(dashi_restart_encode(buf,RESTART_BYTES,&len,&expected,g,rr,2));assert(!dashi_restart_replay(buf,len,&expected,&s));
    rr[1].kind=RESTART_STRONG;assert(dashi_restart_encode(buf,RESTART_BYTES,&len,&expected,g,rr,2));assert(dashi_restart_replay(buf,len,&expected,&s));assert(!s.live&&s.count==1);dashi_pock_progression_clear(&s);
    rr[0].kind=RESTART_STRONG;rr[0].evidence=e;assert(dashi_restart_encode(buf,RESTART_BYTES,&len,&expected,g,rr,2));assert(!dashi_restart_replay(buf,len,&expected,&s));
    rr[0].kind=RESTART_PRIME;rr[0].evidence=NULL;
    assert(dashi_restart_encode(buf,RESTART_BYTES,&len,&expected,g,rr,2));
    char dir[]="/tmp/dashi-restart-test.XXXXXX";assert(mkdtemp(dir));char path[128];assert(snprintf(path,sizeof path,"%s/checkpoint",dir)>0);
    assert(dashi_restart_publish(path,buf,len,&expected,2)==PUBLISH_DURABLE);
    assert(dashi_restart_load(path,&expected,2,&s)&&s.checked==2&&s.count==1&&!s.live);dashi_pock_progression_clear(&s);
    assert(dashi_restart_encode(buf,RESTART_BYTES,&len,&expected,g,rr,1));
    assert(dashi_restart_publish(path,buf,len,&expected,2)==PUBLISH_REFUSED);
    assert(dashi_restart_load(path,&expected,2,&s)&&s.checked==2);dashi_pock_progression_clear(&s);
    assert(dashi_restart_publish(path,buf,len,&expected,1)==PUBLISH_DURABLE);
    assert(!dashi_restart_load(path,&expected,2,&s));assert(dashi_restart_load(path,&expected,1,&s)&&s.live&&s.checked==1);dashi_pock_progression_clear(&s);
    assert(unlink(path)==0&&rmdir(dir)==0);
    free(buf);dashi_pock_progression_clear(&expected);dashi_pock_clear(g);free(g);mpz_clears(n,q,a,lo,hi,x,e,NULL);
    printf("PASS primes=%u refusals=%u wide_dependencies=%zu prefix_replays=3 truncated=%zu strong_replay=1 invalid_controls=6 disk_controls=6\n",primes,refused,wide_nodes,trunc);
}
#endif
