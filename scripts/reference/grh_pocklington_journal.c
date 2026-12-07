/* Johl Brown / DASHI. Incremental durable proof frames on the existing
 * DPR1 codec. No saved cursor, count, or unauthenticated proof references.
 * Linux/POSIX single cooperating writer, trusted stable directory.
 * cc -std=c11 -O2 -Wall -Wextra -Werror -DDASHI_JOURNAL_TEST grh_pocklington_journal.c -lgmp
 */
#ifndef DASHI_JOURNAL_EXTERNAL_RESTART
#include "grh_pocklington_restart.c"
#endif
#include <sys/file.h>
#include <inttypes.h>
#define JOURNAL_BYTES (64u*1024u*1024u)

typedef struct {int fd;size_t used;bool poisoned;pock_progression state;mpz_t *primes;} proof_journal;
static bool journal_read(int fd,unsigned char *p,size_t n){
    while(n){ssize_t k=read(fd,p,n);if(k<0&&errno==EINTR)continue;if(k<=0)return false;p+=k;n-=(size_t)k;}return true;
}
static bool journal_length(int fd,size_t *n){unsigned char b[4];if(!journal_read(fd,b,4))return false;reader r={b,4,0};uint32_t k;if(!get32(&r,&k)||!k||k>RESTART_BYTES)return false;*n=k;return true;}
static bool journal_write_frame(int fd,const unsigned char *bytes,size_t len){unsigned char b[4];writer w={b,4,0};return len&&len<=RESTART_BYTES&&put32(&w,(uint32_t)len)&&write_all(fd,b,4)&&write_all(fd,bytes,len);}
static bool journal_parent(const char *path){
    char dir[4098];const char *slash=strrchr(path,'/');
    if(!slash)strcpy(dir,".");else{size_t k=(size_t)(slash-path);if(!k)k=1;if(k>=sizeof dir)return false;memcpy(dir,path,k);dir[k]=0;}
    int fd=open(dir,O_RDONLY|O_DIRECTORY);if(fd<0)return false;bool ok=fsync(fd)==0;close(fd);return ok;
}
/* Header is the exact empty DPR1 frame for independently supplied scope. */
static bool journal_header(const pock_progression *scope,unsigned char *buf,size_t *len){
    pock_dag *g=malloc(sizeof *g);if(!g)return false;dashi_pock_init(g);
    bool ok=dashi_restart_encode(buf,RESTART_BYTES,len,scope,g,NULL,0);free(g);return ok;
}
/* Each frame is a complete one-candidate DPR1 proof. Derive its scope from
 * the already verified state, not the incoming bytes. */
static bool journal_cell_scope(const pock_progression *s,pock_progression *cell){
    if(!s->live||s->checked>=RESTART_RECORDS)return false;
    mpz_t lo;mpz_init(lo);mpz_sub_ui(lo,s->next,1);
    bool ok=dashi_pock_progression_init(cell,s->q,s->a,lo,s->next);mpz_clear(lo);return ok;
}
static bool journal_verify_cell(const pock_progression *s,const unsigned char *bytes,size_t len,bool *prime){
    pock_progression cell,replayed;if(!journal_cell_scope(s,&cell))return false;
    bool ok=dashi_restart_replay(bytes,len,&cell,&replayed);dashi_pock_progression_clear(&cell);
    if(!ok)return false;
    ok=replayed.checked==1&&!replayed.live&&replayed.count<=1;
    if(ok)*prime=replayed.count==1;
    dashi_pock_progression_clear(&replayed);return ok;
}
/* New handles only. A failed open publishes no handle. Old complete prefixes
 * are mathematically valid; min_checked is an independent rollback floor.
 * No automatic truncation or acceptance of torn suffixes. */
bool dashi_journal_open(proof_journal *out,const char *path,const pock_progression *scope,bool create,uint64_t min_checked){
    if(!out||!path||!*path||strlen(path)>4096||min_checked>RESTART_RECORDS||(create&&min_checked))return false;
    int fd=open(path,O_RDWR|O_APPEND|O_NOFOLLOW|O_NONBLOCK|(create?(O_CREAT|O_EXCL):0),0600);if(fd<0)return false;
    bool ok=false,live=false;struct stat st;pock_progression state;size_t used=0,hsize=0;
    unsigned char *buf=malloc(RESTART_BYTES),*header=malloc(RESTART_BYTES);
    mpz_t *primes=malloc(RESTART_RECORDS*sizeof *primes);size_t prime_count=0;
    if(!buf||!header||!primes||flock(fd,LOCK_EX|LOCK_NB)!=0||fstat(fd,&st)!=0||!S_ISREG(st.st_mode)||st.st_size<0||(uintmax_t)st.st_size>JOURNAL_BYTES||!journal_header(scope,header,&hsize))goto done;
    if(!dashi_pock_progression_init(&state,scope->q,scope->a,scope->lo,scope->hi))goto done;
    live=true;
    if(create){if(!write_all(fd,(const unsigned char*)"DPJ1",4)||!journal_write_frame(fd,header,hsize)||fsync(fd)!=0||!journal_parent(path))goto done;used=8+hsize;}
    else{
        size_t size=(size_t)st.st_size,n;unsigned char magic[4];
        if(size<8||!journal_read(fd,magic,4)||memcmp(magic,"DPJ1",4)||!journal_length(fd,&n)||n!=hsize||n>size-8||!journal_read(fd,buf,n)||memcmp(buf,header,n))goto done;
        used=8+n;
        while(used<size){bool prime;if(size-used<4||!journal_length(fd,&n)||n>size-used-4||!journal_read(fd,buf,n)||!journal_verify_cell(&state,buf,n,&prime))goto done;
            if(prime)mpz_init_set(primes[prime_count++],state.next);
            step(&state,prime);used+=4+n;}
        unsigned char extra;ssize_t k;do{k=read(fd,&extra,1);}while(k<0&&errno==EINTR);if(k!=0||state.checked<min_checked)goto done;
    }
    *out=(proof_journal){fd,used,false,state,primes};primes=NULL;live=false;ok=true;
 done:if(live)dashi_pock_progression_clear(&state);if(primes){while(prime_count)mpz_clear(primes[--prime_count]);free(primes);}free(buf);free(header);if(!ok)close(fd);return ok;
}
void dashi_journal_close(proof_journal *j){close(j->fd);for(uint64_t i=0;i<j->state.count;++i)mpz_clear(j->primes[i]);free(j->primes);dashi_pock_progression_clear(&j->state);j->fd=-1;j->poisoned=true;}
/* Validate and durably append exactly one verified candidate; no old bytes
 * are read or rewritten. Any uncertain write poisons the handle. On an I/O
 * failure, callers must reopen and replay before making further claims. */
bool dashi_journal_append(proof_journal *j,const pock_dag *g,const restart_record *record){
    if(!j||j->fd<0||j->poisoned||!g||!record||!record->n||!can_step(&j->state,record->n))return false;
    pock_progression cell;if(!journal_cell_scope(&j->state,&cell))return false;
    unsigned char *buf=malloc(RESTART_BYTES);size_t len=0;bool prime=false,ok=false;struct stat st;
    if(!buf||!dashi_restart_encode(buf,RESTART_BYTES,&len,&cell,g,record,1)||!journal_verify_cell(&j->state,buf,len,&prime)||j->used>JOURNAL_BYTES-4||len>JOURNAL_BYTES-4-j->used)goto done;
    if(fstat(j->fd,&st)!=0||st.st_size<0||(uintmax_t)st.st_size!=j->used||!journal_write_frame(j->fd,buf,len)||fsync(j->fd)!=0){j->poisoned=true;goto done;}
    if(prime)mpz_init_set(j->primes[j->state.count],j->state.next);
    step(&j->state,prime);j->used+=4+len;ok=true;
 done:free(buf);dashi_pock_progression_clear(&cell);return ok;
}
#ifdef DASHI_JOURNAL_TEST
static size_t file_bytes(const char *path,unsigned char *buf,size_t cap){FILE *f=fopen(path,"rb");assert(f);size_t n=fread(buf,1,cap,f);assert(!ferror(f)&&fgetc(f)==EOF&&fclose(f)==0);return n;}
static void put_file(const char *path,const unsigned char *buf,size_t len){FILE *f=fopen(path,"wb");assert(f&&fwrite(buf,1,len,f)==len&&fclose(f)==0);}
int main(void){
    mpz_t q,a,lo,hi,n7,n9,n11,e;mpz_inits(q,a,lo,hi,n7,n9,n11,e,NULL);
    mpz_set_ui(q,2);mpz_set_ui(a,1);mpz_set_ui(lo,6);mpz_set_ui(hi,11);mpz_set_ui(n7,7);mpz_set_ui(n9,9);mpz_set_ui(n11,11);mpz_set_ui(e,2);
    pock_progression scope;assert(dashi_pock_progression_init(&scope,q,a,lo,hi));
    pock_dag *g=malloc(sizeof *g),*h=malloc(sizeof *h),*empty=malloc(sizeof *empty);assert(g&&h&&empty);dashi_pock_init(empty);
    assert(dashi_pock_discover(n7,64,1000,64,g)&&dashi_pock_discover(n11,64,1000,64,h));
    restart_record r7={RESTART_PRIME,(uint32_t)(g->len-1),n7,NULL},r9={RESTART_STRONG,0,n9,e},r11={RESTART_PRIME,(uint32_t)(h->len-1),n11,NULL};
    char dir[]="/tmp/dashi-journal.XXXXXX";assert(mkdtemp(dir));char path[128],copy[128];assert(snprintf(path,sizeof path,"%s/journal",dir)>0&&snprintf(copy,sizeof copy,"%s/copy",dir)>0);
    unsigned char *bytes=malloc(RESTART_BYTES),*prev=malloc(RESTART_BYTES);assert(bytes&&prev);proof_journal j,k;size_t bounds[4];unsigned refusals=0;
    assert(dashi_journal_open(&j,path,&scope,true,0));bounds[0]=file_bytes(path,prev,RESTART_BYTES);assert(bounds[0]==j.used);
    assert(!dashi_journal_open(&k,path,&scope,false,0));++refusals; // cooperating writer lock
    assert(!dashi_journal_append(&j,h,&r11));++refusals;assert(j.state.checked==0&&file_bytes(path,bytes,RESTART_BYTES)==bounds[0]&&!memcmp(bytes,prev,bounds[0]));
    assert(dashi_journal_append(&j,g,&r7));bounds[1]=file_bytes(path,bytes,RESTART_BYTES);assert(bounds[1]>bounds[0]&&!memcmp(bytes,prev,bounds[0]));memcpy(prev,bytes,bounds[1]);dashi_journal_close(&j);
    assert(dashi_journal_open(&j,path,&scope,false,1)&&j.state.checked==1&&j.state.count==1&&mpz_cmp_ui(j.state.next,9)==0);
    mpz_set_ui(e,1);assert(!dashi_journal_append(&j,empty,&r9));++refusals;assert(j.state.checked==1&&file_bytes(path,bytes,RESTART_BYTES)==bounds[1]&&!memcmp(bytes,prev,bounds[1]));mpz_set_ui(e,2);
    assert(dashi_journal_append(&j,empty,&r9));bounds[2]=file_bytes(path,bytes,RESTART_BYTES);assert(bounds[2]>bounds[1]&&!memcmp(bytes,prev,bounds[1]));memcpy(prev,bytes,bounds[2]);
    assert(dashi_journal_append(&j,h,&r11));bounds[3]=file_bytes(path,bytes,RESTART_BYTES);assert(bounds[3]>bounds[2]&&!memcmp(bytes,prev,bounds[2])&&j.state.checked==3&&j.state.count==2&&!j.state.live);
    assert(!dashi_journal_append(&j,h,&r11));++refusals;dashi_journal_close(&j);
    assert(dashi_journal_open(&j,path,&scope,false,3)&&j.state.checked==3&&j.state.count==2&&!j.state.live&&mpz_cmp_ui(j.primes[0],7)==0&&mpz_cmp_ui(j.primes[1],11)==0);dashi_journal_close(&j);
    size_t torn=0,valid=0;for(size_t n=0;n<=bounds[3];++n){put_file(copy,bytes,n);bool boundary=false;unsigned index=0;for(unsigned i=0;i<4;++i)if(n==bounds[i]){boundary=true;index=i;}
        bool ok=dashi_journal_open(&k,copy,&scope,false,0);assert(ok==boundary);if(ok){assert(k.state.checked==index);dashi_journal_close(&k);++valid;}else ++torn;}
    put_file(copy,bytes,bounds[1]);assert(!dashi_journal_open(&k,copy,&scope,false,2));++refusals;
    mpz_add_ui(scope.hi,scope.hi,1);assert(!dashi_journal_open(&k,path,&scope,false,0));++refusals;mpz_sub_ui(scope.hi,scope.hi,1);
    bytes[bounds[2]+4]^=1;put_file(copy,bytes,bounds[3]);assert(!dashi_journal_open(&k,copy,&scope,false,0));++refusals;
    assert(unlink(copy)==0&&unlink(path)==0&&rmdir(dir)==0);
    printf("PASS frames=3 valid_boundaries=%zu torn_refusals=%zu controls=%u bytes=%zu prime_count=2\n",valid,torn,refusals,bounds[3]);
    free(bytes);free(prev);dashi_pock_clear(g);dashi_pock_clear(h);free(g);free(h);free(empty);dashi_pock_progression_clear(&scope);mpz_clears(q,a,lo,hi,n7,n9,n11,e,NULL);
}
#endif
