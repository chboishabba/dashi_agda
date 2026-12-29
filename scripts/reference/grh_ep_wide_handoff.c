/* Johl Brown / DASHI. Wide public acquisition from an explicit interval.
 * EP schedules only; original Pocklington/DPR1 owners decide and persist.
 * Single writer, trusted directory, independently retained coverage floor.
 * Build: cc -std=c11 -O2 -Wall -Wextra -Werror grh_ep_wide_handoff.c -lgmp
 */
#include "grh_pocklington_resume.c"
#define DASHI_JOURNAL_EXTERNAL_RESTART
#include "grh_pocklington_journal.c"
#include <inttypes.h>

static bool decimal(mpz_ptr n,const char *s){
    if(!s||!*s||strlen(s)>1234)return false;
    for(const char *p=s;*p;++p)if(*p<'0'||*p>'9')return false;
    return mpz_set_str(n,s,10)==0&&mpz_sizeinbase(n,2)<=POCK_BITS;
}
static bool small(const char *s,uint64_t *out){
    if(!s||!*s)return false;
    for(const char *p=s;*p;++p)if(*p<'0'||*p>'9')return false;
    errno=0;char *end;uintmax_t v=strtoumax(s,&end,10);
    if(errno||*end||v>UINT64_MAX)return false;
    *out=(uint64_t)v;return true;
}
/* Read one immutable bounded regular-file snapshot, then replay these bytes.
 * No independently loaded cursor or second file read. */
static bool load_bytes(const char *path,unsigned char *buf,size_t *len){
    int fd=open(path,O_RDONLY|O_NOFOLLOW|O_NONBLOCK);if(fd<0)return false;
    struct stat st;bool ok=false;
    if(fstat(fd,&st)!=0||!S_ISREG(st.st_mode)||st.st_size<0||(uintmax_t)st.st_size>RESTART_BYTES)goto done;
    size_t n=(size_t)st.st_size,pos=0;
    while(pos<n){ssize_t k=read(fd,buf+pos,n-pos);if(k<0&&errno==EINTR)continue;if(k<=0)goto done;pos+=(size_t)k;}
    unsigned char extra;ssize_t k;do{k=read(fd,&extra,1);}while(k<0&&errno==EINTR);
    if(k==0){*len=n;ok=true;}
 done:close(fd);return ok;
}
/* Strong rejects are negative evidence, never a positive primality test.
 * Every positive decision must have a discovered original Pocklington DAG.
 * Discovery budgets bound probes, not elapsed time. */
static bool acquire(mpz_srcptr n,mpz_ptr e,pock_dag *g,restart_record *r,unsigned long trials,unsigned long witnesses){
    static const unsigned bases[]={2,3,5,7,11,13,17,19,23,29,31,37};
    for(size_t i=0;i<sizeof bases/sizeof *bases;++i){unsigned b=bases[i];if(mpz_cmp_ui(n,b)<=0)break;
        mpz_set_ui(e,b);if(mpz_divisible_ui_p(n,b)){*r=(restart_record){RESTART_DIVISOR,0,n,e};return true;}}
    for(size_t i=0;i<sizeof bases/sizeof *bases;++i){if(mpz_cmp_ui(n,bases[i])<=0)break;
        mpz_set_ui(e,bases[i]);if(strong_reject(n,e)){*r=(restart_record){RESTART_STRONG,0,n,e};return true;}}
    if(!dashi_pock_discover(n,DISCOVERY_TRIAL_CAP,trials,witnesses,g))return false;
    *r=(restart_record){RESTART_PRIME,(uint32_t)(g->len-1),n,NULL};return true;
}
/* Re-emit all verified prime labels from the same admitted bytes. */
static bool emit_primes(const unsigned char *bytes,size_t len,uint64_t expected_count){
    reader r={bytes,len,0};pock_dag *g=malloc(sizeof *g);if(!g)return false;dashi_pock_init(g);
    uint32_t nr,k,root;uint64_t count=0;mpz_t n,e;mpz_inits(n,e,NULL);bool ok=false;
    if(!read_graph(&r,g,&nr))goto done;
    for(uint32_t i=0;i<nr;++i){if(!get32(&r,&k)||!get_nat(&r,n))goto done;
        if(k==RESTART_PRIME){if(!get32(&r,&root)||root>=g->len||mpz_cmp(n,g->nodes[root].n))goto done;
            if(gmp_printf("PRIME %Zd\n",n)<0)goto done;
            ++count;}
        else if(!get_nat(&r,e))goto done;}
    ok=r.pos==r.len&&count==expected_count;
 done:mpz_clears(n,e,NULL);dashi_pock_clear(g);free(g);return ok;
}
/* Journal lane retains verified prime labels in its private replayed state.
 * Each new frame is verified and synced without reading older frames. */
static int run_journal(const char *path,const pock_progression *scope,bool init,uint64_t floor,uint64_t target,uint64_t budget,unsigned long trials,unsigned long witnesses){
    proof_journal j;if(!dashi_journal_open(&j,path,scope,init,floor))return 2;
    pock_dag *g=malloc(sizeof *g);if(!g){dashi_journal_close(&j);return 3;}dashi_pock_init(g);
    mpz_t e;mpz_init(e);uint64_t before=j.state.checked;const char *blocked="BUDGET";int rc=0;
    while(j.state.live&&j.state.count<target&&j.state.checked-before<budget){
        restart_record r;if(!acquire(j.state.next,e,g,&r,trials,witnesses)){blocked="CERTIFICATE";break;}
        bool ok=dashi_journal_append(&j,g,&r);dashi_pock_clear(g);
        if(!ok){if(j.poisoned){rc=4;goto done;}blocked="EXTENSION_REFUSED";break;}
    }
    for(uint64_t i=0;i<j.state.count;++i)if(gmp_printf("PRIME %Zd\n",j.primes[i])<0){rc=3;goto done;}
    const char *status=j.state.count>=target?"FOUND":j.state.live?"INCOMPLETE":"EXHAUSTED";
    printf("RESULT %s checked=%"PRIu64" primes=%"PRIu64" complete=%u new=%"PRIu64" reason=%s\n",status,j.state.checked,j.state.count,(unsigned)!j.state.live,j.state.checked-before,j.state.count>=target||!j.state.live?"NONE":blocked);
    rc=fflush(stdout)==0?0:3;
 done:mpz_clear(e);free(g);dashi_journal_close(&j);return rc;
}
int main(int argc,char **argv){
    /* init|resume|journal-init|journal-resume path q a lo hi target budget min_checked trials witnesses */
    if(argc!=12)return 2;
    bool journal_mode=!strcmp(argv[1],"journal-init")||!strcmp(argv[1],"journal-resume");
    if(!journal_mode&&strcmp(argv[1],"init")&&strcmp(argv[1],"resume"))return 2;
    bool init=!strcmp(argv[1],"init")||!strcmp(argv[1],"journal-init");const char *path=argv[2];uint64_t target,budget,floor,trials,witnesses;
    if(!small(argv[7],&target)||!small(argv[8],&budget)||!small(argv[9],&floor)||!small(argv[10],&trials)||!small(argv[11],&witnesses)||
       !target||target>RESTART_RECORDS||budget>RESTART_RECORDS||floor>RESTART_RECORDS||trials>200000||witnesses>POCK_WITNESS_CAP||(init&&floor))return 2;
    mpz_t q,a,lo,hi,e;mpz_inits(q,a,lo,hi,e,NULL);pock_progression scope,s;bool scoped=false,live=false;int rc=2;
    unsigned char *buf=NULL,*tmp=NULL;pock_dag *g=NULL;size_t len=0;const char *blocked="BUDGET";
    if(!decimal(q,argv[3])||!decimal(a,argv[4])||!decimal(lo,argv[5])||!decimal(hi,argv[6])||!dashi_pock_progression_init(&scope,q,a,lo,hi))goto done;
    scoped=true;if(journal_mode){rc=run_journal(path,&scope,init,floor,target,budget,(unsigned long)trials,(unsigned long)witnesses);goto done;}
    buf=malloc(RESTART_BYTES);tmp=malloc(RESTART_BYTES);g=malloc(sizeof *g);if(!buf||!tmp||!g){rc=3;goto done;}dashi_pock_init(g);
    if(init){struct stat st;if(lstat(path,&st)==0||errno!=ENOENT)goto done;
        if(!dashi_restart_encode(buf,RESTART_BYTES,&len,&scope,g,NULL,0)){rc=3;goto done;}
        publish_status p=dashi_restart_publish(path,buf,len,&scope,0);if(p!=PUBLISH_DURABLE){rc=p==PUBLISH_RENAMED_UNSYNCED?4:3;goto done;}}
    else if(!load_bytes(path,buf,&len))goto done;
    if(!dashi_restart_replay(buf,len,&scope,&s))goto done;
    live=true;if(s.checked<floor)goto done;
    uint64_t before=s.checked;
    while(s.live&&s.count<target&&s.checked-before<budget){
        restart_record r;if(!acquire(s.next,e,g,&r,(unsigned long)trials,(unsigned long)witnesses)){blocked="CERTIFICATE";break;}
        size_t used;bool ok=dashi_restart_extend(buf,len,&scope,s.checked,r.kind==RESTART_PRIME?g:NULL,&r,tmp,RESTART_BYTES,&used);dashi_pock_clear(g);
        if(!ok){blocked="EXTENSION_REFUSED";break;}
        pock_progression next;if(!dashi_restart_replay(tmp,used,&scope,&next)){rc=3;goto done;}
        publish_status p=dashi_restart_publish(path,tmp,used,&scope,next.checked);
        if(p!=PUBLISH_DURABLE){dashi_pock_progression_clear(&next);rc=p==PUBLISH_RENAMED_UNSYNCED?4:3;goto done;}
        dashi_pock_progression_clear(&s);s=next;unsigned char *swap=buf;buf=tmp;tmp=swap;len=used;
    }
    if(!emit_primes(buf,len,s.count)){rc=3;goto done;}
    const char *status=s.count>=target?"FOUND":s.live?"INCOMPLETE":"EXHAUSTED";
    printf("RESULT %s checked=%"PRIu64" primes=%"PRIu64" complete=%u new=%"PRIu64" reason=%s\n",status,s.checked,s.count,(unsigned)!s.live,s.checked-before,s.count>=target||!s.live?"NONE":blocked);
    rc=fflush(stdout)==0?0:3;
 done:if(live)dashi_pock_progression_clear(&s);if(scoped)dashi_pock_progression_clear(&scope);
    /* acquire either leaves g untouched on failure or returns owned nodes;
     * the only successful acquire is cleared immediately after extension. */
    free(g);free(buf);free(tmp);mpz_clears(q,a,lo,hi,e,NULL);return rc;
}
