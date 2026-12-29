/* Johl Brown / DASHI: extend a verified persistent prefix with a new
 * independently admitted DAG, remapping both sets of certificate edges.
 * cc -std=c11 -O2 -Wall -Wextra -Werror -DDASHI_RESUME_TEST grh_pocklington_resume.c -lgmp
 */
#include "grh_pocklington_restart.c"

/* Only called after full replay of these immutable input bytes. */
static bool read_graph(reader *r,pock_dag *g,uint32_t *nr){
    unsigned char magic[4];uint32_t count,k;mpz_t n;mpz_init(n);bool ok=false;
    if(!take(r,magic,4)||memcmp(magic,"DPR1",4))goto done;
    for(unsigned i=0;i<4;++i)if(!get_nat(r,n))goto done;
    if(!get32(r,&count)||count>POCK_NODES)goto done;
    for(uint32_t i=0;i<count;++i){if(!get_nat(r,n)||!get32(r,&k)||k>POCK_FACTORS)goto done;
        pock_node *v=&g->nodes[g->len++];mpz_init_set(v->n,n);v->len=k;
        for(uint32_t j=0;j<k;++j){uint32_t c,e,w;if(!get32(r,&c)||!get32(r,&e)||!get32(r,&w))goto done;v->factors[j]=(pock_factor){c,e,w};}}
    ok=get32(r,nr)&&*nr<=RESTART_RECORDS;
 done:mpz_clear(n);return ok;
}
/* Merge two individually verified sorted DAGs. Identical labels use the
 * old proof; children always precede their parent in both source orders. */
static bool merge_graph(const pock_dag *old,const pock_dag *extra,pock_dag *g,size_t *om,size_t *em){
    size_t i=0,j=0,ne=extra?extra->len:0;
    while(i<old->len||j<ne){
        if(g->len==POCK_NODES)return false;
        int cmp=i==old->len?1:j==ne?-1:mpz_cmp(old->nodes[i].n,extra->nodes[j].n);
        const pock_node *v;const size_t *map;size_t dst=g->len;
        if(cmp<=0){v=&old->nodes[i];map=om;om[i++]=dst;if(cmp==0)em[j++]=dst;}
        else{v=&extra->nodes[j];map=em;em[j++]=dst;}
        pock_node *w=&g->nodes[g->len++];mpz_init_set(w->n,v->n);w->len=v->len;
        for(size_t k=0;k<v->len;++k){w->factors[k]=v->factors[k];w->factors[k].child=map[v->factors[k].child];}
    }
    return !g->len||dashi_pock_verify(g);
}
static bool write_record(writer *w,const restart_record *v,uint32_t root){
    if(!v->n||!put32(w,v->kind)||!put_nat(w,v->n))return false;
    if(v->kind==RESTART_PRIME)return put32(w,root);
    return (v->kind==RESTART_DIVISOR||v->kind==RESTART_STRONG)&&v->evidence&&put_nat(w,v->evidence);
}
/* Append exactly one candidate to an admitted prefix. For a prime, root
 * refers to extra if present, otherwise to the old snapshot graph. Output
 * can alias input; failure leaves output bytes and used untouched. No
 * mutation of the admitted source DAG or previous checkpoint. */
bool dashi_restart_extend(const unsigned char *bytes,size_t len,const pock_progression *expected,uint64_t min_checked,const pock_dag *extra,const restart_record *next,unsigned char *out,size_t cap,size_t *used){
    if(!out||!used||!next||!next->n||cap>RESTART_BYTES||!cap||(extra&&next->kind!=RESTART_PRIME))return false;
    pock_progression s;if(!dashi_restart_replay(bytes,len,expected,&s))return false;
    bool eligible=s.checked>=min_checked&&can_step(&s,next->n);uint64_t before=s.checked,prior_count=s.count;dashi_pock_progression_clear(&s);if(!eligible)return false;
    if(extra&&!dashi_pock_verify(extra))return false;
    pock_dag *old=malloc(sizeof *old),*g=malloc(sizeof *g);unsigned char *tmp=malloc(cap);
    if(!old||!g||!tmp){free(old);free(g);free(tmp);return false;}dashi_pock_init(old);dashi_pock_init(g);
    reader r={bytes,len,0};uint32_t nr,k,root;size_t om[POCK_NODES],em[POCK_NODES],start;bool ok=false;
    mpz_t n,e;mpz_inits(n,e,NULL);
    if(!read_graph(&r,old,&nr)||nr>=RESTART_RECORDS||!merge_graph(old,extra,g,om,em))goto done;
    if(!dashi_restart_encode(tmp,cap,&start,expected,g,NULL,0))goto done;
    writer w={tmp,cap,start-4};if(!put32(&w,nr+1))goto done;
    for(uint32_t i=0;i<nr;++i){if(!get32(&r,&k)||!get_nat(&r,n))goto done;restart_record record={(restart_kind)k,0,n,e};root=0;
        if(k==RESTART_PRIME){if(!get32(&r,&root)||root>=old->len)goto done;root=(uint32_t)om[root];}
        else if(!get_nat(&r,e))goto done;
        if(!write_record(&w,&record,root))goto done;
    }
    if(r.pos!=r.len)goto done;
    root=0;if(next->kind==RESTART_PRIME){const pock_dag *source=extra?extra:old;if(next->root>=source->len||mpz_cmp(next->n,source->nodes[next->root].n))goto done;root=(uint32_t)(extra?em[next->root]:om[next->root]);}
    if(!write_record(&w,next,root)||!dashi_restart_replay(tmp,w.pos,expected,&s))goto done;
    bool consistent=s.checked==before+1&&s.count==prior_count+(next->kind==RESTART_PRIME);dashi_pock_progression_clear(&s);if(!consistent)goto done;
    memcpy(out,tmp,w.pos);*used=w.pos;ok=true;
 done:mpz_clears(n,e,NULL);dashi_pock_clear(old);dashi_pock_clear(g);free(old);free(g);free(tmp);return ok;
}
#ifdef DASHI_RESUME_TEST
int main(void){
    pock_dag *g=malloc(sizeof *g),*h=malloc(sizeof *h);assert(g&&h);mpz_t q,a,lo,hi,n7,n9,n11,e;mpz_inits(q,a,lo,hi,n7,n9,n11,e,NULL);
    mpz_set_ui(q,2);mpz_set_ui(a,1);mpz_set_ui(lo,6);mpz_set_ui(hi,11);mpz_set_ui(n7,7);mpz_set_ui(n9,9);mpz_set_ui(n11,11);mpz_set_ui(e,2);
    assert(dashi_pock_discover(n7,64,1000,64,g)&&dashi_pock_discover(n11,64,1000,64,h));
    pock_progression expected,s;assert(dashi_pock_progression_init(&expected,q,a,lo,hi));
    unsigned char *buf=malloc(RESTART_BYTES),*prior=malloc(RESTART_BYTES);assert(buf&&prior);size_t len,oldlen;
    restart_record r7={RESTART_PRIME,(uint32_t)(g->len-1),n7,NULL},r9={RESTART_STRONG,0,n9,e},r11={RESTART_PRIME,(uint32_t)(h->len-1),n11,NULL};
    assert(dashi_restart_encode(buf,RESTART_BYTES,&len,&expected,g,&r7,1));
    char dir[]="/tmp/dashi-resume-test.XXXXXX";assert(mkdtemp(dir));char path[128];assert(snprintf(path,sizeof path,"%s/checkpoint",dir)>0);
    assert(dashi_restart_publish(path,buf,len,&expected,1)==PUBLISH_DURABLE);
    assert(dashi_restart_load(path,&expected,1,&s)&&s.checked==1&&mpz_cmp_ui(s.next,9)==0);dashi_pock_progression_clear(&s);
    /* Reopen the bytes from the actual file rather than retaining the original RAM snapshot. */
    FILE *fp=fopen(path,"rb");assert(fp);memset(buf,0,len);assert(fread(buf,1,len,fp)==len&&fgetc(fp)==EOF&&fclose(fp)==0);
    oldlen=len;memcpy(prior,buf,len);assert(!dashi_restart_extend(buf,len,&expected,1,h,&r11,buf,RESTART_BYTES,&len)&&len==oldlen&&!memcmp(buf,prior,len));
    assert(dashi_restart_extend(buf,len,&expected,1,NULL,&r9,buf,RESTART_BYTES,&len));
    oldlen=len;memcpy(prior,buf,len);assert(!dashi_restart_extend(buf,len,&expected,2,NULL,&r11,buf,RESTART_BYTES,&len)&&len==oldlen&&!memcmp(buf,prior,len));
    assert(!dashi_restart_extend(buf,len,&expected,3,h,&r11,buf,RESTART_BYTES,&len)&&len==oldlen&&!memcmp(buf,prior,len));
    assert(!dashi_restart_extend(buf,len,&expected,2,h,&r11,buf,8,&len)&&len==oldlen&&!memcmp(buf,prior,len));
    assert(dashi_restart_extend(buf,len,&expected,2,h,&r11,buf,RESTART_BYTES,&len));
    assert(dashi_restart_publish(path,buf,len,&expected,3)==PUBLISH_DURABLE);
    assert(dashi_restart_load(path,&expected,3,&s)&&s.checked==3&&s.count==2&&!s.live);dashi_pock_progression_clear(&s);
    reader rr={buf,len,0};pock_dag *merged=malloc(sizeof *merged);assert(merged);dashi_pock_init(merged);uint32_t nr,k,root;mpz_t label;mpz_init(label);
    assert(read_graph(&rr,merged,&nr)&&nr==3&&merged->len==5&&dashi_pock_verify(merged));
    assert(get32(&rr,&k)&&k==RESTART_PRIME&&get_nat(&rr,label)&&mpz_cmp_ui(label,7)==0&&get32(&rr,&root)&&root==3&&mpz_cmp_ui(merged->nodes[root].n,7)==0);
    assert(!dashi_restart_extend(buf,len,&expected,3,h,&r11,buf,RESTART_BYTES,&len));
    assert(unlink(path)==0&&rmdir(dir)==0);printf("PASS resumed_candidates=2 total_candidates=3 prime_count=2 merged_nodes=%zu remapped_root=%u refusals=5\n",merged->len,root);
    mpz_clear(label);dashi_pock_clear(merged);free(merged);dashi_pock_progression_clear(&expected);dashi_pock_clear(g);dashi_pock_clear(h);free(g);free(h);free(buf);free(prior);mpz_clears(q,a,lo,hi,n7,n9,n11,e,NULL);
}
#endif
