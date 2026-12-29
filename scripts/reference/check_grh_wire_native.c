/* Johl Brown / DASHI. Bounded original writer -> formal source fixture.
 * Test only. Uses existing discovery, replay and durable publication.
 * Build: cc -std=c11 -O2 -Wall -Wextra -Werror check_grh_wire_native.c -lgmp
 * Run in a fresh private directory. No arbitrary query or new solver. */
#include "grh_pocklington_journal.c"
int main(void){
    mpz_t q,a,lo,hi,p,c,r,e,d;mpz_inits(q,a,lo,hi,p,c,r,e,d,NULL);
    mpz_set_ui(q,2);mpz_set_ui(a,1);mpz_set_ui(lo,6);mpz_set_ui(hi,15);
    mpz_set_ui(p,7);mpz_set_ui(c,9);mpz_set_ui(r,11);mpz_set_ui(e,2);mpz_set_ui(d,3);
    pock_progression scope;assert(dashi_pock_progression_init(&scope,q,a,lo,hi));
    pock_dag *g=malloc(sizeof *g),*h=malloc(sizeof *h),*k=malloc(sizeof *k),*empty=malloc(sizeof *empty);
    unsigned char *buf=malloc(RESTART_BYTES);assert(g&&h&&k&&empty&&buf);dashi_pock_init(empty);
    assert(dashi_pock_discover(p,64,1000,64,g)&&dashi_pock_discover(r,64,1000,64,h));
    mpz_t n13,n15;mpz_inits(n13,n15,NULL);mpz_set_ui(n13,13);mpz_set_ui(n15,15);
    assert(dashi_pock_discover(n13,64,1000,64,k));
    restart_record rr[]={{RESTART_PRIME,(uint32_t)(g->len-1),p,NULL},{RESTART_STRONG,0,c,e},
      {RESTART_PRIME,(uint32_t)(h->len-1),r,NULL},{RESTART_PRIME,(uint32_t)(k->len-1),n13,NULL},{RESTART_DIVISOR,0,n15,d}};
    const pock_dag *graphs[]={g,empty,h,k,empty};proof_journal j;
    assert(dashi_journal_open(&j,"mixed.dpj1",&scope,true,0));
    for(unsigned i=0;i<5;++i){assert(dashi_journal_append(&j,graphs[i],&rr[i]));
      dashi_journal_close(&j);assert(dashi_journal_open(&j,"mixed.dpj1",&scope,false,i+1));}
    assert(!j.state.live&&j.state.count==3&&j.state.checked==5);dashi_journal_close(&j);
    dashi_pock_progression_clear(&scope);
    /* A separate original snapshot with a wide certified prime. */
    dashi_pock_clear(g);assert(mpz_set_str(p,"461168601842738790401",10)==0);
    mpz_set_ui(q,1);mpz_set_ui(a,0);mpz_sub_ui(lo,p,1);mpz_set(hi,p);
    assert(dashi_pock_discover(p,64,1000,64,g)&&dashi_pock_progression_init(&scope,q,a,lo,hi));
    restart_record wide={RESTART_PRIME,(uint32_t)(g->len-1),p,NULL};size_t len;
    assert(dashi_restart_encode(buf,RESTART_BYTES,&len,&scope,g,&wide,1));
    assert(dashi_restart_publish("wide.dpr1",buf,len,&scope,1)==PUBLISH_DURABLE);
    pock_progression checked;assert(dashi_restart_load("wide.dpr1",&scope,1,&checked));
    assert(!checked.live&&checked.checked==1&&checked.count==1);
    dashi_pock_progression_clear(&checked);dashi_pock_progression_clear(&scope);
    dashi_pock_clear(g);dashi_pock_clear(h);dashi_pock_clear(k);dashi_pock_clear(empty);
    free(g);free(h);free(k);free(empty);free(buf);mpz_clears(q,a,lo,hi,p,c,r,e,d,n13,n15,NULL);
    puts("PASS native mixed journal (5 cells, 3 primes) and wide snapshot (1 cell, 1 prime)");
}
