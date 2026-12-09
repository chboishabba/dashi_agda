/* Johl Brown / DASHI. Native consumer for a scheduled public interval.
 * EP is only a scheduling hint: this program accepts no analytic claim as
 * a prime or as complete coverage. Original fixed-width receiver retained.
 * cc -std=c11 -O2 -Wall -Wextra -Werror grh_ep_native_handoff.c -lgmp -o handoff
 */
#include "grh_progression_u64.c"
#include <stdlib.h>
#include <errno.h>
#define HANDOFF_CAP UINT64_C(1000000)
static bool parse64(const char *s,uint64_t *out){
    if(!s||!*s)return false;
    for(const char *p=s;*p;++p)if(*p<'0'||*p>'9')return false;
    errno=0;char *end;uintmax_t v=strtoumax(s,&end,10);
    if(errno||*end||v>UINT64_MAX)return false;
    *out=(uint64_t)v;return true;
}
int main(int argc,char **argv){
    uint64_t v[6];if(argc!=7)return 2;
    for(unsigned i=0;i<6;++i)if(!parse64(argv[i+1],&v[i]))return 2;
    progression_query q={v[0],v[1],v[2],v[3]};uint64_t target=v[4],budget=v[5];
    progression_state s;if(!target||budget>HANDOFF_CAP||!dashi_progression_begin(q,&s))return 2;
    p64_receipt buf[64];
    while(s.next&&s.count<target&&s.checked<budget){
        uint64_t room=budget-s.checked,needed=target-s.count;
        if(needed<room)room=needed;
        size_t cap=room<64?(size_t)room:64;
        progression_page p=dashi_progression_page(&s,buf,cap);
        if(!p.len||!dashi_progression_verify(&s,p,buf,64))return 3;
        for(size_t i=0;i<p.len;++i)if(buf[i].kind==P64_PRIME){
            if(!dashi_progression_exists(q,buf[i]))return 3;
            printf("PRIME %"PRIu64"\n",buf[i].n);
        }
    }
    const char *status=s.count>=target?"FOUND":s.next?"INCOMPLETE":"EXHAUSTED";
    printf("RESULT %s checked=%"PRIu64" primes=%"PRIu64" complete=%u\n",status,s.checked,s.count,(unsigned)(!s.next));
    return 0;
}
