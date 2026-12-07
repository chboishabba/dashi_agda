/* Johl Brown / DASHI. Exact finite-field character image of the global
 * Dirichlet group, not a complex analytic L-function evaluator.
 * Classical CRT and cyclic group Fourier transform. Auxiliary prime
 * certified by the existing Pocklington receiver. Counts < field required.
 * Build: cc -std=c11 -O2 -Wall -Wextra -Werror -DDASHI_CRT_TEST grh_character_crt_exact.c -lgmp
 */
#ifndef DASHI_CHARACTER_EXTERNAL_POCK
#include "grh_pocklington_gmp.c"
#endif
#include <string.h>
#define CRT_MAX 4096u
#define AXES 16u
#define FIELD UINT64_C(754974721)
#define GENERATOR UINT64_C(11)
typedef struct {unsigned q,n,axes,radix[AXES],gen[AXES],residue[CRT_MAX];int index[CRT_MAX];} unit_chart;
static uint64_t fpow(uint64_t a,uint64_t b){uint64_t x=1;for(;b;b>>=1,a=a*a%FIELD)if(b&1)x=x*a%FIELD;return x;}
static unsigned gcd_u(unsigned a,unsigned b){while(b){unsigned r=a%b;a=b;b=r;}return a;}
static bool field_admit(void){pock_dag g;dashi_pock_init(&g);mpz_t n;mpz_init_set_ui(n,2);bool ok=dashi_pock_append(&g,n,NULL,0,0);mpz_set_ui(n,FIELD);pock_factor f={0,24,0};ok=ok&&dashi_pock_append(&g,n,&f,1,64)&&dashi_pock_verify(&g);dashi_pock_clear(&g);mpz_clear(n);return ok&&fpow(GENERATOR,FIELD-1)==1&&fpow(GENERATOR,(FIELD-1)/2)!=1&&fpow(GENERATOR,(FIELD-1)/3)!=1&&fpow(GENERATOR,(FIELD-1)/5)!=1;}
static bool axis(unit_chart *c,unsigned m,unsigned g,unsigned order){
    if(order==1)return true;
    if(c->axes==AXES||c->n>CRT_MAX/order)return false;
    unsigned lifted=0;for(unsigned r=g;r<c->q;r+=m)if(r%(c->q/m)==1%(c->q/m)){lifted=r;break;}
    if(!lifted)return false;
    unsigned a=c->axes++;c->radix[a]=order;c->gen[a]=lifted;c->n*=order;return true;
}
static bool chart_any(unsigned q,unit_chart *c){
    if(!q||q>CRT_MAX)return false;
    memset(c,0,sizeof *c);c->q=q;c->n=1;unsigned remaining=q;
    for(unsigned p=2;p<=remaining;++p)if(remaining%p==0){unsigned m=1,k=0;while(remaining%p==0){remaining/=p;m*=p;++k;}
        if(p==2){if(k>=2&&!axis(c,m,m-1,2))return false;if(k>=3&&!axis(c,m,5,m/4))return false;}
        else{unsigned order=m-m/p,g;
            for(g=2;g<m;++g){if(gcd_u(g,m)!=1)continue;unsigned x=g,t=1;while(x!=1&&t<order){x=x*g%m;++t;}if(x==1&&t==order)break;}
            if(g==m||!axis(c,m,g,order))return false;}
    }
    for(unsigned r=0;r<q;++r)c->index[r]=-1;
    for(unsigned i=0;i<c->n;++i){unsigned r=1%q,k=i;for(unsigned a=0;a<c->axes;++a){unsigned d=k%c->radix[a];k/=c->radix[a];for(unsigned j=0;j<d;++j)r=r*c->gen[a]%q;}
        if(c->index[r]!=-1||gcd_u(r,q)!=1)return false;
        c->residue[i]=r;c->index[r]=(int)i;}
    for(unsigned r=0;r<q;++r)if((c->index[r]>=0)!=(gcd_u(r,q)==1))return false;
    return true;
}
static bool chart(unsigned q,unit_chart *c){
    if(!chart_any(q,c))return false;
    for(unsigned a=0;a<c->axes;++a)if((FIELD-1)%c->radix[a])return false;
    return true;
}
/* Separable DFT. Counts in the auxiliary field; no floating point. */
static void transform(const unit_chart *c,uint64_t *v,bool inverse){
    uint64_t row[CRT_MAX],out[CRT_MAX];unsigned stride=1;
    for(unsigned a=0;a<c->axes;++a){unsigned m=c->radix[a],block=m*stride;uint64_t w=fpow(GENERATOR,(FIELD-1)/m);if(inverse)w=fpow(w,FIELD-2);
        for(unsigned b=0;b<c->n;b+=block)for(unsigned s=0;s<stride;++s){for(unsigned j=0;j<m;++j)row[j]=v[b+s+j*stride];
            for(unsigned k=0;k<m;++k){uint64_t step=fpow(w,k),x=1,sum=0;for(unsigned j=0;j<m;++j){sum=(sum+row[j]*x)%FIELD;x=x*step%FIELD;}out[k]=sum;}
            for(unsigned k=0;k<m;++k)v[b+s+k*stride]=out[k];}stride=block;}
    if(inverse){uint64_t inv=fpow(c->n,FIELD-2);for(unsigned i=0;i<c->n;++i)v[i]=v[i]*inv%FIELD;}
}
static uint64_t char_value(const unit_chart *c,unsigned k,unsigned x){uint64_t v=1;for(unsigned a=0;a<c->axes;++a){unsigned m=c->radix[a];v=v*fpow(GENERATOR,((FIELD-1)/m)*(k%m)*(x%m)%(FIELD-1))%FIELD;k/=m;x/=m;}return v;}
/* Pullback along the actual unit reduction. Generator images determine
 * each fine frequency, including noncyclic and new-prime extensions. */
static bool inflate(const unit_chart *fine,const unit_chart *coarse,unsigned k,unsigned *out){
    if(fine->q%coarse->q||k>=coarse->n)return false;
    unsigned index=0,stride=1;for(unsigned a=0;a<fine->axes;++a){int x=coarse->index[fine->gen[a]%coarse->q];if(x<0)return false;
        uint64_t y=char_value(coarse,k,(unsigned)x),w=fpow(GENERATOR,(FIELD-1)/fine->radix[a]),v=1;unsigned t=0;while(v!=y&&t<fine->radix[a]){v=v*w%FIELD;++t;}if(t==fine->radix[a])return false;index+=t*stride;stride*=fine->radix[a];}
    *out=index;return true;
}
/* Input histogram must have verified scope; reject wrap ambiguity. */
static bool forward_counts(const unit_chart *c,const uint64_t *hist,uint64_t *out){uint64_t total=0;for(unsigned r=0;r<c->q;++r){if(hist[r]>=FIELD-total)return false;total+=hist[r];}for(unsigned i=0;i<c->n;++i)out[i]=hist[c->residue[i]];transform(c,out,false);return true;}
/* Fine unit contribution via inflated modes. Nonunits are folded
 * separately: a prime dividing Q may become a unit at the coarser q. */
static bool project(const unit_chart *fine,const unit_chart *coarse,const uint64_t *spectrum,const uint64_t *hist,uint64_t *out){
    if(fine->q%coarse->q)return false;
    uint64_t v[CRT_MAX];for(unsigned k=0;k<coarse->n;++k){unsigned j;if(!inflate(fine,coarse,k,&j))return false;v[k]=spectrum[j];}
    transform(coarse,v,true);memset(out,0,coarse->q*sizeof *out);for(unsigned i=0;i<coarse->n;++i)out[coarse->residue[i]]=v[i];
    for(unsigned r=0;r<fine->q;++r)if(fine->index[r]<0)out[r%coarse->q]+=hist[r];
    return true;
}
#ifdef DASHI_CRT_TEST
static bool oracle_prime(unsigned n){if(n<2)return false;for(unsigned d=2;d<=n/d;++d)if(n%d==0)return false;return true;}
int main(void){assert(field_admit());pock_dag g;dashi_pock_init(&g);mpz_t n;mpz_init(n);
    for(unsigned v=2;v<=500;++v){mpz_set_ui(n,v);pock_factor f[POCK_FACTORS];size_t len=0;unsigned r=v-1;for(size_t j=0;j<g.len&&r>1;++j){unsigned long p=mpz_get_ui(g.nodes[j].n);if(r%p)continue;unsigned e=0;while(r%p==0){r/=p;++e;}f[len++]=(pock_factor){j,e,0};}assert(r==1);assert(dashi_pock_append(&g,n,f,len,64)==oracle_prime(v));}
    assert(dashi_pock_verify(&g));const unsigned qs[]={1,8,9,27,135,360,1800};uint64_t counts=0,modes=0,roundtrips=0,newprime=0;
    unit_chart fine,coarse;uint64_t hist[CRT_MAX],spectrum[CRT_MAX],v[CRT_MAX],out[CRT_MAX],ref[CRT_MAX];
    for(size_t t=0;t<sizeof qs/sizeof *qs;++t){unsigned Q=qs[t];assert(chart(Q,&fine));memset(hist,0,sizeof hist);for(size_t j=0;j<g.len;++j)++hist[mpz_fdiv_ui(g.nodes[j].n,Q)];
        assert(forward_counts(&fine,hist,spectrum));memcpy(v,spectrum,fine.n*sizeof *v);transform(&fine,v,true);for(unsigned i=0;i<fine.n;++i){assert(v[i]==hist[fine.residue[i]]);++roundtrips;}
        for(unsigned q=1;q<=Q;++q)if(Q%q==0){assert(chart(q,&coarse));memset(ref,0,sizeof ref);for(unsigned i=2;i<=500;++i)if(oracle_prime(i))++ref[i%q];assert(project(&fine,&coarse,spectrum,hist,out));for(unsigned a=0;a<q;++a){assert(out[a]==ref[a]);++counts;}
            for(unsigned k=0;k<coarse.n;++k){unsigned idx;assert(inflate(&fine,&coarse,k,&idx));for(unsigned i=0;i<fine.n;++i)assert(char_value(&fine,idx,i)==char_value(&coarse,k,(unsigned)coarse.index[fine.residue[i]%q]));++modes;}
            if(q!=Q){for(unsigned p=2;p<=Q;++p)if(oracle_prime(p)&&Q%p==0&&q%p!=0){++newprime;break;}}
        }
    }
    assert(!chart(49,&fine));assert(!chart(0,&fine));assert(chart(9,&fine));memset(hist,0,sizeof hist);hist[1]=FIELD;assert(!forward_counts(&fine,hist,spectrum));assert(chart(5,&coarse));unsigned i;assert(!inflate(&fine,&coarse,0,&i));
    printf("PASS count=%llu modes=%llu roundtrip=%llu new_prime_extensions=%llu refusals=4 primes=%zu\n",(unsigned long long)counts,(unsigned long long)modes,(unsigned long long)roundtrips,(unsigned long long)newprime,g.len);
    dashi_pock_clear(&g);mpz_clear(n);return 0;
}
#endif
