from random import Random
from math import log2
P=2**64-2**32+1

def add(a,b): return tuple((x+y)%P for x,y in zip(a,b))
def mul(a,b):
    c=[0]*5
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return ((c[0]+2*c[3])%P,(c[1]+2*c[4])%P,c[2]%P)
def power(a,n):
    r=(1,0,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r

def horner(a,x):
    r=0
    for v in reversed(a):r=(r*x+v)%P
    return r

def ntt(a,w):
    n=len(a)
    if n==1:return a[:]
    e=ntt(a[::2],w*w%P);o=ntt(a[1::2],w*w%P)
    t=[pow(w,i,P)*v%P for i,v in enumerate(o)]
    return [(x+y)%P for x,y in zip(e,t)]+[(x-y)%P for x,y in zip(e,t)]

def mle(a,rs):
    a=list(a)
    for r in rs:
        k=len(a)//2
        a=[((1-r)*x+r*y)%P for x,y in zip(a[:k],a[k:])]
    return a[0]

def main():
    # Pocklington/Lucas certificate: full factorization of P-1 and generator.
    from math import gcd,prod
    factors=[2,3,5,17,257,65537]
    assert 2**32*prod(factors[1:])==P-1
    assert all(all(d%d0 for d0 in range(2,int(d**0.5)+1)) for d in factors)
    assert pow(7,P-1,P)==1
    assert all(gcd(pow(7,(P-1)//d,P)-1,P)==1 for d in factors)
    assert pow(2,(P-1)//3,P)==4294967295!=1
    u=(0,1,0)
    assert power(u,3)==(2,0,0)
    assert power(u,P)==(0,4294967295,0)
    assert power(u,P*P)==(0,18446744065119617025,0)
    assert power(u,P**3)==u
    rng=Random(1571)
    field=0
    for _ in range(128):
        a,b,c=[tuple(rng.randrange(P) for _ in range(3)) for _ in range(3)]
        assert mul(mul(a,b),c)==mul(a,mul(b,c))
        assert mul(a,add(b,c))==add(mul(a,b),mul(a,c))
        assert mul(a,power(a,P**3-2))==(1,0,0)
        assert power(add(a,b),P)==add(power(a,P),power(b,P))
        field+=1
    roots=0
    for k in range(1,33):
        w=pow(7,(P-1)//(2**k),P)
        assert pow(w,2**k,P)==1 and pow(w,2**(k-1),P)==P-1
        roots+=1
    fft=0
    for k in range(1,9):
        n=2**k;w=pow(7,(P-1)//n,P)
        a=[rng.randrange(P) for _ in range(n)]
        assert ntt(a,w)==[horner(a,pow(w,j,P)) for j in range(n)]
        fft+=n
    folds=powerforms=masked=0
    for k in range(1,8):
        for h in range(k+1):
            n=2**k;b=2**h;ell=n//b
            a=[rng.randrange(P) for _ in range(n)]
            rs=[rng.randrange(P) for _ in range(h)];x=rng.randrange(P)
            weights=[mle([int(i==j) for i in range(b)],rs) for j in range(b)]
            rows=[a[j*ell:(j+1)*ell] for j in range(b)]
            folded=[sum(weights[j]*rows[j][i] for j in range(b))%P for i in range(ell)]
            assert horner(folded,x)==sum(weights[j]*horner(rows[j],x) for j in range(b))%P
            masks=[[rng.randrange(P) for _ in range(2)] for j in range(b)]
            mf=[sum(weights[j]*masks[j][i] for j in range(b))%P for i in range(2)]
            assert horner(folded+mf,x)==sum(weights[j]*horner(rows[j]+masks[j],x) for j in range(b))%P
            masked+=1
            folds+=1
            r=[rng.randrange(P) for _ in range(k)]
            got=1
            for i,t in enumerate(reversed(r)):got=got*((1-t)+t*pow(x,2**i,P))%P
            assert got==mle([pow(x,i,P) for i in range(n)],r)
            powerforms+=1
    print(f'prime_certificate=PASS cubic_nonresidue=PASS Frobenius=PASS field_cases={field} root_orders={roots} NTT_evaluations={fft} fold_checks={folds} masked_fold_checks={masked} power_covector_checks={powerforms}')
    for k in [16,20,24]:
        for b in [2,4]:
            print(k,b,'MCA illustrative bits',192-(log2(2*10.5**5/3)+k+2.5*b))
if __name__=='__main__':main()
