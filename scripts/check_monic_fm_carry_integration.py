"""Cross-check the original inverse monomial routine with direct carry replay.
Run against check_monic_fm_pullback on the branch. An extracted function can
be supplied for offline testing; this is not full FM column replay.
"""
from itertools import product
from math import comb, factorial
from random import Random
from types import SimpleNamespace

def check(monomial_fibre):
    rng=Random(369);checks=0;stats={}
    for N in (1,2,3):
        for _ in range(80):
            m=(rng.randrange(2,8),rng.randrange(2,8));u=({(0,0):rng.choice([1,5,25])},{(rng.randrange(1,5),0):rng.choice([1,5,25])})
            B=SimpleNamespace(m=m,n=2,u=u,N=N,out=5**N)
            V=tuple(tuple(rng.randrange(3) for _ in range(2)) for _ in range(2));upper=(5,5);lower=(0,0)
            shift=(rng.randrange(4),rng.randrange(4));pd=(rng.randrange(3),rng.randrange(3));coef=rng.choice([1,5,25,3])
            out=tuple(rng.randrange(k) for k in m);ap=tuple(a+rng.randrange(3) for a in pd);target=((),out,ap)
            def forward(e):
                raw=[shift[i]+sum(V[j][i]*e[j] for j in range(2)) for i in range(2)];c=coef
                for i in (1,0):
                    t,b=divmod(raw[i],m[i]);j=ap[i]-pd[i]
                    if b!=out[i] or j>t:return 0
                    ex,uc=next(iter(u[i].items()));c*=comb(t,j)*factorial(j)*comb(pd[i]+j,j)*uc**(t-j)
                    raw=[a+(t-j)*k for a,k in zip(raw,ex)]
                return c%B.out
            expected={e for e in product(range(6),repeat=2) if forward(e)}
            found=set(monomial_fibre(B,V,upper,lower,shift,pd,target,coef,stats))
            assert expected<=found
            assert {e for e in found if forward(e)}==expected;checks+=1
    print('PASS',checks,'triangular inverse/forward replay controls',stats)
if __name__=='__main__':
    from check_monic_fm_pullback import monomial_fibre
    check(monomial_fibre)
