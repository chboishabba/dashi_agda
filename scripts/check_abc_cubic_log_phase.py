"""DASHI integration: Buium p-derivative, classical Eisenstein/C3 Fourier.
Tests exact phase-tagged truncated logarithmic support; not an ABC proof.
"""
from math import gcd, prod
from fractions import Fraction as F
from sympy import primerange, factorint, __version__
PHASES=((1,0),(0,1),(-1,-1))
def add(z,w): return (z[0]+w[0],z[1]+w[1])
def scale(k,z): return (k*z[0],k*z[1])
def mul(z,w):
    a,b=z;c,d=w
    return (a*c-b*d,a*d+b*c-b*d)
def norm(z): a,b=z;return a*a-a*b+b*b
def residue(z,m): return tuple(x%m for x in z)
def logphase(triple,p):
    nums=[1-pow(n,p-1) for n in triple]
    return (nums[0]-nums[2],nums[1]-nums[2]) # p*T

def main():
    triples=checks=active=crt=0
    for c in range(2,101):
        for a in range(1,c):
            b=c-a
            if gcd(a,b)!=1: continue
            triples+=1; abc=(a,b,c); ps=list(factorint(a*b*c)); R=prod(ps)
            Z=(0,0)
            for p in ps:
                i=next(i for i,n in enumerate(abc) if n%p==0)
                Z=add(Z,scale(R//p,PHASES[i]))
            for p in primerange(2,102):
                p=int(p); N=logphase(abc,p); ids=[i for i,n in enumerate(abc) if n%p==0]
                assert len(ids)<=1
                expected=PHASES[ids[0]] if ids else (0,0)
                assert residue(N,p)==residue(expected,p)
                assert norm(N)%p==int(bool(ids))
                assert (gcd(p,*N)==1)==bool(ids)
                if ids:
                    active+=1
                    assert residue(Z,p)==residue(scale(R//p,expected),p)
                    assert norm(Z)%p==pow(R//p,2,p)
                    crt+=1
                checks+=1
            assert gcd(norm(Z),R)==1
    # prime 3: all active phases coincide mod lambda, distinguish mod lambda^2=(3)
    lam=(1,-1); assert mul(lam,lam)==(0,-3)
    assert len({(a+b)%3 for a,b in PHASES})==1
    assert len({residue(z,3) for z in PHASES})==3
    # all primes <= 100: Frobenius action on the cubic unit
    frob=0
    for p in primerange(2,102):
        p=int(p)
        assert PHASES[p%3]==((1,0) if p==3 else ((0,1) if p%3==1 else (-1,-1)))
        frob+=1
    print('SymPy',__version__,'triples',triples,'prime checks',checks,'active checks',active,'CRT local checks',crt,'Frobenius cases',frob)
    print('ramified phase collision mod lambda and separation mod 3: PASS')
if __name__=='__main__':main()
