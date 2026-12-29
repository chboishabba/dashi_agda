"""Exact SU2 pair-deficit and C3 collective marked Fourier check."""
from fractions import Fraction as F
from itertools import product
from random import Random

Z=((F(1),F(0)),(F(0),F(1)),(F(-1),F(-1)))
zero=Z[0][0]-1,Z[0][1]
def add(x,y): return x[0]+y[0],x[1]+y[1]
def mul(x,y):
    a,b=x; c,d=y
    return a*c-b*d,a*d+b*c-b*d
def scale(a,x): return a*x[0],a*x[1]
def conj(x): return x[0]-x[1],-x[1]
def sm(xs):
    r=zero
    for x in xs: r=add(r,x)
    return r
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def unit(v):
    n=dot(v,v)
    return ((1-n)/(1+n),)+tuple(2*x/(1+n) for x in v)
def dft(v,k):
    return tuple(scale(F(1,3),sm(scale(v[r][j],Z[(-k*r)%3]) for r in range(3))) for j in range(4))
def cdot(x,y): return sm(mul(a,b) for a,b in zip(x,y))
I=(F(1),F(0),F(0),F(0))
# Pairs with two varying staples plus two fixed identity staples.
def Y(staples): return sum(1-dot(u,v) for i,u in enumerate(staples) for v in staples[i+1:])/6

def test(V):
    phases=list(product(range(3),repeat=4))
    zvals={g:scale(F(1,3),sm(scale(Y([V[i][(r+g[i])%3] for i in range(4)]+[I,I]),Z[-r%3]) for r in range(3))) for g in phases}
    coeff={q:scale(F(1,81),sm(mul(zvals[g],Z[-sum(a*b for a,b in zip(q,g))%3]) for g in phases)) for q in phases}
    count=0
    for q,c in coeff.items():
        if sum(q)%3!=1 or sum(x!=0 for x in q)>2:
            assert c==zero; count+=1
    for i in range(4):
        for j in range(i+1,4):
            q=tuple(2 if k in (i,j) else 0 for k in range(4))
            assert coeff[q]==scale(-F(1,6),cdot(dft(V[i],2),dft(V[j],2))); count+=1
    q=(2,2,1,1)
    a=(2,2,0,0); b=(0,0,2,2)
    direct=scale(F(1,81),sm(mul(mul(zvals[g],conj(zvals[g])),Z[-sum(a*b for a,b in zip(q,g))%3]) for g in phases))
    assert direct==mul(coeff[a],conj(coeff[b])); count+=1
    assert direct==sm(mul(coeff[u],conj(coeff[tuple((x-y)%3 for x,y in zip(u,q))])) for u in phases); count+=1
    return count,direct

def main():
    rng=Random(369); count=0
    for _ in range(256):
        V=[unit(tuple(F(rng.randint(-5,5),rng.randint(1,7)) for _ in range(3))) for _ in range(6)]
        S=tuple(sum(v[j] for v in V) for j in range(4))
        assert 36-dot(S,S)==2*sum(1-dot(u,v) for i,u in enumerate(V) for v in V[i+1:]); count+=1
    for _ in range(12):
        V=[[unit(tuple(F(rng.randint(-4,4),rng.randint(1,5)) for _ in range(3))) for _ in range(3)] for i in range(4)]
        n,_=test(V); count+=n
    A=(F(3,5),F(4,5),F(0),F(0)); B=(F(3,5),-F(4,5),F(0),F(0))
    for rev in (False,True):
        V=[[A,B,I] for _ in range(4)]
        if rev: V[3]=[B,A,I]
        n,c=test(V); count+=n
        expect=F(-44*52 if rev else 44**2,36*225**2)
        assert c==(expect,F(0)); count+=1
        print('collective coefficient', 'reversed' if rev else 'aligned', c[0])
    print(f'{count} exact rational/cyclotomic assertions PASS')
if __name__=='__main__': main()
