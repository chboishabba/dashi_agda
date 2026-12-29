#!/usr/bin/env python3
"""Exact switch-orbit and gauge-fragment controls, not a Wilson mass-gap proof."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
import sympy as S


def mul(a,b):
    w,x,y,z=a; v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)

def inv(a): return (a[0],-a[1],-a[2],-a[3])
G=tuple(tuple(s*int(i==j) for i in range(4)) for j in range(4) for s in (1,-1))
I,A,B,C=G[0],G[2],G[4],G[6]
edges=((0,1),(1,2),(2,0))

def gauge(U,g):
    return tuple(mul(mul(g[u],a),inv(g[v])) for a,(u,v) in zip(U,edges))

@lru_cache(None)
def W(U,V):
    # Finite Q8 subgroup analogue of exact Haar interface integration.
    return sum(Q(2)**sum(mul(a,inv(b))[0] for a,b in zip(U,gauge(V,h))) for h in product(G,repeat=3))/len(G)**3


def run():
    checks=0
    # Binary orbit: disjoint crossing groups allow exact independent switch bits.
    # Signs chosen so different Fourier interactions cancel in the aggregate.
    for a,b,c,d in product((Q(1,2),Q(1),Q(2)),repeat=4):
        # positive factor ratios: signed cancellation inside each crossing group
        vals=((Q(1),a*b),(Q(1),c*d))
        den=sum(vals[0][x]*vals[1][y] for x,y in product(range(2),repeat=2))
        actual=sum((-1)**(x+y)*vals[0][x]*vals[1][y] for x,y in product(range(2),repeat=2))/den
        direct=(1-a*b)/(1+a*b)*(1-c*d)/(1+c*d)
        assert actual==direct;checks+=1
        # Triangle bound obtained from the sum of absolute log-factor differences.
        upper=lambda u,v:(max(u,1/u)*max(v,1/v)-1)/(max(u,1/u)*max(v,1/v)+1)
        assert abs(actual)<=upper(a,b)*upper(c,d);checks+=1
    # Arbitrary cyclic arity: exact Fourier factorization of disjoint actions.
    t=S.Symbol('t')
    for r in (2,3,4,6):
        a=[Q(j+1,r) for j in range(r)];b=[Q((2*j+1)%r+1,r) for j in range(r)]
        for k in range(1,r):
            direct=[sum(a[i]*b[j] for i,j in product(range(r),repeat=2) if k*(i+j)%r==l) for l in range(r)]
            f=sum(S.Rational(v)*t**(k*i%r) for i,v in enumerate(a));g=sum(S.Rational(v)*t**(k*i%r) for i,v in enumerate(b))
            assert S.rem(sum(S.Rational(v)*t**i for i,v in enumerate(direct))-f*g,S.cyclotomic_poly(r,t),t)==0;checks+=1
    # Q8 actual noncommuting loop and independent fragment gauge transformations.
    U=(I,A,B);V=(C,B,A);U2=(A,B,C);V2=(I,I,A)
    for g in ((I,I,I),(A,B,C),(B,I,A),(C,A,B)):
        for X,Y in ((U,V),(U2,V2),(U,U),(V,U2)):
            assert W(gauge(X,g),Y)==W(X,Y);checks+=1
            assert W(X,gauge(Y,g))==W(X,Y);checks+=1
            assert W(X,Y)==W(Y,X);checks+=1
    for g in ((A,B,C),(B,I,A),(C,A,B)):
        # Gauge-equivalent fragment orbit has exactly zero mixed cross-ratio cost.
        assert W(U,V)*W(gauge(U,g),V2)==W(U,V2)*W(gauge(U,g),V);checks+=1
    # Raw mixed Wilson traces can give a spurious cost even at flat pure gauges.
    flat=(I,I,I);Y=gauge(flat,(I,A,B));raw=lambda X,Y:sum(mul(x,inv(y))[0] for x,y in zip(X,Y))
    assert raw(flat,flat)+raw(Y,Y)-raw(flat,Y)-raw(Y,flat)>0;checks+=1
    assert W(flat,flat)*W(Y,Y)==W(flat,Y)*W(Y,flat);checks+=1
    # Gauge orbit trace bound, exact Haar projection on the finite defining representation.
    assert tuple(sum(g[i] for g in G) for i in range(4))==(0,0,0,0);checks+=1
    for X,Y in ((U,V),(U2,V2),(flat,Y)):
        for a,b in zip(X,Y):
            assert sum(mul(a,mul(h,inv(b)))[0] for h in G)==0;checks+=1
    print(f'{checks} exact assertions PASS')

if __name__=='__main__':run()
