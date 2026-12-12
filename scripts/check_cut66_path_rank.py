#!/usr/bin/env python3
"""Public path-product terminal amplitude, exact rank bounds and generator controls."""
from itertools import product
from random import Random
from fractions import Fraction
from math import prod

V = ((1,1,1),(1,0,-1),(1,-2,1))
LAM = (0,1,3)
W = (2,3,1)  # 6 times reciprocal squared eigenrow norms


def hat(v):
    return tuple(sum(a*b for a,b in zip(row,v)) for row in V)


def point(terms,p,t):
    """6**d times the terminal amplitude; never materialize a field."""
    total=0
    for factors in terms:
        h=[1]
        for v,x in zip(factors,p):
            w=[W[j]*V[j][x]*hat(v)[j] for j in range(3)]
            out=[0]*(len(h)+3)
            for s,a in enumerate(h):
                for j,b in enumerate(w):
                    out[s+LAM[j]]+=a*b
            h=out
        total+=sum(a*(3-s)**t for s,a in enumerate(h))
    return total


def dense(terms,d):
    return {p:sum(prod(v[x] for v,x in zip(f,p)) for f in terms)
            for p in product(range(3),repeat=d)}


def step(a):
    out={}
    for p,x in a.items():
        y=3*x
        for i in range(len(p)):
            for q in (p[i]-1,p[i]+1):
                if 0<=q<3:
                    y-=x-a[p[:i]+(q,)+p[i+1:]]
        out[p]=y
    return out


def rank(a):
    a=[list(map(Fraction,row)) for row in a]
    n=len(a); m=len(a[0]); r=0
    for j in range(m):
        k=next((k for k in range(r,n) if a[k][j]),None)
        if k is None: continue
        a[r],a[k]=a[k],a[r]
        v=a[r][j]; a[r]=[x/v for x in a[r]]
        for k in range(r+1,n):
            v=a[k][j]
            if v: a[k]=[x-v*y for x,y in zip(a[k],a[r])]
        r+=1
        if r==n: break
    return r


def spectral_cut(terms,d,l,t):
    hv=[[hat(v) for v in f] for f in terms]
    left=list(product(range(3),repeat=l)); right=list(product(range(3),repeat=d-l))
    return [[(3-sum(LAM[i] for i in p+q))**t *
             sum(prod(v[x] for v,x in zip(f,p+q)) for f in hv)
             for q in right] for p in left]


def main():
    rng=Random(66); checks=cuts=0
    for d in range(2,7):
        for R in (1,2):
            f=[[tuple(rng.randrange(-2,3) for _ in range(3)) for _ in range(d)] for _ in range(R)]
            a=dense(f,d)
            for t in range(4):
                assert all(point(f,p,t)==6**d*x for p,x in a.items())
                checks+=len(a)
                for l in range(1,d):
                    q=rank(spectral_cut(f,d,l,t))
                    assert q<=min(3**l,3**(d-l),R*min(t+1,3*l+1,3*(d-l)+1))
                    cuts+=1
                a=step(a)
            # Existing signed-coordinate swap and reflection, on a path chart.
            swap=[[v[1],v[0],*v[2:]] for v in f]
            flip=[[v[0][::-1],*v[1:]] for v in f]
            a=dense(f,d); s=dense(swap,d); g=dense(flip,d)
            assert all(s[p]==a[(p[1],p[0],*p[2:])] and g[p]==a[(2-p[0],*p[1:])] for p in a)
            assert all(step(s)[p]==step(a)[(p[1],p[0],*p[2:])] for p in [(0,)*d,(1,)*d])
    # One product can acquire rank two after one path update.
    f=[[(1,0,0),(1,0,0)]]
    assert rank(spectral_cut(f,2,1,0))==1
    assert rank(spectral_cut(f,2,1,1))==2
    # Nonconstant product eigenmode with eigenvalue d; independent analytic value.
    for d in (12,30,60):
        f=[[(1,0,-1)]*d]; p=(0,)*d; t=32
        assert point(f,p,t)==6**d*(3-d)**t
        print(f'compact point d={d}: {3*d} input scalars, {3*d+1} coefficient slots; {3**d} fine sites not allocated')
    print(f'PASS {checks} point equalities; {cuts} exact cut-rank bounds; generator and strict-growth controls')


if __name__=='__main__':
    main()
