#!/usr/bin/env python3
"""Public finite path field: exact quadratic mass of a requested prefix cylinder.
Coordinates 0,1,2 correspond to balanced path -1,0,1. No dense grid in cylinder().
"""
from itertools import product
from random import Random
from math import prod
from collections import defaultdict

V = ((1,1,1),(1,0,-1),(1,-2,1))
W = (2,3,1)
LAM = (0,1,3)


def hat(v):
    return tuple(sum(a*b for a,b in zip(row,v)) for row in V)


def cylinder(terms, prefix, t):
    """Return 6**(2*d) times mass. All terms must share depth d."""
    d = len(terms[0]); assert len(prefix)<=d
    h = [[hat(v) for v in term] for term in terms]
    powers = [(3-s)**t for s in range(3*d+1)]
    total = 0
    peak = 0
    for a in range(len(terms)):
        for b in range(a,len(terms)):
            acc = {(0,0):1}
            for i in range(d):
                u,v = h[a][i],h[b][i]
                if i<len(prefix):
                    x=prefix[i]
                    local=[(LAM[j],LAM[k],W[j]*V[j][x]*u[j]*W[k]*V[k][x]*v[k])
                           for j in range(3) for k in range(3)]
                else:
                    # Sum over the child coordinate using exact orthogonality.
                    local=[(LAM[j],LAM[j],6*W[j]*u[j]*v[j]) for j in range(3)]
                nxt=defaultdict(int)
                for (s,q),z in acc.items():
                    for j,k,w in local:
                        if w: nxt[s+j,q+k]+=z*w
                acc={key:z for key,z in nxt.items() if z}
                peak=max(peak,len(acc))
            total+=(1 if a==b else 2)*sum(z*powers[s]*powers[q] for (s,q),z in acc.items())
    return total,peak


def original_terms(d):
    # Literal existing cylinder field: 2*x0-3*x1+x2^2+4*xlast+x0*xlast-xmid^2+1.
    terms=[]
    def term(*axes):
        a=[(1,1,1)]*d
        for i,v in axes: a[i]=v
        terms.append(a)
    term((0,(-2,0,2)))
    term((1,(3,0,-3)))
    term((2,(1,0,1)))
    term((d-1,(-4,0,4)))
    term((0,(-1,0,1)),(d-1,(-1,0,1)))
    term((d//2,(-1,0,-1)))
    term()
    return terms


def dense(terms,d):
    return {p:sum(prod(v[x] for v,x in zip(f,p)) for f in terms)
            for p in product(range(3),repeat=d)}


def step(a):
    out={}
    for p,x in a.items():
        y=3*x
        for i in range(len(p)):
            for q in (p[i]-1,p[i]+1):
                if 0<=q<3: y-=x-a[p[:i]+(q,)+p[i+1:]]
        out[p]=y
    return out


def main():
    rng=Random(67); count=splits=source=0
    for d in (2,3,4,6,9):
        terms=original_terms(d) if d>=3 else [[tuple(rng.randrange(-2,3) for _ in range(3)) for _ in range(d)] for _ in range(3)]
        a=dense(terms,d)
        if d>=3:
            for p,x in a.items():
                y=tuple(v-1 for v in p)
                assert x==2*y[0]-3*y[1]+y[2]**2+4*y[-1]+y[0]*y[-1]-y[d//2]**2+1
                source+=1
        for t in range(4):
            # All prefixes for small cases, selected paths for the larger hierarchy.
            if d<=4: prefixes=[p for k in range(d+1) for p in product(range(3),repeat=k)]
            else: prefixes=[()] + [tuple(rng.randrange(3) for _ in range(k)) for k in range(1,d+1) for _ in range(2)]
            masses=defaultdict(int)
            for p,x in a.items():
                for k in range(d+1): masses[p[:k]]+=x*x
            for p in prefixes:
                got,peak=cylinder(terms,p,t)
                assert got==6**(2*d)*masses[p] and got>=0
                assert peak<=(3*d+1)**2
                count+=1
                if len(p)<d:
                    assert got==sum(cylinder(terms,p+(j,),t)[0] for j in range(3))
                    splits+=1
            a=step(a)
        print(f'd={d} exact prefix comparisons complete')
    # Fully cancelling terms: zero mass at every cylinder, not a normalized law.
    assert cylinder([[(1,1,1)], [(-1,-1,-1)]],(),2)[0]==0
    # Independent analytic nonconstant eigenmode at large depth.
    d=60; t=32; f=[[(1,0,-1)]*d]
    for k in (0,1,12,30,60):
        p=(0,)*k
        got,peak=cylinder(f,p,t)
        assert got==6**(2*d)*2**(d-k)*(3-d)**(2*t)
        if k<d: assert got==sum(cylinder(f,p+(j,),t)[0] for j in range(3))
    print(f'PASS {count} exact cylinder masses; {splits} parent-child sums; {source} source entries; 5 large-depth analytic controls and cancellation')


if __name__=='__main__':
    main()
