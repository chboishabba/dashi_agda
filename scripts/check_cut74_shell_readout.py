#!/usr/bin/env python3
"""Exact public path spectral readout: reuse tables across multipliers."""
from itertools import product
from collections import defaultdict
from fractions import Fraction as Q
from math import prod
from random import Random

V=((1,1,1),(1,0,-1),(1,-2,1)); W=(2,3,1); E=(0,1,3)

def table(f,g,p):
    z={(0,0):Q(1)}
    for i,(u,v) in enumerate(zip(f,g)):
        a=[sum(x*y for x,y in zip(row,u)) for row in V]
        b=[sum(x*y for x,y in zip(row,v)) for row in V]
        if i<len(p):
            x=p[i]; K=[(E[j],E[k],W[j]*V[j][x]*a[j]*W[k]*V[k][x]*b[k]) for j,k in product(range(3),repeat=2)]
        else:
            K=[(E[j],E[j],6*W[j]*a[j]*b[j]) for j in range(3)]
        nxt=defaultdict(Q)
        for (s,q),w in z.items():
            for j,k,c in K: nxt[s+j,q+k]+=w*c
        z={key:w for key,w in nxt.items() if w}
        assert all(0<=s<=3*(i+1) and 0<=q<=3*(i+1) and abs(s-q)<=3*min(i+1,len(p)) for s,q in z)
    return z

def read(z,h,k):
    return sum(w*h(s)*k(q) for (s,q),w in z.items())

def dense(f,h):
    d=len(f); sites=list(product(range(3),repeat=d))
    x={p:prod(f[i][v] for i,v in enumerate(p)) for p in sites}
    return dense_action(x,h)

def dense_action(x,h):
    sites=list(x)
    z={e:sum(prod(V[j][a] for j,a in zip(e,p))*x[p] for p in sites) for e in sites}
    return {p:sum(prod(W[j]*V[j][a] for j,a in zip(e,p))*z[e]*h(sum(E[j] for j in e)) for e in sites) for p in sites}

def main():
    rng=Random(74); pairs=mixtures=partitions=composition=0; asym=False
    for d in range(5):
        fs=[tuple(tuple(Q(rng.randrange(-3,4),rng.randrange(1,4)) for _ in range(3)) for _ in range(d)) for _ in range(2)]
        pref=[p for k in range(d+1) for p in product(range(3),repeat=k)]
        tabs={(i,j,p):table(f,g,p) for i,f in enumerate(fs) for j,g in enumerate(fs) for p in pref}
        hs=[lambda s:1,lambda s:(3-s)**2,lambda s:Q((-1)**s,s+1),lambda s:int(s%3==1)]
        states=[[dense(f,h) for f in fs] for h in hs]
        for a,h in enumerate(hs):
            for b,k in enumerate(hs):
                for p in pref:
                    total=0
                    for i,j in product(range(2),repeat=2):
                        v=read(tabs[i,j,p],h,k)
                        want=sum(x*states[b][j][q] for q,x in states[a][i].items() if q[:len(p)]==p)
                        assert v==want; pairs+=1; total+=v
                    want=sum(sum(x[q] for x in states[a])*sum(x[q] for x in states[b]) for q in states[a][0] if q[:len(p)]==p)
                    assert total==want; mixtures+=1
                    if a==b:
                        assert total==read(tabs[0,0,p],h,h)+2*read(tabs[0,1,p],h,h)+read(tabs[1,1,p],h,h)
                    elif read(tabs[0,1,p],h,k)!=read(tabs[1,0,p],h,k): asym=True
                    if len(p)<d:
                        assert total==sum(read(tabs[i,j,p+(x,)],h,k) for i,j,x in product(range(2),range(2),range(3))); partitions+=1
        if d<=3:
            for a,h in enumerate(hs):
                for b,k in enumerate(hs):
                    left=dense_action(states[b][0],h)
                    right=dense(fs[0],lambda s:k(s)*h(s))
                    assert all(left[p]==6**d*right[p] for p in left)
                    composition+=len(left)
        print(f'd={d} complete',flush=True)
    assert asym
    d=63; f=((1,0,-1),)*d; h=lambda s:Q((-1)**s,s+1); k=lambda s:3-s
    for p in [(),(0,)*3,(0,)*31,(0,)*63]:
        z=table(f,f,p)
        assert read(z,h,k)==6**(2*d)*2**(d-len(p))*h(d)*k(d)
    print(f'PASS {pairs} pair readouts, {mixtures} mixture readouts, {partitions} partitions, {composition} composition coordinates, mixed asymmetry and 4 depth-63 controls')

if __name__=='__main__': main()
