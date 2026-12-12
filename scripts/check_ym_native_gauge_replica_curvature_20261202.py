#!/usr/bin/env python3
"""Exact finite nonabelian midpoint chart and bare-swap obstruction controls.
No continuous SU(N) or continuum acceptance claim.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from random import Random

G = tuple(permutations(range(3)))
I = (0, 1, 2)
def mul(a, b): return tuple(a[b[i]] for i in range(3))
def inv(a): return tuple(a.index(i) for i in range(3))
def conj(a,b): return mul(mul(a,b),inv(a))
def trace(a): return sum(a[i] == i for i in range(3))

def star_chart():
    # r0 -> m0 -> r1, r1 -> m1 -> r0; spectator m0 -> m1.
    counts = Counter(); original = defaultdict(int); reduced = defaultdict(int)
    checks = 0
    def weight(u,v,x,y,s):
        return (1+trace(mul(mul(u,v),mul(x,y)))) * (1+trace(mul(mul(v,x),inv(s))))
    for u,v,x,y,s in product(G,repeat=5):
        w,z,t = mul(u,v),mul(x,y),mul(mul(u,s),inv(x))
        assert (mul(inv(u),w),mul(inv(x),z),mul(mul(inv(u),t),x))==(v,y,s); checks+=1
        assert mul(u,inv(u))==I and mul(x,inv(x))==I; checks+=1
        assert mul(mul(w,I),z)==mul(mul(u,v),mul(x,y)); checks+=1
        assert mul(w,inv(t))==conj(u,mul(mul(v,x),inv(s))); checks+=1
        assert weight(u,v,x,y,s)==weight(I,w,I,z,t); checks+=1
        counts[w,z,t]+=1
        original[w,z]+=weight(u,v,x,y,s)
    for w,z,t in product(G,repeat=3):
        assert counts[w,z,t]==len(G)**2; checks+=1
        reduced[w,z]+=len(G)**2*weight(I,w,I,z,t)
    assert original==reduced; checks+=1
    return checks

def flat_swap():
    # Flat plaquette links from independent Haar vertex labels in S3.
    # With one link replaced from the other replica, holonomy is Haar.
    # Integer exponential surrogate w(g)=q^(3-trace(g)), q=1/8 etc.
    # Count one replica link against fixed flat original representatives.
    checks=0
    for a,b,c,d in product(G,repeat=4):
        # three positive oriented consecutive links, closing link
        p=mul(mul(a,b),c); last=inv(p)
        assert mul(p,last)==I; checks+=1
        swapped=Counter(mul(mul(mul(v,b),c),last) for v in G)
        assert swapped==Counter({v:1 for v in G}); checks+=1
    for q in [Q(1,2),Q(1,8),Q(1,64)]:
        # A flat fine copy and a Haar spectator in lifted coarse copy.
        mean_inactive=sum(q**(3-trace(g)) for g in G)/len(G)
        mean_oriented=1-mean_inactive
        assert mean_oriented >= Q(5,6)*(1-q**2); checks+=1
    return checks

def geometry():
    checks=0
    for L in (4,6,8):
        sites=list(product(range(L),repeat=4))
        def step(x,j): return tuple((v+(i==j))%L for i,v in enumerate(x))
        def first(x,j): return all(v%2==0 for v in x)
        def selected(x,j): return all(v%2==0 for i,v in enumerate(x) if i!=j)
        mids={step(x,j) for x in sites for j in range(4) if first(x,j)}
        assert len(mids)==4*(L//2)**4; checks+=1
        assert all(sum(v%2 for v in x)==1 for x in mids); checks+=1
        for x in sites:
            for i in range(4):
                for j in range(i+1,4):
                    bonds=((x,i),(step(x,i),j),(step(x,j),i),(x,j))
                    assert sum(selected(y,k) for y,k in bonds)<=2; checks+=1
    return checks

def coarse_curvature():
    rng=Random(20261202)
    def chain(*xs):
        out=I
        for x in xs: out=mul(out,x)
        return out
    checks=0
    for _ in range(4096):
        h={(x,y):rng.choice(G) for x in range(2) for y in range(3)}
        v={(x,y):rng.choice(G) for x in range(3) for y in range(2)}
        def p(x,y):
            return chain(h[x,y],v[x+1,y],inv(h[x,y+1]),inv(v[x,y]))
        def row(y): return mul(conj(h[0,y],p(1,y)),p(0,y))
        outer=chain(h[0,0],h[1,0],v[2,0],v[2,1],inv(h[1,2]),inv(h[0,2]),inv(v[0,1]),inv(v[0,0]))
        assert outer==mul(row(0),conj(v[0,0],row(1))); checks+=1
        assert 3-trace(outer)<=4*sum(3-trace(p(x,y)) for x,y in product(range(2),repeat=2)); checks+=1
    return checks

if __name__=='__main__':
    print('PASS:',star_chart(),'nonabelian chart assertions;',flat_swap(),'flat swap assertions;',geometry(),'dyadic incidence assertions;',coarse_curvature(),'coarse curvature assertions')
