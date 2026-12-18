#!/usr/bin/env python3
"""Exact finite geometry/majorant controls; not Wilson integration."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb
from random import Random
checks=0
def check(ok):
    global checks
    assert ok
    checks+=1

# Original periodic plaquette incidence, even non-dyadic rectangles.
for sides in [(4,4,4,4),(6,4,4,4),(6,6,4,4),(6,6,6,6)]:
    v=1
    for L in sides: v*=L
    sites=list(product(*(range(L) for L in sides)))
    def shift(x,i):
        y=list(x); y[i]=(y[i]+1)%sides[i]; return tuple(y)
    incident={}
    for x in sites:
        for i,j in combinations(range(4),2):
            p=(x,i,j)
            for e in [(x,i),(x,j),(shift(x,i),j),(shift(x,j),i)]:
                incident.setdefault(e,[]).append(p)
    check(len(incident)==4*v)
    adj={}
    for ps in incident.values():
        check(len(ps)==6)
        for p in ps: adj.setdefault(p,set()).update(q for q in ps if q!=p)
    check(len(adj)==6*v)
    for p,ns in adj.items(): check(len(ns)<=20)
    check((3*v+1)-3*(sides[0]-1)*(v//sides[0])==3*(v//sides[0])+1)
    for i,j in combinations(range(4),2):
        transverse=[k for k in range(4) if k not in (i,j)]
        for par in product(range(2),repeat=2):
            counts={}
            for x in sites:
                y=list(x)
                for k,t in zip(transverse,par): y[k]=(x[k]+((t-x[k])%2))%sides[k]
                y=tuple(y); counts[y]=counts.get(y,0)+1
            check(len(counts)==v//4)
            check(set(counts.values())=={4})
check(4*24*Q(1,192)==Q(1,2))
# Explicit union-bound arithmetic for exception-rich connected animals.
Delta=20
for den in [1,2,4,8]:
    z=Q(1,2*(4*Delta**2)**den)
    for m in range(1,65):
        k=(m+den-1)//den
        bound=Delta**(2*(m-1))*comb(m,k)*(2*z)**k
        check(bound<=Q(1,2**m))
# Conditioning on the same event in the actual additive flow; arbitrary
# correlated bounded observables and a second exception event.
rng=Random(369411)
for _ in range(400):
    n=9; w=[rng.randrange(1,20) for _ in range(n)]
    p=[Q(t,sum(w)) for t in w]
    f=[Q(rng.randrange(101),100) for _ in p]
    g=[Q(rng.randrange(-100,101),100) for _ in p]
    A=[True]+[bool(rng.randrange(2)) for _ in range(n-1)]
    B=[True]+[bool(rng.randrange(2)) for _ in range(n-1)]
    G=[a and b for a,b in zip(A,B)]
    def E(xs,mask): return sum(t*x for t,x,k in zip(p,xs,mask) if k)/sum(t for t,k in zip(p,mask) if k)
    def cov(mask): return E([x*y for x,y in zip(f,g)],mask)-E(f,mask)*E(g,mask)
    eps=sum(t for t,k in zip(p,G) if not k)
    check(eps<=sum(t for t,k in zip(p,A) if not k)+sum(t for t,k in zip(p,B) if not k))
    check(abs(cov([True]*n)-cov(G))<=5*eps)
# Exact superpolynomial proxy using bit length squared, in place of
# ceil((log T)^2) (both have the same asymptotic property).
for j in range(16,65):
    t=2**j; m=j*j
    eps=Q(96*t**4,2**m)
    check(10*t*(24*t**3)*j*eps<Q(1,t**4))
print(f'{checks} exact assertions PASS')
