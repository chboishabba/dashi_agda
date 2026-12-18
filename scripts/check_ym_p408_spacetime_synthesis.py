#!/usr/bin/env python3
"""Exact finite algebra checks for collective space-time source synthesis.
Not a continuous Wilson computation or a physical mass-gap test.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import comb
rng=Random(408)
checks=0

def ck(ok):
    global checks
    assert ok
    checks+=1

# Geometric time layer cost, complex scalar / finite vector analogue of
# pointwise positive matrix-measure Cauchy-Schwarz. Real vectors suffice
# for this rational fixture, complex is its realification.
for _ in range(256):
    r=F(rng.randrange(1,20),20)
    N=rng.randrange(1,16)
    a=[[F(rng.randrange(-9,10),5) for k in range(4)] for j in range(N)]
    u=[sum(r**j*a[j][k] for j in range(N)) for k in range(4)]
    sumsq=sum(x*x for row in a for x in row)
    geom=sum(r**(2*j) for j in range(N))
    ck(geom==(1-r**(2*N))/(1-r*r))
    ck(sum(x*x for x in u)<=geom*sumsq)
    ck(geom<=1/(1-r*r))
    # Sharpness on an aligned energy shell for the time synthesis cost.
    ck(sum(r**j*r**j for j in range(N))**2==geom*sum(r**(2*j) for j in range(N)))
# Fixed higher whole-word difference: no positive spectral support lost.
for k in range(1,7):
    for r in (F(0),F(1,10),F(1,2),F(9,10),F(99,100),F(1)):
        a=sum((-1)**j*comb(k,j)*r**j for j in range(k+1))
        ck(a==(1-r)**k)
        ck((a==0)==(r==1))
        ck(0<=a<=1)
# Alias arithmetic identical to the prior physical-source bound.
q=F(1,20)
ck(1+24*(1+q)/(1-q)**3+2/(1-q)<34)
# Integration of rational upper power tails (q>=2) by power rule.
for k in range(2,7):
    for T in (F(1,3),F(1),F(5,2),F(7)):
        r=2*k-1
        for L in (T+1,2*T,10*T):
            ck(0<(T**(1-r)-L**(1-r))/(r-1)<=T**(1-r)/(r-1))
            ck(0<(T**(2-r)-L**(2-r))/(r-2)<=T**(2-r)/(r-2))
# Cubic centered response and dual norm bound for any common receiver test.
# Correlated conditional receivers are not assumed independent.
for _ in range(100):
    N=8
    p=[F(rng.randrange(1,10)) for _ in range(N)];z=sum(p);p=[w/z for w in p]
    D=[F(rng.randrange(-5,6)) for _ in range(N)]
    X=[F(rng.randrange(-5,6)) for _ in range(N)]
    Fs=[[F(rng.randrange(-5,6)) for _ in range(N)] for j in range(4)]
    def E(f):return sum(w*a for w,a in zip(p,f))
    d,x=E(D),E(X)
    G=[(a-d)*(b-x) for a,b in zip(D,X)]
    G=[g-E(G) for g in G]
    for f in Fs:
        f0=E(f)
        cubic=E([a*b*c for a,b,c in zip(f,D,X)])-E([a*b for a,b in zip(f,D)])*x-E([a*c for a,c in zip(f,X)])*d-E([b*c for b,c in zip(D,X)])*f0+2*f0*d*x
        ck(cubic==E([a*g for a,g in zip(f,G)]))
    # Simple trace majorant for any finite source analysis map.
    ck(sum(E([a*g for a,g in zip(f,G)])**2 for f in Fs)<=sum(E([a*a for a in f]) for f in Fs)*E([g*g for g in G]))
print(f'{checks} exact rational assertions PASS')
