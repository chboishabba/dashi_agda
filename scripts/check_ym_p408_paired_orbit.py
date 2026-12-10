#!/usr/bin/env python3
"""Exact rational checks of full-weight parity and normalized marked orbit sums."""
from fractions import Fraction as Q
from random import Random
from itertools import product
rng = Random(408)
checks = 0
for _ in range(500):
    pairs = [(Q(rng.randrange(1,20)), Q(rng.randrange(1,20))) for i in range(rng.randrange(1,7))]
    e,o = Q(1),Q(0)
    for a,b in pairs:
        c,d = (a+b)/2,(a-b)/2
        e,o = e*c+o*d,e*d+o*c
    from math import prod
    a,b = (prod(p[k] for p in pairs) for k in (0,1))
    assert (e,o)==((a+b)/2,(a-b)/2); checks+=1
    f,g = Q(rng.randrange(-9,10)),Q(rng.randrange(-9,10))
    assert e*(f+g)/2+o*(f-g)/2==(a*f+b*g)/2; checks+=1
    F = [Q(rng.randrange(-9,10)) for p in pairs]
    assert sum(F)**2/2==sum(v*v for v in F)/2+sum(v*w for i,v in enumerate(F) for w in F[i+1:]); checks+=1
for _ in range(500):
    rows = [(Q(rng.randrange(1,20)),Q(rng.randrange(1,20)),Q(rng.randrange(-9,10)),Q(rng.randrange(-9,10)),Q(rng.randrange(-9,10)),Q(rng.randrange(-9,10))) for i in range(rng.randrange(1,8))]
    Z = sum(a+b for a,b,f,g,u,v in rows)
    M = lambda j,k: sum(a*j(f,u)+b*k(g,v) for a,b,f,g,u,v in rows)/Z
    m,n,p = M(lambda f,u:f,lambda g,v:g),M(lambda f,u:u,lambda g,v:v),M(lambda f,u:f*u,lambda g,v:g*v)
    def pair(a,b,f,g): return ((a+b)*(f+g)+(a-b)*(f-g))/2
    assert sum(pair(a,b,f,g) for a,b,f,g,u,v in rows)/Z==m; checks+=1
    assert sum(pair(a,b,u,v) for a,b,f,g,u,v in rows)/Z==n; checks+=1
    assert sum(pair(a,b,f*u,g*v) for a,b,f,g,u,v in rows)/Z-m*n==p-m*n; checks+=1
# Independent pairing loses the shared orientation: opposite factors cancel exactly.
a,b=Q(2),Q(1,2)
assert (a*b+b*a)/2==1 and ((a+b)/2)**2>1; checks+=1
print(f'PASS {checks} exact rational assertions')
