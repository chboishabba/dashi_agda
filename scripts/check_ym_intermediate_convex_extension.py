#!/usr/bin/env python3
"""Finite exact checks of localized convex comparison algebra, not Wilson integration."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import prod
rng=Random(369)
checks=0
def ck(ok):
    global checks
    assert ok
    checks+=1
# Strongly convex finite range tridiagonal comparator; weighted conjugation
# cost independent of volume. Rational exponential weights, root at r.
for n in (4,7,12,19):
    for r in range(n):
        w=[F(4,5)**(2*abs(i-r)) for i in range(n)]
        for _ in range(40):
            x=[F(rng.randrange(-8,9),5) for i in range(n)]
            hx=[3*x[i]-(x[i-1] if i else 0)-(x[i+1] if i+1<n else 0) for i in range(n)]
            ck(sum(a*b*c for a,b,c in zip(w,x,hx))>=F(1,2)*sum(a*b*b for a,b in zip(w,x)))
        # Weighted row/column conjugation error bound by 2*(5/4-1).
        ck(all(sum(abs(F(4,5)**(abs(i-r)-abs(j-r))-1) for j in (i-1,i+1) if 0<=j<n)<=F(1,2) for i in range(n)))
# Reflection term: outward normal at the endpoint of a translated interval.
for c,r in product(range(-3,4),range(1,6)):
    for nrm in (-1,1):
        y=c+nrm*r
        for x in range(-12,13):
            ck((x-y)*nrm<=max(0,abs(x-c)-r))
# Exact smoothstep clipping polynomial derivative estimates on [0,1].
# Transition derivative 1-3t^2+2t^3, between 0 and 1. Integral matches C2.
for j in range(101):
    t=F(j,100); D=1-3*t*t+2*t**3; DD=-6*t+6*t*t
    ck(0<=D<=1); ck(abs(DD)<=F(3,2))
# Labelled mixed derivatives of log partition: exact finite positive comparator.
# q-dependence of scores includes direct mixed derivative.
for _ in range(80):
    w=[F(rng.randrange(1,9)) for i in range(8)]; w=[v/sum(w) for v in w]
    f=[F(rng.randrange(-5,6)) for i in w]; g=[F(rng.randrange(-5,6)) for i in w]; h=[F(rng.randrange(-5,6)) for i in w]
    E=lambda x:sum(a*b for a,b in zip(w,x))
    fg=[a*b+c for a,b,c in zip(f,g,h)]
    ck(E(fg)-E(f)*E(g)==E(h)+E([(a-E(f))*(b-E(g)) for a,b in zip(f,g)]))
print(f'{checks} exact assertions PASS')
