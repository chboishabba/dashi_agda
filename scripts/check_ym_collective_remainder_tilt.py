#!/usr/bin/env python3
"""Finite rational controls of collective tilt normalization; not Wilson integration."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

rng = Random(9810)
for m in range(1, 8):
    for trial in range(40):
        n = 8
        w = [rng.randrange(1, 12) for _ in range(n)]
        p = [F(x, sum(w)) for x in w]
        # Correlated positive factors, with exact shared-state probabilities.
        # Joint envelope M^|I| is checked, not inferred from independence.
        v = [[F(rng.randrange(0, 7), 16) for _ in range(n)] for _ in range(m)]
        z = [[1 + rng.choice((-1, 1))*x for x in row] for row in v]
        def E(xs): return sum(x*y for x,y in zip(p, xs))
        def prod(xs):
            out = F(1)
            for x in xs: out *= x
            return out
        sets = [I for k in range(m+1) for I in combinations(range(m), k)]
        M = F(3,8)
        for I in sets:
            check(E([prod(v[j][s] for j in I) for s in range(n)]) <= M**len(I))
        W = [prod(z[j][s] for j in range(m)) for s in range(n)]
        Z = E(W)
        expansion = sum(E([prod(z[j][s]-1 for j in I) for s in range(n)]) for I in sets)
        check(Z == expansion)
        check(abs(Z-1) <= (1+M)**m-1)
        check(E([abs(x-1) for x in W]) <= (1+M)**m-1)
        check(Z >= (1-M)**m)
        q = [p[s]*W[s]/Z for s in range(n)]
        tv = sum(abs(a-b) for a,b in zip(p,q))/2
        check(tv <= min(F(1), E([abs(x-1) for x in W])/Z))
        for _ in range(8):
            A = [s for s in range(n) if rng.randrange(2)]
            pa,qa = sum(p[s] for s in A),sum(q[s] for s in A)
            check(qa**2 <= pa*E([x*x for x in W])/Z**2)
            check(pa**2 <= qa*sum(q[s]*(Z/W[s])**2 for s in range(n)))
        for _ in range(4):
            x = [F(rng.randrange(-4,5),4) for _ in range(n)]
            y = [F(rng.randrange(-4,5),4) for _ in range(n)]
            Eq = lambda u: sum(q[s]*u[s] for s in range(n))
            xy = [a*b for a,b in zip(x,y)]
            check(abs(E(x)-Eq(x)) <= 2*tv)
            check(abs((E(xy)-E(x)*E(y))-(Eq(xy)-Eq(x)*Eq(y))) <= 6*tv)

# Exact min-envelope inequality: beta = b^2, L = l^2.
# min(beta, beta^-1/2 L^1.5) <= L at all L>=1.
for b in range(1,101):
    for l in range(1,101):
        beta,L = b*b,l*l
        check(min(F(beta),F(l**3,b)) <= L)

# Exact skeleton inventory and physical scaling (fixed number of coarse roots).
for b in range(2,101):
    for roots in (1, 16, 81, 256):
        m = roots*(4*b-7)
        N = roots*b**4
        check(m == roots + 4*(b-2)*roots)
        check(F(m,N) <= F(4,b**3))
print(f'{checks} exact assertions PASS')
