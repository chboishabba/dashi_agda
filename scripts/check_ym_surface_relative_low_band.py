#!/usr/bin/env python3
"""Exact finite P.21 controls, not a continuous Wilson or Clay proof."""
from fractions import Fraction as F
from itertools import product, combinations

checks = 0


def check(x):
    global checks
    assert x
    checks += 1


def add(x, i):
    return tuple(v + (j == i) for j, v in enumerate(x))


def inside(x, R):
    return all(0 <= v < R for v in x)


# Original positive edges and face words, including exterior and seam faces.
for R in (4, 6, 8, 10):
    internal = crossing = 0
    for x in product(range(-1, R), repeat=4):
        for i, j in combinations(range(4), 2):
            edges = ((x, i), (add(x, i), j), (add(x, j), i), (x, j))
            n = sum(inside(y, R) and inside(add(y, k), R) for y, k in edges)
            internal += n == 4
            crossing += 0 < n < 4
    P = 6 * (R - 1)**2 * R**2
    B = 24 * (R - 1) * R**2
    W = 6 * R**4 - P
    check(internal == P)
    check(crossing == B)
    check(B + W == 36 * R**3 - 30 * R**2)
    seam = 0
    for x in product(range(R), repeat=4):
        for i, j in combinations(range(4), 2):
            seam += x[i] == R - 1 or x[j] == R - 1
    check(seam == W)

# Exact positive finite density comparison: free law, periodic marginal,
# arbitrary-exterior tilt. Both factors retain their own normalization.
for w in product((1, 2, 4), repeat=3):
    for h in product((F(1, 4), F(1, 2), F(1)), repeat=3):
        for j in product((F(1, 3), F(2, 3), F(1)), repeat=3):
            zh = sum(x*y for x, y in zip(w, h))
            zj = sum(x*y for x, y in zip(w, j))
            for bits in product((0, 1), repeat=3):
                pe = sum(x*y*b for x, y, b in zip(w, h, bits))/zh
                pr = sum(x*y*b for x, y, b in zip(w, j, bits))/zj
                check(pe <= 12*pr)

# Both endpoints in the actual finite stationary Markov reference.
# P has eigenvalues 1,q; f is the centered sign eigenfunction.
for q in (F(0), F(1, 10), F(1, 2), F(9, 10), F(99, 100)):
    for l, r in product(range(1, 8), repeat=2):
        u, v = q**l, q**r
        den = 1-u*u*v*v
        A, B = u*(1-v*v)/den, v*(1-u*u)/den
        loss = (1-u*u)*(1-v*v)/den
        check(0 <= A <= 1 and 0 <= B <= 1)
        check(loss <= min(1-u*u, 1-v*v))
        check(1-2*A*u-2*B*v+A*A+B*B+2*A*B*u*v == loss)
        # Joint law of (-l,0,r), with the actual conditional endpoints.
        joint = [(x, y, z, (1+u*x*y)*(1+v*y*z)/8)
                 for x, y, z in product((-1, 1), repeat=3)]
        check(sum(p for _, _, _, p in joint) == 1)
        check(sum(p*(y-A*x-B*z)**2 for x, y, z, p in joint) == loss)
        for x, z in product((-1, 1), repeat=2):
            sub = [(y, p) for xx, y, zz, p in joint if (xx, zz) == (x, z)]
            mass = sum(p for _, p in sub)
            mean = sum(y*p for y, p in sub)/mass
            check(mean == A*x+B*z)
        if l == r:
            check(loss == (1-u*u)/(1+u*u))

# Denominator-free rate budget and necessity of preserving surface cost.
for R in (4, 8, 16, 32, 64, 128):
    surface = 36*R**3-30*R**2
    for beta in (2, 10, 100):
        for theta_eps in (F(1, 192), F(1, 96)):
            m = (8*surface/theta_eps).__ceil__()
            check(2*beta*surface <= theta_eps*beta*m/4)
            check(2*beta*surface-theta_eps*beta*m/2 <= -theta_eps*beta*m/4)
            check(2*beta*surface-theta_eps*beta/2 > 0)  # one thin defect not paid

# Band-only observability versus the actual finite retained window.
# One low spectral mode and one hard mode, retained rank one, rational angle.
for qlo, qhi in product((F(1, 2), F(9, 10), F(99, 100)), (F(0), F(1, 4))):
    for N in (2, 4, 8, 16):
        def window(q):
            return 1 + 2*sum((1-F(j, N))*q**j for j in range(1, N))
        wlo, whi = window(qlo), window(qhi)
        check(1 <= whi <= wlo <= N)
        for t in (F(0), F(1, 4), F(1, 2), F(3, 4), F(1)):
            M = t*wlo+(1-t)*whi
            check(t*wlo <= M)
            check(not (t > M/wlo))
            if t == 0:
                check(M == whi)  # hidden low band: retained window alone fails

# Rare stationary event alone cannot bound the normalized rare eigenvector.
p = F(1, 10000)
check(1-p > F(99, 100))  # centered normalized rare indicator's mass on event
print(f'P21 exact finite controls: {checks} PASS')
