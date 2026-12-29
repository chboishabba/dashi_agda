#!/usr/bin/env python3
"""Exact thermal autocorrelation and winding-bit decision controls.
Not a continuous Wilson integration or verification of the inherited UV estimate.
"""
from fractions import Fraction as F
from itertools import product
from random import Random

rng = Random(408)
checks = 0

def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]

def tr(a):
    return sum(a[i][i] for i in range(len(a)))

# Positive symmetric transfer: signed diagonal mark autocorrelation decreases
# until half period, including products of two signed local marks.
for _ in range(90):
    b = [[rng.randint(1, 5) for _ in range(3)] for _ in range(3)]
    k = mm(b, list(zip(*b)))
    p = [[[int(i == j) for j in range(3)] for i in range(3)]]
    for n in range(12):
        p.append(mm(p[-1], k))
    for length in (6, 8, 12):
        f = [rng.randint(-4, 4) for _ in range(3)]
        a = [[f[i] if i == j else 0 for j in range(3)] for i in range(3)]
        c = [tr(mm(mm(mm(a, p[t]), a), p[length-t])) for t in range(length+1)]
        assert c == c[::-1]
        checks += 1
        for t in range(length//2):
            assert c[t] >= c[t+1] >= 0
            checks += 1

# Given the entire physical carrier, bits have independent conditional law.
# MAP risk, union bound and posterior sign approximation, no independence of
# the carrier or of posterior errors assumed.
for m in (1, 2, 3, 5):
    for _ in range(40):
        w = [(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(m)]
        z = 1
        bprod = F(1)
        for u, v in w:
            z *= u+v
            bprod *= F(u-v, u+v)
        signs = [int(v > u) for u, v in w]
        wrong = 0
        parity_wrong = 0
        losses = [0]*m
        parity = 0
        for e in product((0, 1), repeat=m):
            wt = 1
            for i, bit in enumerate(e):
                wt *= w[i][bit]
            parity += (-1)**sum(e)*wt
            wrong += wt*int(e != tuple(signs))
            parity_wrong += wt*((sum(e)-sum(signs)) % 2)
            for i in range(m):
                losses[i] += wt*(e[i] != signs[i])
        assert F(parity, z) == bprod
        assert all(F(l, z) == F(min(u, v), u+v) for l, (u, v) in zip(losses, w))
        assert parity_wrong <= wrong <= sum(losses)
        assert 1-abs(bprod) <= F(2*sum(losses), z)
        assert abs(F((-1)**sum(signs))-bprod) == F(2*parity_wrong, z)
        checks += 5
print(f'PASS {checks} exact thermal and winding decision controls')
