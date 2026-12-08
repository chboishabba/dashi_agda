#!/usr/bin/env python3
"""Exact finite positive-kernel checks, not continuous Wilson integration."""
from fractions import Fraction as F
from itertools import product
from random import Random

rng = Random(20261208)
checks = 0


def check(ok):
    global checks
    assert ok
    checks += 1


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


for n in range(2, 8):
    for _ in range(40):
        a = [[rng.randrange(1, 10) for _ in range(n)] for _ in range(n)]
        b = mm(a, list(zip(*a)))
        c = mm(b, b)
        z = sum(c[i][i] for i in range(n))
        pi = [F(c[i][i], z) for i in range(n)]
        joint = [[F(b[i][j]**2, z) for j in range(n)] for i in range(n)]
        check([sum(row) for row in joint] == pi)
        check([sum(col) for col in zip(*joint)] == pi)
        purity = F(sum(c[i][j]**2 for i, j in product(range(n), repeat=2)), z*z)
        overlap = F(0)
        loss = F(0)
        for i, j in product(range(n), repeat=2):
            h2 = F(c[i][j]**2, c[i][i]*c[j][j])
            check(0 <= h2 <= 1)
            overlap += pi[i]*pi[j]*h2
            loss += pi[i]*pi[j]*(1-h2)
        check(overlap == purity)
        check(loss == 1-purity)
        # Exact conditional relative chi-square split for a coarse partition.
        groups = [list(range(0, n, 2)), list(range(1, n, 2))]
        pc = [sum(pi[i] for i in g) for g in groups]
        jc = [[sum(joint[i][j] for i in g for j in h) for h in groups] for g in groups]
        chi = sum((joint[i][j]-pi[i]*pi[j])**2/(pi[i]*pi[j]) for i, j in product(range(n), repeat=2))
        chic = sum((jc[s][t]-pc[s]*pc[t])**2/(pc[s]*pc[t]) for s, t in product(range(2), repeat=2))
        resid = F(0)
        for s, t in product(range(2), repeat=2):
            r = jc[s][t]/(pc[s]*pc[t])
            for i in groups[s]:
                for j in groups[t]:
                    resid += pi[i]*pi[j]*(joint[i][j]/(pi[i]*pi[j])-r)**2
        check(chi == chic+resid)
        check(chic <= chi)
        # Rational sufficient threshold for 1-purity via -log(1-x)<=x/(1-x).
        if loss <= F(1,4098):
            check(loss/(1-loss) <= F(1,4097))
        # Finite rank-one positive reference has zero deficit.
        v = [rng.randrange(1,10) for _ in range(n)]
        b0 = [[x*y for y in v] for x in v]
        c0 = mm(b0,b0)
        z0 = sum(c0[i][i] for i in range(n))
        check(sum(x*x for row in c0 for x in row) == z0*z0)
print(f'{checks} exact assertions PASS')
