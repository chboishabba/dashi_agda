#!/usr/bin/env python3
"""Exact CSK10 signed-centering checks and a fail-closed countercontrol.

This checks only finite rational algebra.  It does not sample Wilson fields,
prove a cutoff-uniform estimate, or promote a physical bound.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random


def mean(weights, values):
    return sum(w * x for w, x in zip(weights, values))


def signed_identity(weights, m, q, F, G, mbar):
    E = lambda xs: mean(weights, xs)
    left = E([8 * m[i] * G[i] + 4 * m[i] * m[i] * F[i]
              for i in range(len(m))])
    EG = E(G)
    Eq2 = E([x * x for x in q])
    right = (8 * mbar * EG
             + 8 * E([q[i] * (G[i] - EG) for i in range(len(m))])
             + 8 * mbar * E([q[i] * F[i] for i in range(len(m))])
             + 4 * E([(q[i] * q[i] - Eq2) * F[i]
                      for i in range(len(m))]))
    return left, right


def run():
    rng = Random(40810)
    checks = 0
    for n in range(2, 8):
        for _ in range(40):
            weights = [Q(rng.randint(1, 7), 1) for _ in range(n)]
            total = sum(weights)
            weights = [w / total for w in weights]
            q = [Q(rng.randint(-5, 5)) for _ in range(n)]
            qmean = mean(weights, q)
            q = [x - qmean for x in q]
            F0 = [Q(rng.randint(-5, 5)) for _ in range(n)]
            Fmean = mean(weights, F0)
            F = [x - Fmean for x in F0]
            G = [Q(rng.randint(-5, 5)) for _ in range(n)]
            mbar = Q(rng.randint(-4, 4), 2)
            m = [mbar + x for x in q]
            left, right = signed_identity(weights, m, q, F, G, mbar)
            assert left == right
            checks += 1

    # Negative control: the exact identity does not make the physical budget
    # relative.  A shrinking marked denominator can leave the signed response
    # fixed; this is an algebraic warning, not a Wilson counterexample.
    weights = [Q(1, 2), Q(1, 2)]
    q = [Q(1), Q(-1)]
    F = [Q(1), Q(-1)]
    G = [Q(1), Q(0)]
    mbar = Q(1)
    m = [mbar + x for x in q]
    left, right = signed_identity(weights, m, q, F, G, mbar)
    assert left == right == Q(16)
    checks += 1
    print(f"{checks} exact signed-centering checks PASS")
    print("relative M+epsilon estimate: OPEN (negative control retained)")


if __name__ == "__main__":
    run()
