#!/usr/bin/env python3
"""Finite exact same-witness Perron/Fisher realization.

This is a source-calibrated finite regression, not the cutoff-uniform Haar
theorem.  It keeps one bridge law, the complete Wilson insertion family,
signed moving-mark coefficients, and the same covariance/pseudoinverse.
"""

from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
INSERTION = ROOT / "DASHI/Physics/YangMills/BalabanP408WilsonTransferInsertionExact.agda"
assert INSERTION.exists()


def qmatrix(values):
    return sp.Matrix([[sp.Rational(v.numerator, v.denominator) for v in row] for row in values])


K = qmatrix(((Q(5), Q(2), Q(1)), (Q(1), Q(4), Q(2)), (Q(2), Q(1), Q(6))))
O = qmatrix(((Q(2, 3), Q(-1, 4), Q(1, 5)),
             (Q(1, 6), Q(-2, 5), Q(1, 3)),
             (Q(-1, 7), Q(2, 9), Q(1, 4))))
half = sp.Rational(1, 2)
dK = half * (O * K + K * O)


def insertion(length, r):
    return K**r * dK * K ** (length - 1 - r)


def feature_table(length):
    total = K**length
    return [
        [[insertion(length, r)[x, y] / total[x, y]
          for y in range(K.rows)] for x in range(K.rows)]
        for r in range(length)
    ]


def exact_same_witness(length):
    features = feature_table(length)
    transfer = K**length
    weights = [transfer[x, y] for x in range(K.rows) for y in range(K.rows)]
    z = sum(weights)
    probs = [w / z for w in weights]
    # Signed moving mark c(t)=c0+t*c1, evaluated at t=0 with c0 signed.
    c = sp.Matrix([sp.Rational(3, 2), sp.Rational(-2, 3), sp.Rational(5, 7),
                   sp.Rational(-4, 5), sp.Rational(7, 6)])[:length, :]
    values = []
    for r in range(length):
        values.append(sp.Matrix([features[r][x][y]
                                 for x in range(K.rows) for y in range(K.rows)]))
    mean = sp.Matrix([sum(probs[i] * values[r][i] for i in range(len(probs)))
                      for r in range(length)])
    centered = [values[r] - sp.ones(len(probs), 1) * mean[r] for r in range(length)]
    C = sp.Matrix(length, length,
                  lambda i, j: sum(probs[k] * centered[i][k] * centered[j][k]
                                    for k in range(len(probs))))
    m = C * c
    mark = sum((c[r] * centered[r] for r in range(length)), sp.zeros(len(probs), 1))
    variance = sum(probs[k] * mark[k] ** 2 for k in range(len(probs)))
    # For this fixture C is nonsingular; this is exactly C^dagger=C^-1.
    assert C.det() != 0
    gram_cost = (m.T * C.inv() * m)[0]
    assert sp.simplify(gram_cost - variance) == 0
    # The transfer insertion identity is the same full feature sum.
    full_score = sum((values[r] for r in range(length)), sp.zeros(len(probs), 1))
    direct = []
    total = K**length
    dtotal = sum((insertion(length, r) for r in range(length)), sp.zeros(K.rows))
    for x in range(K.rows):
        for y in range(K.rows):
            direct.append(dtotal[x, y] / total[x, y])
    assert all(sp.simplify(full_score[i] - direct[i]) == 0 for i in range(len(direct)))
    return C, gram_cost, variance


checks = 0
for length in range(1, 6):
    C, cost, variance = exact_same_witness(length)
    assert cost == variance
    checks += 3

# Negative control: dropping one insertion destroys the full score generally.
features = feature_table(4)
full = sum((sp.Matrix([features[r][x][y] for x in range(K.rows) for y in range(K.rows)])
            for r in range(4)), sp.zeros(9, 1))
truncated = sum((sp.Matrix([features[r][x][y] for x in range(K.rows) for y in range(K.rows)])
                 for r in range(3)), sp.zeros(9, 1))
assert any(sp.simplify(full[i] - truncated[i]) != 0 for i in range(9))
checks += 1

print(f"{checks} exact Perron/Fisher same-witness checks PASS")
print("scope: one bridge law, signed mark, complete endpoint/interior insertion family")
print("negative control: omitted insertion changes the literal seam score")
print("remaining: cutoff-uniform continuous-Haar/P.33 lower visibility")
