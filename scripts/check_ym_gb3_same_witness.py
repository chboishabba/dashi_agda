#!/usr/bin/env python3
"""Exact finite controls for GB3 parity and visibility (not Wilson gap tests)."""

from fractions import Fraction as F
from itertools import product


checks = 0


def check(value):
    global checks
    assert value
    checks += 1


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def norm2(vector):
    return dot(vector, vector)


def scale(value, vector):
    return tuple(value * entry for entry in vector)


def add(left, right):
    return tuple(a + b for a, b in zip(left, right))


def projection(direction, vector):
    return scale(dot(direction, vector) / norm2(direction), direction)


# Two-state positive symmetric transfer.
for rho, b in product((F(1, 2), F(3, 4), F(9, 10), F(99, 100), F(999, 1000)), range(1, 9)):
    t = rho**b
    X = (F(1), F(-1))
    D = norm2(X)
    S = lambda v: scale(1 + t, v)
    A = lambda v: ((1 - t) * v[0], -(1 - t) * v[1])
    theta = lambda v: (v[1], v[0])
    z = A(X)
    check(theta(X) == scale(-1, X)); check(theta(z) == z)
    check(S(z) == scale(1 - t * t, (F(1), F(1))))
    check(norm2(S(z)) > 0); check(dot(X, A(z)) == (1 - t) ** 2 * D)
    check(dot(X, A(z)) ** 2 == ((1 - t) / (1 + t)) ** 2 * D * norm2(S(z)))
    E = D * (1 - t) ** 2 / t; Q = ((1 - t) / (1 + t)) ** 2
    check(E / D == 4 * Q / (1 - Q)); check(dot(X, S(z)) == 0)

# Signed numerator control.
x = (F(3), F(1))
direction = (F(3), F(-1))
D = norm2(x)
projected = projection(direction, x)
complement = add(x, scale(-1, projected))
check(dot(x, projected) == F(32, 5))
check(dot(x, projected) > D / 2)
check(dot(x, add(projected, complement)) == D)
A2x = (x[0] / 64, 9 * x[1] / 16)
check(dot(A2x, projected) == -F(27, 80))
check(dot(A2x, projected) < 0)

# Strictly positive symmetric stochastic 3x3 transfer with the same contrasts.
u = (F(1), F(1), F(1))
v = (F(1), F(1), F(-2))
w = (F(1), F(-1), F(0))
K = [
    [u[i] * u[j] / 3 + F(7, 8) * v[i] * v[j] / 6 + F(1, 4) * w[i] * w[j] / 2 for j in range(3)]
    for i in range(3)
]
for i in range(3):
    check(sum(K[i]) == 1)
    for j in range(3):
        check(K[i][j] > 0 and K[i][j] == K[j][i])
for vector, eigenvalue in ((u, F(1)), (v, F(7, 8)), (w, F(1, 4))):
    check(tuple(dot(row, vector) for row in K) == scale(eigenvalue, vector))

print(checks, "exact rational assertions PASS")
