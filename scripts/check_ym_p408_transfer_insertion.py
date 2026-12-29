#!/usr/bin/env python3
"""Exact matrix regression for the original-Wilson transfer insertion sum."""

from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "DASHI/Physics/YangMills/BalabanP408WilsonTransferInsertionExact.agda"
text = SOURCE.read_text(encoding="utf-8")

for marker in (
    "record DifferentialSemiring",
    "derivativePower",
    "insertionSum",
    "WilsonEndpointDerivative",
    "wilsonTransferDerivativeWithEndpoint",
):
    assert marker in text


def add(a, b):
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def scale(c, a):
    return [[c * a[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mul(a, b):
    return [
        [sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))]
        for i in range(len(a))
    ]


def power(a, n):
    out = [[Q(int(i == j)) for j in range(len(a))] for i in range(len(a))]
    for _ in range(n):
        out = mul(out, a)
    return out


def insertion(k, dk, n):
    out = [[Q(0) for _ in range(len(k))] for _ in range(len(k))]
    for r in range(n):
        out = add(out, mul(mul(power(k, r), dk), power(k, n - 1 - r)))
    return out


def derivative_power(k, dk, n):
    if n == 0:
        return [[Q(0) for _ in range(len(k))] for _ in range(len(k))]
    return add(mul(derivative_power(k, dk, n - 1), k), mul(power(k, n - 1), dk))


def equal(a, b):
    return a == b


checks = 0
k = [[Q(2, 3), Q(1, 5)], [Q(-1, 7), Q(3, 4)]]
o = [[Q(1, 2), Q(-2, 3)], [Q(4, 9), Q(1, 6)]]
dk = scale(Q(1, 2), add(mul(o, k), mul(k, o)))

for length in range(1, 9):
    # Product-rule derivative of K^L, represented by the insertion sum.
    lhs = derivative_power(k, dk, length)
    rhs = insertion(k, dk, length)
    assert equal(lhs, rhs)
    checks += 1

    # Expanding dK gives the endpoint plus every interior insertion.
    endpoint = scale(Q(1, 2), add(mul(o, power(k, length)), mul(power(k, length), o)))
    interior = [[Q(0), Q(0)], [Q(0), Q(0)]]
    for r in range(1, length):
        interior = add(interior, mul(mul(power(k, r), o), power(k, length - r)))
    assert equal(lhs, add(endpoint, interior))
    checks += 1

print(f"{checks} exact Wilson transfer insertion checks PASS")
print("scope: finite noncommutative matrix power, endpoints, and all interior insertions")
print("remaining: original continuous-Haar transfer identification and uniform signed reserve")
