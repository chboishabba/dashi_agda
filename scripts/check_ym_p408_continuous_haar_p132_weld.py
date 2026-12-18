#!/usr/bin/env python3
"""Exact local continuous-Haar P.132 projection for the Wilson source.

The active pair is integrated over S^3 x S^3 with the remaining plaquette
links frozen.  All quantities are polynomial Haar moments: the Wilson action,
two left-invariant action scores, a moving marked observable, its centered
covector b_f, and the score Gram C.  The check is the literal P.132 bound

    Var(f) >= b_f^T C^dagger b_f.

This is a local continuous-Haar source weld, not the cutoff-uniform lattice
estimate.  Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Hall,
DOI 10.1007/978-3-319-13467-3; DASHI P.132 source note.
"""

from fractions import Fraction as Q
from itertools import product
from math import ceil, factorial
import sympy as sp


checks = 0


def check(value, label):
    global checks
    if not value:
        raise AssertionError(label)
    checks += 1


def prod(values):
    out = 1
    for value in values:
        out *= value
    return out


def add(a, b):
    out = dict(a)
    for key, value in b.items():
        out[key] = out.get(key, 0) + value
    return {key: value for key, value in out.items() if value}


def scale(a, factor):
    return {key: factor * value for key, value in a.items()
            if factor * value}


def mul(a, b):
    out = {}
    for left, left_value in a.items():
        for right, right_value in b.items():
            key = tuple(x + y for x, y in zip(left, right))
            out[key] = out.get(key, 0) + left_value * right_value
    return {key: value for key, value in out.items() if value}


def power(a, exponent):
    out = {zero: Q(1)}
    for _ in range(exponent):
        out = mul(out, a)
    return out


def derivative(a, variable):
    out = {}
    for exponent, coefficient in a.items():
        if exponent[variable]:
            reduced = list(exponent)
            reduced[variable] -= 1
            key = tuple(reduced)
            out[key] = out.get(key, 0) + coefficient * exponent[variable]
    return {key: value for key, value in out.items() if value}


def coordinate(variable):
    exponent = [0] * 8
    exponent[variable] = 1
    return {tuple(exponent): Q(1)}


def linear(values, offset):
    out = {}
    for i, value in enumerate(values):
        out = add(out, scale(coordinate(offset + i), value))
    return out


def bilinear(matrix):
    out = {}
    for i in range(4):
        for j in range(4):
            out = add(out, scale(mul(coordinate(i), coordinate(4 + j)),
                                 matrix[i, j]))
    return out


def vector_field(action, offset, axis):
    return add(
        mul(coordinate(offset), derivative(action, offset + axis)),
        scale(mul(coordinate(offset + axis), derivative(action, offset)), -1),
    )


def haar_one(exponents):
    if any(value % 2 for value in exponents):
        return Q(0)
    halves = [value // 2 for value in exponents]
    degree = sum(halves)
    return Q(prod(sp.factorial(2 * value) for value in halves),
             4 ** degree * sp.factorial(degree + 1))


def haar_product(exponents):
    return haar_one(exponents[:4]) * haar_one(exponents[4:])


def integral(poly):
    return sum((coefficient * haar_product(exponent)
                for exponent, coefficient in poly.items()), Q(0))


def l1_norm(poly):
    return sum((abs(Q(value)) for value in poly.values()), Q(0))


class Interval:
    """Closed rational interval used for the exponential moment enclosure."""

    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = self.lo if hi is None else Q(hi)
        if self.lo > self.hi:
            raise AssertionError("reversed rational interval")

    def __add__(self, other):
        other = as_interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-as_interval(other))

    def __mul__(self, other):
        other = as_interval(other)
        values = (self.lo * other.lo, self.lo * other.hi,
                  self.hi * other.lo, self.hi * other.hi)
        return Interval(min(values), max(values))

    def __truediv__(self, other):
        other = as_interval(other)
        if other.lo <= 0 <= other.hi:
            raise AssertionError("interval division crosses zero")
        return self * Interval(1 / other.hi, 1 / other.lo)

    def __repr__(self):
        return f"[{self.lo}, {self.hi}]"


def as_interval(value):
    return value if isinstance(value, Interval) else Interval(value)


def interval_integral(poly, action, beta, order, powers):
    """Enclose ∫ poly exp(beta action) by a rational Taylor remainder.

    On S³×S³ all coordinates have absolute value at most one.  Thus the
    coefficient l1 norm is a uniform sup bound.  If t=|beta| ||action||₁,
    the omitted tail is bounded by ||poly||₁ 4^ceil(t)t^(N+1)/(N+1)!.
    """
    value = Q(0)
    for degree in range(order + 1):
        value += beta ** degree / factorial(degree) * integral(
            mul(poly, powers[degree]))
    t = abs(beta) * l1_norm(action)
    remainder = (l1_norm(poly) * Q(4) ** ceil(t) * t ** (order + 1)
                 / factorial(order + 1))
    return Interval(value - remainder, value + remainder)


def expectation(poly, density, partition):
    return integral(mul(poly, density)) / partition


zero = (0,) * 8


def run_case(a, c, beta):
    # Wilson action on the two active links with a frozen complement encoded
    # by the linear and bilinear coefficients supplied by the axial source.
    action = add(add(linear(a, 0), linear(c, 4)), bilinear(sp.eye(4)))
    score_x = vector_field(action, 0, 1)
    score_y = vector_field(action, 4, 1)

    # The observable includes a literal action mark and its first moving
    # derivative on the same Haar law.
    moving = vector_field(action, 0, 2)
    observable = add(action, moving)
    density = {}
    for degree in range(9):
        density = add(density, scale(power(action, degree),
                                     beta ** degree / sp.factorial(degree)))
    partition = integral(density)
    check(partition > 0, "continuous-Haar Taylor Wilson partition positive")
    # On S^3 x S^3 every monomial has absolute value at most one.  Hence the
    # coefficient l1 norm bounds |action|, and the omitted exponential tail
    # after degree eight is bounded rationally using e^t < 4^ceil(t).
    action_bound = l1_norm(action)
    t = abs(beta) * action_bound
    exponential_tail = (Q(4) ** ceil(t) * t ** 9
                        / factorial(9))
    check(partition - exponential_tail > 0,
          "exact Wilson exponential partition has positive enclosure")

    # Upgrade the scalar partition enclosure to all raw moments consumed by
    # the P.132 projection.  This is the same Wilson law and the same moving
    # observable; no independently chosen witness is introduced here.
    moment_order = 18
    powers = [power(action, degree) for degree in range(moment_order + 1)]
    raw = {}
    observables = {
        "one": {zero: Q(1)}, "sx": score_x, "sy": score_y,
        "f": observable,
        "sx2": mul(score_x, score_x), "sxsy": mul(score_x, score_y),
        "sy2": mul(score_y, score_y), "f2": mul(observable, observable),
        "sxf": mul(score_x, observable), "syf": mul(score_y, observable),
    }
    for name, polynomial in observables.items():
        raw[name] = interval_integral(polynomial, action, beta,
                                      moment_order, powers)
    Z = raw["one"]
    check(Z.lo > 0,
          "exact Wilson exponential moment enclosure has positive partition")

    def E(name):
        return raw[name] / Z

    sx_mean, sy_mean, f_mean = E("sx"), E("sy"), E("f")
    C11 = E("sx2") - sx_mean * sx_mean
    C12 = E("sxsy") - sx_mean * sy_mean
    C22 = E("sy2") - sy_mean * sy_mean
    b1 = E("sxf") - sx_mean * f_mean
    b2 = E("syf") - sy_mean * f_mean
    variance_interval = E("f2") - f_mean * f_mean
    determinant = C11 * C22 - C12 * C12
    check(determinant.lo > 0,
          "exact Wilson exponential score Gram is positive definite")
    dual_interval = ((C22 * b1 * b1 - Interval(2) * C12 * b1 * b2
                      + C11 * b2 * b2) / determinant)
    check(variance_interval.lo >= dual_interval.hi,
          "P.132 direct exponential moment enclosure dominates Gram dual")
    check(variance_interval.lo >= 0,
          "P.132 direct exponential variance enclosure is nonnegative")

    scores = [score_x, score_y]
    means = [expectation(score, density, partition) for score in scores]
    centered_scores = [add(score, scale({zero: Q(1)}, -mean))
                       for score, mean in zip(scores, means)]
    observable_mean = expectation(observable, density, partition)
    centered_observable = add(observable,
                              scale({zero: Q(1)}, -observable_mean))
    C = sp.Matrix(2, 2, lambda i, j: sp.factor(
        expectation(mul(centered_scores[i], centered_scores[j]),
                    density, partition)))
    b = sp.Matrix([sp.factor(expectation(mul(score, centered_observable),
                                         density, partition))
                   for score in centered_scores])
    variance = sp.factor(expectation(mul(centered_observable,
                                        centered_observable), density,
                                      partition))
    dual = sp.factor((b.T * C.pinv() * b)[0])
    check(C * C.pinv() * b == b,
          "continuous-Haar Ward covector lies in score range")
    check(variance >= dual,
          "P.132 continuous-Haar variance lower bound")
    check(variance - dual >= 0,
          "continuous-Haar score projection residual is nonnegative")
    check(C == C.T, "continuous-Haar score Gram is symmetric")


for a, c in (([1, 0, 0, 0], [1, 0, 0, 0]),
             ([-1, 0, 0, 0], [1, 0, 0, 0]),
             ([0, 1, 0, 0], [0, 0, 1, 0])):
    run_case(sp.Matrix(a), sp.Matrix(c), Q(1, 16))
    run_case(sp.Matrix(a), sp.Matrix(c), Q(1, 8))


print(f"P408 continuous-Haar P.132 weld: {checks} exact rational checks PASS")
print("scope: two active SU(2) Haar fibres, frozen-complement polynomial Wilson source")
print("scope extension: rational enclosure for exact Wilson moments, Gram dual, and moving-mark variance")
print("remaining: full cutoff family, P33 projection and M+epsilon reserve")
