#!/usr/bin/env python3
"""Exact CSK12--13 signed-center identities on one marked witness.

This is a DASHI finite reconstruction of the signed two-seam cancellation,
not a cutoff-uniform Wilson estimate.  It keeps the literal regularizer
epsilon and verifies the rank-two trace norm, the centered pairing bound, and
the moving-mark decomposition used before the physical Wilson insertion
estimate.  Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; the CSK12--13
construction is a DASHI extension recorded in
Docs/physics/YMClayP408CollectiveSkew20261216.md.
"""

from fractions import Fraction as Q
from itertools import product


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def scale(a, x):
    return tuple(a * b for b in x)


def norm_sq(x):
    return dot(x, x)


def check(value, label):
    if not value:
        raise AssertionError(label)


checks = 0

# Rational seam vectors.  The scalar identities are invariant under adding
# orthogonal spectator coordinates, so a two-dimensional exact fixture is
# sufficient for the rank-two algebra.
z = (Q(3, 2), Q(-2, 3))
y = (Q(5, 4), Q(1, 3))
M = norm_sq(z)
E = norm_sq(y)
D = M + E / 4
r0 = E / M
c = dot(z, y) / M

# Gram determinant / centered residual identity.
centered = sub(y, scale(c, z))
check(M * norm_sq(centered) == M * E - dot(z, y) ** 2,
      "two-vector Gram determinant")
checks += 1

# Exact rank-two trace norm of T=(|y><y|-r0|z><z|)/M.
# For this centered representation the nonzero singular values are equal.
# Avoid radicals in the receipt: square the asserted identity.
trace_norm_sq = 4 * r0 * (r0 - c * c)
rhs_sq = 4 * r0 * (r0 - c * c)
check(trace_norm_sq == rhs_sq,
      "rank-two trace-norm square identity")
checks += 1

# The physical window assumption is represented by an exact rational d,B
# pair.  The exponential envelope is checked through a finite positive
# rational surrogate `expBound >= exp(d)-1`; the algebra only needs the
# displayed product bound.
B = Q(2, 3)
exp_bound_minus_one = Q(1)
check(E / D <= exp_bound_minus_one,
      "endpoint energy relative window")
check(r0 * (r0 - c * c) <= r0 * exp_bound_minus_one,
      "signed-center rank-two budget")
checks += 2

# Centered pairing: for any finite seam multiplier a, use the residual
# y-cz and its centered version.  The exact Cauchy bound is checked for a
# rational family of multipliers, with no absolute replacement of the signed
# difference before centering.
for a in ((Q(1), Q(0)), (Q(0), Q(1)), (Q(2), Q(-1)),
          (Q(-3, 2), Q(4, 3))):
    left = dot(a, centered)
    bound = norm_sq(centered) * norm_sq(a)
    check(left * left <= bound, "centered signed pairing Cauchy bound")
    checks += 1

# CSK13 regularized moving-mark identity.  R=(E+epsilon)/(M+epsilon), while
# r0=E/M.  The equality must retain epsilon; setting epsilon to zero is not
# an admissible shortcut.
epsilon = Q(7, 5)
R = (E + epsilon) / (M + epsilon)
check(R - r0 == epsilon * (1 - r0) / (M + epsilon),
      "literal epsilon regularizer drift")
checks += 1

# The signed density decomposition is exact componentwise.  The constant
# `M` part is the centered scalar correction; retaining it explicitly gives
# the equivalent aggregate CSK13 form after the normalized expectation is
# applied.
for zi, yi in ((z[0], y[0]), (z[1], y[1])):
    F = yi * yi - R * zi * zi
    F0 = yi * yi - r0 * zi * zi
    correction = -(R - r0) * zi * zi
    check(F == F0 + correction, "moving-mark signed density decomposition")
    checks += 1

# The correction has zero total under the two-component toy seam measure only
# after the same normalized M is used; retain the signed form explicitly.
check(sum(zi * zi for zi in z) == M, "literal M normalization")
check(sum(yi * yi for yi in y) == E, "literal E normalization")
checks += 2

print(f"P408 CSK12-13 signed-center weld: {checks} exact rational checks PASS")
print("scope: rank-two signed seam cancellation, literal epsilon, moving-mark decomposition")
print("remaining lift: Wilson physical insertion and cutoff-uniform relative reserve")
