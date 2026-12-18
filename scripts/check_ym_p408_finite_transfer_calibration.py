#!/usr/bin/env python3
"""Exact finite transfer/P.408 calibration regression.

This is a finite same-witness certificate for the algebra used by the P.408
consumer.  For ``K_t = exp(t O/2) K exp(t O/2)`` it checks the complete
endpoint/interior insertion derivative, the centered seam variance identity,
and the feature/Gram Moore--Penrose cost on an explicit rational carrier.

The finite checks are a DASHI reconstruction.  They do not assert cutoff
uniformity, continuum convergence, or all-compact-simple-group coverage.

Prior sources: K. G. Wilson, "Confinement of Quarks", Phys. Rev. D 10
(1974), DOI 10.1103/PhysRevD.10.2445; R. Penrose, "A Generalized Inverse
for Matrices", Proc. Cambridge Philos. Soc. 51 (1955), DOI
10.1017/S0305004100030401.  The exact regression itself is repository work.
"""

from __future__ import annotations

import sympy as sp


def check(value: sp.Expr, expected: sp.Expr, label: str) -> None:
    difference = value - expected
    if isinstance(difference, sp.MatrixBase):
        equal = all(sp.simplify(entry) == 0 for entry in difference)
    else:
        equal = sp.simplify(difference) == 0
    if not equal:
        raise AssertionError(f"{label}: {value} != {expected}")


def derivative_data(K: sp.Matrix, O: sp.Matrix, length: int):
    """Return K^L and its first two t-derivatives at t=0."""
    size = K.rows
    identity = sp.eye(size)
    K1 = (O * K + K * O) / 2
    K2 = (O**2 * K + 2 * O * K * O + K * O**2) / 4
    zeroth, first, second = identity, sp.zeros(size), sp.zeros(size)
    for _ in range(length):
        zeroth, first, second = (
            zeroth * K,
            first * K + zeroth * K1,
            second * K + 2 * first * K1 + zeroth * K2,
        )
    return zeroth, first, second


def run(K: sp.Matrix, O: sp.Matrix, lengths: range) -> int:
    checks = 0
    size = K.rows
    for length in lengths:
        P, Q, R = derivative_data(K, O, length)
        interior = sum(
            (K**r * O * K ** (length - r) for r in range(1, length)),
            sp.zeros(size),
        )
        check(Q, (O * P + P * O) / 2 + interior, "Wilson insertion formula")
        checks += 1

        # The transfer law is the literal P^2 law on the same finite carrier.
        Z = sp.trace(P * P)
        Z1 = 2 * sp.trace(P * Q)
        Z2 = 2 * sp.trace(Q * Q + P * R)
        g = sp.Matrix(size, size, lambda i, j: Q[i, j] / P[i, j])
        v = sp.Matrix(size, size, lambda i, j: R[i, j] / P[i, j] - g[i, j] ** 2)

        def mean(f):
            return sp.simplify(
                sum(P[i, j] ** 2 * f(i, j) for i in range(size) for j in range(size))
                / Z
            )

        mean_g = mean(lambda i, j: g[i, j])
        variance = mean(lambda i, j: (g[i, j] - mean_g) ** 2)
        check(Z1 / Z, 2 * mean_g, "partition first derivative")
        check(
            Z2 / Z - (Z1 / Z) ** 2,
            2 * mean(lambda i, j: v[i, j]) + 4 * variance,
            "partition second derivative",
        )
        check(mean(lambda i, j: 2 * (g[i, j] - mean_g)), 0, "score centering")
        checks += 3

    return checks


def gram_cost_regression() -> int:
    """Check m^T (L L^T)^+ m = ||h||^2 for m=Lh, h in im(L^T)."""
    L = sp.Matrix([[1, 2, 0], [0, 1, 1], [2, 5, 1]])
    h = L.T * sp.Matrix([1, -2, 3])
    m = L * h
    C = L * L.T
    check((m.T * C.pinv() * m)[0], (h.T * h)[0], "feature/Gram cost")
    return 1


def main() -> None:
    checks = 0
    checks += run(
        sp.Matrix([[3, 1], [1, 2]]),
        sp.diag(2, -1),
        range(1, 8),
    )
    checks += run(
        sp.Matrix([[4, 1, 2], [1, 5, 1], [2, 1, 3]]),
        sp.Matrix([[2, 1, 0], [1, -1, 2], [0, 2, 3]]),
        range(1, 7),
    )
    checks += gram_cost_regression()
    print(f"{checks} exact finite transfer-calibration checks PASS")
    print("scope: original finite Wilson carrier, endpoint/interior insertion, centered seam, P408 Gram")
    print("promotion: cutoff-uniform, continuum, and all-group fields remain unproved")


if __name__ == "__main__":
    main()
