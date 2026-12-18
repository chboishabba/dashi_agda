#!/usr/bin/env python3
"""Exact boundary control for the cutoff-uniform Wilson insertion claim.

The same finite insertion identity can hold for every transfer length while
the conditional insertion response grows with that length.  This control uses
one fixed strictly positive rational kernel and one fixed noncommuting source
generator.  It is not a Yang--Mills counterexample; it shows only that finite
algebra plus positivity does not imply the cutoff-uniform physical estimate.

The distinction is a DASHI proof boundary.  The required uniform estimate
must use source-specific localization/renormalization, not inference from the
finite P.408 identity.
"""

from __future__ import annotations

import sympy as sp


def derivative(K: sp.Matrix, O: sp.Matrix, length: int) -> tuple[sp.Matrix, sp.Matrix]:
    size = K.rows
    K1 = (O * K + K * O) / 2
    P, Q = sp.eye(size), sp.zeros(size)
    for _ in range(length):
        P, Q = P * K, Q * K + P * K1
    return P, Q


def main() -> None:
    # Strictly positive kernel and fixed source generator.
    K = sp.Matrix([[3, 1], [2, 4]])
    O = sp.diag(1, -1)
    previous = sp.Rational(0)
    checks = 0
    for length in range(1, 13):
        P, Q = derivative(K, O, length)
        interior = sum(
            (K**r * O * K ** (length - r) for r in range(1, length)),
            sp.zeros(2),
        )
        expected = (O * P + P * O) / 2 + interior
        assert Q == expected
        checks += 1

        responses = [Q[i, j] / P[i, j] for i in range(2) for j in range(2)]
        maximum = max(abs(value) for value in responses)
        if length == 1:
            previous = maximum
        if length == 12:
            assert maximum > previous
            assert maximum > 5
        checks += 1

    print(f"{checks} exact boundary checks PASS")
    print("finite insertion identity: holds for every tested transfer length")
    print("uniform response bound: not entailed; fixed witness grows with length")
    print("scope: diagnostic boundary only, not a Yang--Mills counterexample")


if __name__ == "__main__":
    main()
