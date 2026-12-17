#!/usr/bin/env python3
"""Exact finite Wilson-transfer insertion regression.

Source calibration:
  K. G. Wilson, ``Confinement of Quarks'', Phys. Rev. D 10 (1974),
  DOI: 10.1103/PhysRevD.10.2445.
  M. Luescher, ``Construction of a selfadjoint, strictly positive transfer
  matrix for Euclidean lattice gauge theories'', Commun. Math. Phys. 54
  (1977), DOI: 10.1007/BF01614090.

DASHI extension: exact rational matrix verification of the source-written
insertion calculus. This checks the complete endpoint/interior sum, but does
not assert the missing uniform transfer-to-physical-curl identification.
"""

from fractions import Fraction
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
AGDA = ROOT / "DASHI/Physics/YangMills/BalabanP408WilsonTransferInsertionExact.agda"


def qmat(rows):
    return sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in rows])


def power_derivative(k, d, n):
    if n == 0:
        return sp.zeros(k.rows)
    result = sp.zeros(k.rows)
    kp = sp.eye(k.rows)
    for _ in range(n):
        result = result * k + kp * d
        kp = kp * k
    return result


def main():
    source = AGDA.read_text()
    for needle in (
        "derivativePower",
        "insertionSum",
        "WilsonEndpointDerivative",
        "including both endpoints",
    ):
        assert needle in source, f"missing source surface: {needle}"

    k = qmat([
        [Fraction(5, 7), Fraction(1, 11), Fraction(-2, 13)],
        [Fraction(1, 11), Fraction(4, 9), Fraction(1, 17)],
        [Fraction(-2, 13), Fraction(1, 17), Fraction(3, 8)],
    ])
    o = qmat([
        [Fraction(2, 5), Fraction(-1, 19), Fraction(1, 23)],
        [Fraction(-1, 19), Fraction(3, 7), Fraction(2, 29)],
        [Fraction(1, 23), Fraction(2, 29), Fraction(1, 6)],
    ])
    d = (o * k + k * o) / 2
    L = 4

    # Complete endpoint/interior Wilson insertion formula:
    # 1/2(OK^L + K^LO) + sum_{r=1}^{L-1} K^r O K^(L-r).
    endpoint = (o * (k ** L) + (k ** L) * o) / 2
    interior = sp.zeros(k.rows)
    for r in range(1, L):
        interior += (k ** r) * o * (k ** (L - r))
    full = endpoint + interior
    recursive = power_derivative(k, d, L)
    assert full == recursive

    # The two endpoint terms and exactly L-1 interior insertions are present.
    assert L - 1 == 3
    assert endpoint != sp.zeros(3)
    assert interior != sp.zeros(3)

    print("original Wilson transfer insertion: PASS")
    print(f"matrix dimension: {k.rows}x{k.cols}, power L={L}")
    print("verified: endpoint half-terms + every interior insertion")
    print("verified: recursive product derivative equals explicit Wilson geometry")
    print("OPEN: identify this finite insertion carrier with the physical P.408 curl/Gram uniformly")


if __name__ == "__main__":
    main()
