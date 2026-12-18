#!/usr/bin/env python3
"""Exact regression for the CSK11--15 centered rank-two seam algebra.

The identities are a DASHI finite reconstruction.  They do not prove the
cutoff-uniform physical reserve or the Clay mass gap.
"""

from fractions import Fraction as Q
from pathlib import Path
import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
AGDA = ROOT / "DASHI/Physics/YangMills/BalabanP408SignedDensityRankTwoExact.agda"


def main() -> None:
    source = AGDA.read_text()
    for marker in (
        "signedDensityCenteredExpansion",
        "signedDensityRankTwoExpansion",
        "record SignedDensityNormalisation",
        "literalDenominator",
        "signedDensityNormalisedDeterminant",
    ):
        assert marker in source, marker

    x, y, u, v, M, c = sp.symbols("x y u v M c")
    lhs = M * ((x - c * u) ** 2 + (y - c * v) ** 2)
    rhs = (M * (x * x + y * y)
           - 2 * c * M * (x * u + y * v)
           + c * c * M * (u * u + v * v))
    assert sp.expand(lhs - rhs) == 0

    # Normalised Gram determinant: M=||right||², cM=<left,right>, rM=||left||².
    left = sp.Matrix([Q(3, 5), Q(-2, 7)])
    right = sp.Matrix([Q(4, 9), Q(1, 6)])
    m = (right.dot(right))
    cross = left.dot(right)
    r = left.dot(left) / m
    c0 = cross / m
    centered = left - c0 * right
    assert m * centered.dot(centered) == m * m * (r - c0 * c0)

    print("PASS: exact centered rank-two seam expansion")
    print("PASS: normalised Gram determinant identity")
    print("OPEN: physical moving-mark reserve remains unproved")


if __name__ == "__main__":
    main()

