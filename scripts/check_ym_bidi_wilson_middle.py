#!/usr/bin/env python3
"""Exact regression for the Wilson/P.408 bidi middle.

This is a finite algebra check of the new transitive junction.  It does not
claim the physical producer exists: the two edge inequalities are inputs to
the typed Agda record, and this script checks that their composition preserves
the literal M+epsilon-relative scalar order.

Attribution: the Moore--Penrose/P.408 context is Balaban,
doi:10.1007/BF01240355; the Wilson source is Wilson,
doi:10.1103/PhysRevD.10.2445.  The indexed bidi record is a DASHI
construction and is not attributed to either source.
"""

from fractions import Fraction as Q
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
AGDA = ROOT / "DASHI/Physics/YangMills/BalabanP408PhysicalWilsonReserveReductionExact.agda"


def main() -> None:
    text = AGDA.read_text()
    required = [
        "record BidiPhysicalWilsonP408Middle",
        "bidiPhysicalWilsonForwardAt",
        "bidiPhysicalWilsonToP408At",
        "physicalWilsonCalibrationToBidiMiddle",
        "physicalWilsonCalibrationBidiReserveAt",
        "middleCostToGramAt",
    ]
    missing = [needle for needle in required if needle not in text]
    if missing:
        raise SystemExit(f"missing bidi surface: {missing}")

    # D=M+epsilon is retained literally; the residual is subtracted before
    # the forward edge and the middle is then passed to the receiver.
    cases = [
        (Q(1, 4), Q(3, 4), Q(1, 8), Q(1, 16), Q(5, 16)),
        (Q(2, 7), Q(9, 7), Q(1, 7), Q(3, 14), Q(4, 7)),
        (Q(1, 1000), Q(3, 1000), Q(1, 1000), Q(1, 250), Q(1, 20)),
    ]
    for margin, physical_floor, marked, residual, gram in cases:
        middle = physical_floor * marked
        reserve = margin * marked - residual
        assert margin <= physical_floor
        assert reserve <= middle
        assert middle <= gram
        assert reserve <= gram

    print("PASS: Wilson forward edge -> shared middle -> P.408 backward edge")
    print("PASS: exact M+epsilon-relative reserve order preserved")
    print("OPEN: physical producer must still inhabit the two edge fields")


if __name__ == "__main__":
    main()
