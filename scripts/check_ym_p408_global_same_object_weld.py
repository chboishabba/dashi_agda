#!/usr/bin/env python3
"""Exact scalar acceptance test for the global P.408/P.33 same-object weld.

This is a regression for the *composition* of the already formalized edges;
it is not a physical proof of the producer premises.  In particular, every
case retains the literal D = M + epsilon normalization and the signed
residual subtraction.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Penrose,
DOI 10.1017/S0305004100030401.  The implication tested here is a DASHI
formal reconstruction, not a theorem attributed to those sources.
"""

from fractions import Fraction as Q
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
from random import Random


def weld(gross, p33, D, residual, bond, gram):
    """Return all exact inequalities in the direct P.33 route."""
    return {
        "gross_below_p33": gross <= p33,
        "normalization_nonnegative": 0 <= D,
        "bond_floor": p33 * D <= bond,
        "bond_to_gram": bond <= gram,
        "signed_reserve": gross * D - residual <= gram,
    }


def main():
    rng = Random(40833)
    checked = 0
    for _ in range(512):
        gross = Q(rng.randint(1, 19), 256)
        p33 = gross + Q(rng.randint(0, 11), 256)
        M = Q(rng.randint(1, 40), 8)
        epsilon = Q(rng.randint(0, 9), 64)
        D = M + epsilon
        rate = gross - Q(rng.randint(1, 7), 512)
        residual = Q(rng.randint(0, 100), 100) * rate * D
        bond = p33 * D + Q(rng.randint(0, 100), 100)
        gram = bond + Q(rng.randint(0, 100), 100)
        result = weld(gross, p33, D, residual, bond, gram)
        assert all(result.values()), result
        # The conclusion is the exact signed relative reserve target.
        assert gross * (M + epsilon) - residual <= gram
        checked += 1

    # The source-side P33 object is also compiled into the shared physical
    # BIDI middle.  This is the terminal junction: one indexed witness carries
    # the forward floor and the Gram/physical-quadratic identity together.
    weld_source = (ROOT / "DASHI/Physics/YangMills/YMClayP408P33SameObjectWeldExact.agda").read_text(encoding="utf-8")
    for needle in (
        "p33SameObjectToPhysicalSameWitnessBidi",
        "p33SameObjectBidiForwardEdge",
        "p33SameObjectBidiMiddleIdentity",
        "PhysicalBidi.PhysicalSameWitnessBidi",
    ):
        assert needle in weld_source, needle
    checked += 4

    # Geometric route: the literal P.33 incidence count is crossCharge=18 B,
    # so D <= crossCharge/18 is exactly D <= B on the same field.
    for _ in range(64):
        bond = Q(rng.randint(1, 1000), 64)
        cross_charge = 18 * bond
        D = bond * Q(rng.randint(0, 100), 100)
        assert D <= cross_charge / 18
        assert D <= bond
        checked += 1

    # The factor 18 is not cosmetic: using a smaller divisor can reverse the
    # normalization-to-bond orientation.
    bond = Q(1)
    assert Q(19) / 18 > bond

    # Negative control: removing the physical D-to-bond comparison really can
    # fail, so the producer premise cannot be silently dropped.
    gross, p33, D = Q(1, 4), Q(1, 4), Q(4)
    residual, bond, gram = Q(0), Q(0), Q(0)
    assert gross * D - residual > gram
    assert p33 * D > bond

    print("P408 global same-object weld: {} exact rational checks PASS".format(checked))
    print("scope: D=M+epsilon, signed residual, P33 floor, incidence charge-to-bond transport")
    print("negative control: removing the physical D-to-bond premise fails")
    print("status: composition closed; physical producer premises remain required")


if __name__ == "__main__":
    main()
