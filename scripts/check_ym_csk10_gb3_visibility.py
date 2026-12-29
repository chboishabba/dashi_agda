#!/usr/bin/env python3
"""Exact checks for the CSK10 -> GB3 same-witness composition.

This checks only the logical composition.  It does not assert the physical
visibility lower bound, which remains the unpaid analytic field.
"""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path


def check(condition, message):
    if not condition:
        raise AssertionError(message)


checks = 0

# The typed Lean boundary must expose the actual same-object identification;
# a scalar `effectiveCost` field alone is not enough.  This is a source
# regression guard, not a kernel replay (the sibling Lean checkout is not
# typechecked in this workflow).
lean = Path(__file__).resolve().parents[1].parent / "dashi_lean4/YangMills/CSK10/P408CSK10Bidi.lean"
source = lean.read_text(encoding="utf-8")
for marker in (
    "structure CSK10SameObjectFeatureVisibilityData",
    "sameGramQuadratic : effectiveCost = gramQuadratic",
    "featureReserve : delta * D - remainder * D ≤ effectiveCost",
    "featureToDual : gramQuadratic ≤ gNormSq",
    "sameObjectFeatureVisibilitySuppliesForwardFloor",
    "| sameObjectFeature (w : CSK10SameObjectFeatureVisibilityData)",
    "delta := w.delta - w.remainder",
    "CSK10SameObjectFeatureVisibilityData.toPaidRoute",
    "sameObjectFeatureVisibilityContradictsBackward",
):
    check(marker in source, f"missing same-object bridge marker: {marker}")
bridge = source.split("structure CSK10SameObjectFeatureVisibilityData", 1)[1].split(
    "theorem sameObjectFeatureVisibilitySuppliesForwardFloor", 1
)[0]
check("physicalVisibility :" not in bridge,
      "direct visibility premise must not bypass the Gram-to-dual chain")

# The physical chain produces a net forward delta after the declared residual;
# the residual is then carried separately into the backward receiver.  Check
# that this is monotone for a representative exact rational family.
for D, delta, remainder, cost, dual, response in product(
    (Q(1), Q(3, 2), Q(2)),
    (Q(1, 2), Q(3, 4)),
    (Q(0), Q(1, 16), Q(1, 8)),
    (Q(1), Q(5, 4)),
    (Q(1), Q(3, 2)),
    (Q(1), Q(2)),
):
    if remainder < delta and delta * D - remainder * D <= cost <= dual <= response:
        check((delta - remainder) * D <= response,
              (D, delta, remainder, cost, dual, response))

# If the GB3 receiver gives E >= ||g_J||^2 and the physical visibility
# estimate gives ||g_J||^2 >= delta D - r D, the CSK10 forward floor follows
# on the same D.  Exhaust a small exact rational family, including equality.
for Dn, delta_n, rem_n, gn in product(range(1, 8), range(1, 5), range(0, 4), range(0, 30)):
    D = Q(Dn, 2)
    delta = Q(delta_n, 8)
    rem = Q(rem_n, 16)
    g = Q(gn, 16)
    E = g + Q((Dn + gn) % 5, 32)
    if g >= delta * D - rem * D:
        check(E >= delta * D - rem * D, (D, delta, rem, g, E))
        checks += 1

# Same-witness normalization is essential.  Reusing a visibility bound on a
# different denominator must not be accepted as the CSK10 floor.
D = Q(1)
other = Q(2)
delta = Q(1, 4)
g = Q(1, 4)
E = g
check(g >= delta * D, "literal witness should satisfy its own visibility bound")
check(not (E >= delta * other), "different normalization must remain a negative control")
checks += 1

# Moving-mark residuals are only admissible when paid by the declared total
# remainder; a negative or underpaid residual is rejected.
for moving, remainder in ((Q(0), Q(0)), (Q(1, 8), Q(1, 8)), (Q(1, 8), Q(1, 4))):
    check(0 <= moving <= remainder, (moving, remainder))
    checks += 1
check(not (Q(1, 4) <= Q(1, 8)), "underpaid moving-mark residual must fail")
checks += 1

print(f"{checks} exact GB3 visibility-composition checks PASS")
print("same-object feature-to-GB3 bridge is explicitly modelled")
print("same-witness physical visibility lower bound: OPEN")
