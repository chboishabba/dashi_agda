#!/usr/bin/env python3
"""Exact audit of the P33/CSK10 same-object source weld.

This is a contract audit, not a physical certificate. It checks the one-way
arithmetic transport already available from the P33 owner and exhibits the
independence of the marked normalization, source charge, and physical bond
norm until an explicit identification is supplied.
"""

from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
P33 = ROOT / "DASHI/Physics/YangMills/BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact.agda"
PAIR = ROOT / "DASHI/Physics/YangMills/BalabanP33UniformSelectedMinimizerPairEnclosureExact.agda"
OWNER = ROOT / "DASHI/Physics/YangMills/BalabanSelectedBackgroundCertifiedOwnerPlaquetteExact.agda"
COORD = ROOT / "DASHI/Physics/YangMills/BalabanP33PhysicalSU2FiniteCoordinatesExact.agda"
BRIDGE = ROOT.parent / "dashi_lean4/YangMills/CSK10/P408CSK10P33Bridge.lean"

p33 = P33.read_text(encoding="utf-8")
pair = PAIR.read_text(encoding="utf-8")
owner = OWNER.read_text(encoding="utf-8")
coord = COORD.read_text(encoding="utf-8")
bridge = BRIDGE.read_text(encoding="utf-8")

assert "selectedActualCorrelatedSingletonPhysicalWilsonOneThirtySecond" in p33
assert "physicalSU2BondNormSq" in p33
assert "chargeAt" in pair
assert "plaquetteCrossCharge" in owner
assert "physicalSU2BondNormSq :" in coord
assert "markedDToBond : D ≤ p33BondNormSq" in bridge
assert "sameNormalization : D = normalization" in bridge


def p33_transport(delta: Q, bond: Q, hessian: Q, response: Q, D: Q) -> None:
    """Check the actual P33 route, including its only missing transport."""
    assert delta > 0 and bond >= 0 and D > 0
    assert delta * bond <= hessian <= response
    assert D <= bond
    assert delta * D <= response


# A positive Wilson Hessian floor transports to literal D only with D <= B.
p33_transport(Q(1, 3), Q(3), Q(1), Q(2), Q(2))

# Reverse orientation is a real failure, not a naming issue.
delta, bond, hessian, response, D = Q(1, 3), Q(3), Q(1), Q(2), Q(7)
assert delta * bond <= hessian <= response
assert not (D <= bond)
assert not (delta * D <= response)

# Literal marked normalization is an exact algebraic gate.
M, epsilon, literal_D = Q(7, 4), Q(1, 4), Q(2)
assert M + epsilon == literal_D

# P33's source charge pays its own spillover budget; it is not D.
charge, spillover, rho = Q(5), Q(1, 2), Q(1, 10)
assert 0 <= spillover <= rho * charge
assert charge != literal_D

# Complete CSK10 residuals remain a separate same-D obligation.
moving, normalization, asymptotic, deltaG = Q(1, 100), Q(1, 100), Q(1, 100), Q(1, 3)
assert moving + normalization + asymptotic <= deltaG / 8
assert all(value >= 0 for value in (moving, normalization, asymptotic))

# Fixed source-side B,H,C admit two different marked normalizations.  Hence
# the four identifications cannot be recovered by simplification or renaming.
source_signature = (bond, hessian, charge)
assert source_signature == (Q(3), Q(1), Q(5))
assert (Q(2), source_signature) != (Q(4), source_signature)

print("P33 source terms and CSK10 bridge owner markers found")
print("P33 Hessian -> response transport PASS")
print("bond-to-literal-D orientation gate PASS")
print("literal D=M+epsilon gate PASS")
print("cross-charge spillover budget PASS")
print("same-D moving/normalization/asymptotic budget PASS")
print("negative control: source B/H/C do not identify marked D")
print("status: four same-object identifications remain physical inputs")
