#!/usr/bin/env python3
"""Exact arithmetic/source regression for the P33 -> CSK10 bridge contract."""

from fractions import Fraction as Q
from pathlib import Path


if "__file__" in globals():
    lean_path = Path(__file__).resolve().parents[1].parent / "dashi_lean4/YangMills/CSK10/P408CSK10P33Bridge.lean"
else:
    lean_path = Path("/content/dashi_lean4/YangMills/CSK10/P408CSK10P33Bridge.lean")
source = lean_path.read_text(encoding="utf-8")
for marker in (
    "structure CSK10P33SameObjectBridge",
    "p33BondNormSq",
    "p33BondFloor",
    "markedDToBond",
    "theorem CSK10P33SameObjectBridge.p33HessianFloor",
    "p33HessianToResponse",
    "asymptoticResidual",
    "residualsNonnegative",
    "def CSK10P33SameObjectBridge.p33Data",
    "route := .p33 w.p33Data",
    "p33BridgeProducesSameWitness",
):
    assert marker in source


def check(D, bond, H, E, delta, move, norm, asym):
    assert D > 0 and delta > 0
    assert move >= 0 and norm >= 0 and asym >= 0
    assert move + norm + asym <= delta / 8
    assert D <= bond
    assert delta * bond <= H <= E
    assert delta * D <= H


check(Q(12), Q(13), Q(5), Q(25), Q(1, 3), Q(1, 100), Q(1, 100), Q(1, 200))
check(Q(15), Q(16), Q(7), Q(33), Q(2, 5), Q(1, 200), Q(1, 200), Q(1, 400))

# Negative control: a valid P33 bond-relative floor does not imply the
# CSK10 marked-D floor when D is larger than the bond norm.
D, bond, delta, hessian = Q(2), Q(1), Q(1), Q(1)
assert delta * bond <= hessian
assert not (D <= bond)
assert not (delta * D <= hessian)

print("3 exact P33-to-CSK10 bridge-contract checks PASS")
print("P33 Hessian floor feeds the direct route with explicit same-object fields")

