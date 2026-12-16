#!/usr/bin/env python3
"""Audit the closest existing lower-bound producer for a CSK10 weld."""

from pathlib import Path


if "__file__" in globals():
    ROOT = Path(__file__).resolve().parents[1]
else:
    ROOT = Path("/content/dashi_agda")
p33 = (ROOT / "DASHI/Physics/YangMills/BalabanP33Path4SignedRemainderCoercivityExact.agda").read_text(encoding="utf-8")
producer = (ROOT / "DASHI/Physics/YangMills/BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact.agda").read_text(encoding="utf-8")
tangent = (ROOT / "DASHI/Physics/YangMills/BalabanSelectedPhysicalTangentHessianExact.agda").read_text(encoding="utf-8")

assert "path4ConfiguredRadiusPhysicalCoercive" in p33
assert "p33PhysicalFloor" in p33
assert "selectedActualCorrelatedSingletonPhysicalWilsonOneThirtySecond" in producer
assert "selectedPhysicalWilsonHessianOneThirtySecond" in tangent
assert "≤ Jets.wilsonSecondVariation" in producer
assert "CSK10" not in p33 + producer + tangent
assert "M+ε" not in p33 + producer + tangent

print("P33 lower-bound bridge audit PASS")
print("genuine Wilson Hessian floor found on the selected tangent carrier")
print("D=M+epsilon, E, moving witness, and Gram/far-band identifications remain OPEN")

