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
uniform = (ROOT / "DASHI/Physics/YangMills/BalabanP33UniformSelectedMinimizerJointProducerExact.agda").read_text(encoding="utf-8")
certified = (ROOT / "DASHI/Physics/YangMills/BalabanSelectedBackgroundCertifiedOwnerPlaquetteExact.agda").read_text(encoding="utf-8")
wilson_jet = (ROOT / "DASHI/Physics/YangMills/YMClayOriginalWilsonFiniteTwoSourceJetExact.agda").read_text(encoding="utf-8")
marked_jet = (ROOT / "DASHI/Physics/YangMills/BalabanWilsonMarkedClusterJetExact.agda").read_text(encoding="utf-8")

assert "path4ConfiguredRadiusPhysicalCoercive" in p33
assert "p33PhysicalFloor" in p33
assert "selectedActualCorrelatedSingletonPhysicalWilsonOneThirtySecond" in producer
assert "selectedPhysicalWilsonHessianOneThirtySecond" in tangent
assert "≤ Jets.wilsonSecondVariation" in producer
assert "record UniformLiteralJointProducer" in uniform
assert "selectedJointExtraction" in uniform
assert "p33UniformSelectedMinimizerJointProducerLevel = machineChecked" in uniform
assert "record CertifiedCorrelatedSingletonFamily" in certified
assert "certifiedCorrelatedSingletonFamilyToLiteralFamily" in certified
assert "selectedCertifiedOwnerPlaquetteFamilyLevel = machineChecked" in certified
assert "originalWilsonMixedJetIsSameFiniteCovariance" in wilson_jet
assert "originalWilsonNormalizedJet" in wilson_jet
assert "NormalizedLogSourceCalculus" in marked_jet
assert "CSK10" not in p33 + producer + tangent
assert "M+ε" not in p33 + producer + tangent

print("P33 lower-bound bridge audit PASS")
print("genuine Wilson Hessian floor found on the selected tangent carrier")
print("same-background P33 family owner found: uniform selected-minimizer enclosure -> literal family")
print("the family owner is conditional on its uniform enclosure, not absent")
print("same original Wilson finite measure and connected-jet owners found")
print("measure/jet compatibility does not identify CSK10 E or moving M+epsilon")
print("D=M+epsilon, E, moving witness, and Gram/far-band identifications remain OPEN")

