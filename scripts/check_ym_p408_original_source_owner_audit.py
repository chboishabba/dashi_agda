#!/usr/bin/env python3
"""Audit the original-Wilson source owners against the P.408 response target.

This is an ownership audit, not a physical estimate.  The varying-cutoff
owners provide the actual Wilson measure, gauge-invariant plaquette marks, and
same-measure connected covariance.  The finite physical tangent-indexed
observable/response map is owned by the P.33 covariant plaquette module; the
P.408 producer additionally needs its varying-cutoff lift and Gram
identification.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Balaban, DOI
10.1007/BF01240355.  The classification is a DASHI audit.
"""

from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def read(relative):
    return (ROOT / relative).read_text(encoding="utf-8")


variable = read(
    "DASHI/Physics/YangMills/YMClayOriginalVariableWilsonCovarianceSourceExact.agda"
)
marks = read(
    "DASHI/Physics/YangMills/YMClayOriginalWilsonTwoPlaquetteMarkedSourceExact.agda"
)
p408 = read(
    "DASHI/Physics/YangMills/BalabanP408WilsonFeatureGramIdentificationExact.agda"
)
covariant = read(
    "DASHI/Physics/YangMills/BalabanP33PhysicalCovariantPlaquetteCurlExact.agda"
)
family_script = read("scripts/check_ym_original_family_tangent_source_map.py")
kernel = read(
    "DASHI/Physics/YangMills/BalabanP33CMP109PeriodicContourEdgeKernelExact.agda"
)
path_bridge = read(
    "DASHI/Physics/YangMills/BalabanP33CMP109PeriodicPathHolonomyBridgeExact.agda"
)


def require(source, marker):
    assert marker in source, marker


# Actual varying-cutoff original source.
for marker in (
    "measure : (n : Nat)",
    "originalWilsonConnectedCovariance",
    "originalLocalPlaquetteTraceAt",
    "originalTwoLocalWilsonMixedLogIsOriginalD1Covariance",
):
    require(variable, marker)

# Actual gauge-invariant two-plaquette source marks.
for marker in (
    "originalPlaquetteMark",
    "originalPlaquetteMarkGaugeInvariant",
    "originalTwoPlaquetteMixedJetIsActualWilsonCovariance",
):
    require(marks, marker)

# The P.408 consumer still requires a tangent-to-response identity, not merely
# a covariance of two already-selected scalar observables.
require(p408, "featureResponseIsLiteralSeam")
require(p408, "transferFeatureMatrixIsKKT")
for marker in (
    "physicalPlaquetteFirstVariationRaw",
    "physicalPlaquetteFirstVariationIsCovariantCurl",
    "physicalPlaquetteRightInverseExact",
):
    require(covariant, marker)
for marker in (
    "physicalOriginalWilsonTangentInsertion",
    "physicalOriginalWilsonTangentInsertionIsCovariantCurl",
):
    require(p408, marker)
for marker in (
    "periodic-family tangent source map",
    "arbitrary periodic plaquette locations",
    "continuous SUN/Haar derivative",
):
    require(family_script, marker)
for marker in (
    "orientedContourDerivativeKernel",
    "cmp109NegativeLinkDerivativeInsertionLevel",
    "cmp109PeriodicContourDerivativeSupportLevel",
):
    require(kernel, marker)
require(path_bridge, "occurrenceHolonomyEqualsRepositoryPathHolonomy")

print("original-Wilson source-owner audit: PASS")
print("owned: varying-cutoff original Wilson measure")
print("owned: gauge-invariant plaquette marks and same-measure covariance")
print("owned: finite physical tangent -> original plaquette insertion map")
print("owned: right-inverse insertion -> covariant-curl identity")
print("owned: exact periodic-family SU(2) source-map regression")
print("owned: generic periodic contour derivative kernel and path-holonomy bridge")
print("open: physical link-curve derivative identification in varying-cutoff SUN/Haar")
print("open: response factorisation and P.408 Gram identification")

