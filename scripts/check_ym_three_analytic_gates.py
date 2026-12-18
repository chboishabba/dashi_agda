#!/usr/bin/env python3
"""Fail-closed audit for the three remaining Route-S analytic gates.

This is a repository-structure regression, not a proof of the analytic
claims.  It checks that the forward CMP116/Wilson localization, the native
same-family tail, and the backward OS transfer/spectrum identification remain
the exact three inputs to the shared BIDI middle.  It also checks that the
current owners still mark each physical input conditional.

Source calibration: K. G. Wilson, *Confinement of Quarks*,
DOI 10.1103/PhysRevD.10.2445; T. Bałaban, CMP 116 (1988),
DOI 10.1007/BF01239022.  The checked interfaces are DASHI reconstructions.
"""

from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
YM = ROOT / "DASHI/Physics/YangMills"


def read(name: str) -> str:
    text = (YM / name).read_text(encoding="utf-8")
    assert text, name
    return text


def require(text: str, *needles: str) -> None:
    for needle in needles:
        assert needle in text, f"missing {needle!r}"


def main() -> None:
    middle = read("YMClayRouteSBidiSharedMiddleExact.agda")
    route = read("YMClayLiteralWilsonRouteSThreeInputBoundaryExact.agda")
    cmp116 = read("YMClayD1OriginalRealCMP116VariableCutoffExact.agda")
    full_cmp116 = read("YMClayD1OriginalFullWilsonSmallLargeFieldExact.agda")
    native_tail = read("BalabanLiteralWilsonNativeThermodynamicProducerExact.agda")
    p3 = read("YMClayLiteralWilsonP3SameOSCorrelationExact.agda")
    r281 = read("BalabanContinuumCovarianceSpectrumConstructorRound281Exact.agda")
    core_h5 = read("YangMillsClayCMP119CorePhysicalH5Exact.agda")

    # The shared middle has exactly the forward, middle, and backward faces.
    require(
        middle,
        "uniformCMP116WilsonLocalization",
        "sameFamilyTail",
        "transferSpectrumIdentification",
        "tailAgreement",
        "tailWitnessAgreement",
        "routeSSameHSharedMiddle",
        "routeSSameHPhysicalPromotion = false",
    )

    # Route-S exposes precisely these three physical consumer classes.
    require(
        route,
        "FiniteLiteralWilsonClustering",
        "ThreeLiteralWilsonExpectationLimits",
        "SameOSCorrelationIsContinuumCovariance",
        "finiteLiteralWilsonClusteringStillPhysical = true",
        "threeLiteralWilsonExpectationLimitsStillPhysical = true",
        "sameOSCorrelationIdentificationStillPhysical = true",
    )

    # Forward gate: actual original real Wilson tests, uniform envelope, and
    # geometric physical rate are fields—not aliases for a rational carrier.
    require(
        cmp116,
        "OriginalRealCMP116PhysicalSelection",
        "sourceResponseIsActualOriginalWilsonJet",
        "uniformSourceEnvelope",
        "upperHasUniformGeometricRate",
    )
    require(
        full_cmp116,
        "OriginalSmallLargePhysicalSource",
        "originalFullCovarianceBelowSmallPlusLarge",
        "originalFullWilsonUniformGeometricClustering",
    )

    # Same-family tail gate: the native literal Wilson carrier retains all
    # finite-volume, thermodynamic, continuum, and diagonal pair tails.
    require(
        native_tail,
        "NativeWilsonThermodynamicInputs",
        "finiteVolumePairTail",
        "continuumPairTail",
        "diagonalPairTail",
        "renormalizedDiagonalPairTail",
        "nativeWilsonThermodynamicData",
    )

    # Backward gate: R281 makes covariance/spectrum correlation definitional;
    # only identification with the actual reconstructed Hamiltonian remains.
    require(
        p3,
        "sameOSCorrelationIsContinuumCovariance",
        "sameReconstructedHamiltonianSpectrumStillPhysical = true",
        "p3SameReconstructedHamiltonianSpectrumLevel = conditional",
    )
    require(
        r281,
        "continuumCovarianceIsSpectrumCorrelation",
        "ContinuumCovarianceSpectrumData",
        "spectralRepresentationLowerBound",
        "slowSubgapEnvelopeContradictsFastClustering",
    )
    require(
        core_h5,
        "coreSameOSH3",
        "coreGroupPhysicalMassGapCertificate",
        "coreGroupPhysicalMassGapCertificateGapIsSameHTransferEnergy",
        "coreH5BackwardOSConsumerCompilerLevel = machineChecked",
        "coreH5PhysicalPackageBidiMiddle",
        "coreH5PhysicalBidiProjectionCompilerLevel = machineChecked",
    )

    # Guard against accidental promotion by interface churn.
    assert "clayPromotion = true" not in p3
    assert "routeSSameHPhysicalPromotion = true" not in middle

    print("YM Route-S three analytic gates: PASS")
    print("forward: original real CMP116/Wilson localization")
    print("middle: same-family literal Wilson thermodynamic/continuum tails")
    print("backward: same reconstructed-H OS transfer/spectrum identification")
    print("status: all three remain explicit conditional analytic inputs")


if __name__ == "__main__":
    main()
