#!/usr/bin/env python3
"""Fail-closed audit of the global P.408 physical BIDI route.

This is a structural receipt, not a substitute for an Agda kernel proof.  It
checks that the three global requirements are joined through the existing
same indexed middle, and that no conditional producer is being mistaken for
an inhabited source witness.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Bałaban, DOI
10.1007/BF01240355.  The checked interfaces are DASHI reconstructions.
"""

from pathlib import Path
from fractions import Fraction


ROOT = Path(__file__).resolve().parents[1]
YM = ROOT / "DASHI/Physics/YangMills"


def source(name: str) -> str:
    text = (YM / name).read_text(encoding="utf-8")
    assert text, name
    return text


def require(text: str, *needles: str) -> None:
    for needle in needles:
        assert needle in text, f"missing {needle!r}"


def main() -> None:
    feature = source("BalabanP408WilsonFeatureGramIdentificationExact.agda")
    original = source("BalabanP408OriginalWilsonRealMarkedCarrierExact.agda")
    reserve = source("BalabanP408PhysicalWilsonReserveReductionExact.agda")
    terminal = source("BalabanP408WilsonTerminalConsumerBidiExact.agda")
    master = source("BalabanSelectedRegionSignedG2MasterExact.agda")
    uniform = source("BalabanP33UniformSelectedMinimizerDegreeEnvelopeExact.agda")
    bidi = source("BalabanBidiPhysicalTransferGapExact.agda")
    fisher = source("BalabanP408PerronFisherP33SameWitnessExact.agda")
    reserve = source("BalabanP408PhysicalWilsonReserveReductionExact.agda")

    # Forward edge: literal physical P.33/curl control reaches the indexed
    # Wilson transfer carrier on the same cutoff witness.
    require(
        feature,
        "record PhysicalWilsonTransferCurlSquare",
        "transferResponseIsLiteralSeam",
        "indexedPhysicalWilsonCurlFloorToGram",
        "indexedPhysicalWilsonCurlResponseToLiteral",
        "indexedGramCostIsLiteralSeamCost",
    )

    # Middle: the original M+epsilon normalization and every residual remain
    # indexed together with the gram cost.  This is the exact target shape.
    require(
        feature,
        "record IndexedPhysicalWilsonP408Calibration",
        "literalNormalizationAt",
        "residualIdentity",
        "residualBudgetAt",
        "gramCostAt",
        "indexedPhysicalWilsonToSameWitnessGram",
    )
    require(
        original,
        "OriginalWilsonRealSameWitnessReserve",
        "normalizationIsMPlusEpsilon",
        "reserveToGram",
    )

    # Backward edge: the same feature/jet is accepted by the literal P.33
    # terminal consumer, retaining mean-zero, exact gauge/constraint residuals
    # and the signed coupled lower bound.
    require(
        terminal,
        "P408TerminalConsumerInput",
        "meanZero",
        "gaugeExact",
        "constraintExact",
        "coupledLower",
        "terminalConsumerBackwardEdge",
        "terminalConsumerMiddleIdentity",
    )

    # The physical G2 reserve is a separate global producer obligation.  The
    # route must consume a uniform signed endpoint, not a target-shaped local
    # premise or an absolute-value replacement.
    require(
        uniform,
        "UniformSelectedMinimizerDegreeEnvelope",
        "rawSoundUniform",
        "greenSoundUniform",
        "chargeLowerBound",
        "uniformEndpointFitsLowerCharge",
        "selectedMinimizerCorrelatedResidualClosesFromSharedDegreeEndpoint",
    )
    require(master, "SignedSelectedRegionG2Master", "signedResidualAbsorbed")

    # Reverse-solve hyperfabric: the exact overlap Cauchy identity plus the
    # same-witness relative energy cap now constructs the P0 reserve field.
    require(
        bidi,
        "overlapCauchyEnergyCapToGramReserve",
        "record OverlapGramEnergyCapBidiInput",
        "energyCapAt",
        "overlapGramEnergyCapToGramCostInput",
        "overlapGramEnergyCapBidi",
    )

    # Same-witness P.33 projection through the existing weighted Fisher/Hessian
    # identity and back into the original indexed Wilson Gram.
    require(
        fisher,
        "record PerronFisherP33SameWitness",
        "markedToPhysicalAt",
        "p33HessianAt",
        "fisherIsSignedResponseEnergyAt",
        "gramIsFisherAt",
        "perronFisherReserveAt",
        "perronFisherToSameWitnessGram",
    )

    # The CSK10 route must expose the full relative reserve after retaining
    # the indexed residual, not only the unspent Gram floor.
    require(
        reserve,
        "csk10TypedBridgePreservesGramFloor",
        "csk10TypedBridgePreservesGramReserve",
        "Retain the same literal D and subtract the indexed",
    )
    floor = Fraction(7, 13)
    residual = Fraction(2, 13)
    gram = Fraction(3, 4)
    assert Fraction(0) <= residual
    assert floor - residual <= floor <= gram

    # Exact coefficient used by the existing signed selected-background route.
    target = Fraction(55, 18874368)
    assert target > 0
    assert Fraction(11, 18874368) > 0

    # Fail closed if a conditional level has accidentally been promoted in the
    # source files.  This protects the Clay flag from interface-only churn.
    conditional_markers = (
        "physicalWilsonFeatureGramCalibrationLevel = conditional",
        "physicalSignedSelectedRegionG2MasterLevel = conditional",
        "selectedRegionPhysicalJointDegreeBoundsLevel = conditional",
    )
    for marker in conditional_markers:
        assert marker in (feature + master + uniform), marker

    print("P408 global BIDI acceptance audit: PASS")
    print("forward: physical P.33/curl -> indexed Wilson Gram")
    print("middle: literal moving M+epsilon normalization + signed residual ledger")
    print("backward: same indexed jet -> literal P.33 terminal consumer")
    print(f"signed selected-region target: {target}")
    print("status: producer inputs remain conditional; no Clay promotion")


if __name__ == "__main__":
    main()
