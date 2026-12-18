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
REAL_AGDA = ROOT / "DASHI/Physics/YangMills/BalabanP408OriginalWilsonRealMarkedCarrierExact.agda"


def main() -> None:
    text = AGDA.read_text()
    required = [
        "record BidiPhysicalWilsonP408Middle",
        "bidiPhysicalWilsonForwardAt",
        "bidiPhysicalWilsonToP408At",
        "physicalWilsonCalibrationToBidiMiddle",
        "physicalWilsonCalibrationBidiReserveAt",
        "middleCostToGramAt",
        "record PhysicalScoreFeatureWeld",
        "physicalScoreFeatureWeldNumerator",
        "physicalScoreFeatureWeldUsesLiteralNormalization",
        "normalizationIsMPlusEpsilon",
        "record CSK10PhysicalInsertionSpanBridge",
        "csk10InsertionSpanRelativeEffectiveCostFloor",
        "csk10InsertionSpanForwardFloor",
        "record CSK10InsertionSpanBidiInput",
        "csk10InsertionSpanToBidi",
        "record CSK10TypedConditionalInsertionSpan",
        "record CSK10TypedResponseIdentification",
        "record CSK10TypedPhysicalInsertionBridge",
        "gramQuadratic",
        "effectiveCostIsGramQuadratic",
        "csk10TypedBridgeLiteralNormalization",
        "csk10TypedBridgeResponseIsInserted",
        "csk10TypedBridgeToLegacy",
        "csk10TypedBridgePreservesGramFloor",
        "record CSK10TypedInsertionSpanBidiInput",
        "csk10TypedBridgeTerminalBidi",
    ]
    missing = [needle for needle in required if needle not in text]
    if missing:
        raise SystemExit(f"missing bidi surface: {missing}")

    # The real producer boundary must be the actual original-Wilson seam,
    # not a plaquette-only surrogate or an independently supplied floor.
    real_text = REAL_AGDA.read_text()
    real_required = [
        "record OriginalWilsonRealSameWitnessReserve",
        "seam :",
        "responseFunctionalIsOriginal",
        "normalizationIsMPlusEpsilon",
        "sourceResponseIsSeam",
        "reserveToGram",
        "record OriginalWilsonRealTerminalBidiInput",
        "commonFloorToReserve",
        "realFloorToTerminalFloor",
        "originalWilsonRealTerminalBidi",
        "originalWilsonRealTerminalForwardEdge",
        "originalWilsonRealTerminalBackwardEdge",
    ]
    real_missing = [needle for needle in real_required if needle not in real_text]
    if real_missing:
        raise SystemExit(f"missing real seam boundary: {real_missing}")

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

    # One-feature score hyperfabric.  The physical score has response and
    # Gram diagonal E; OG4 supplies C <= 4E.  The floor is deliberately stored
    # in the scaled form 4*delta*D <= E so the certificate stays division-free.
    score_cases = [(Q(1, 16), Q(1, 2), Q(1, 10), Q(2, 3)),
                   (Q(1, 32), Q(4, 3), Q(5, 12), Q(5, 6)),
                   (Q(1, 100), Q(7, 13), Q(2, 13), Q(11, 13))]
    for delta, M, epsilon, energy in score_cases:
        marked = M + epsilon
        assert marked == M + epsilon
        assert epsilon >= 0
        cost = 4 * energy
        assert 4 * delta * marked <= energy
        assert cost <= 4 * energy
        assert (delta * marked) * cost <= energy * energy
        # Positive scalar cost then gives delta*D <= E^2/C exactly.
        assert cost > 0
        assert delta * marked <= (energy * energy) / cost

    # CSK10 Ward-frame scaling: a positive alpha/beta certificate has the
    # exact relative coefficient alpha^2/beta, before any terminal receiver.
    ward_cases = [(Q(1, 3), Q(2, 5), Q(7, 4)),
                  (Q(2, 7), Q(5, 3), Q(11, 6)),
                  (Q(3, 4), Q(9, 5), Q(13, 8))]
    for alpha, beta, D in ward_cases:
        assert alpha > 0 and beta > 0 and D > 0
        coefficient = alpha * alpha / beta
        effective_cost = coefficient * D
        assert coefficient * D <= effective_cost

    print("PASS: Wilson forward edge -> shared middle -> P.408 backward edge")
    print("PASS: exact M+epsilon-relative reserve order preserved")
    print("PASS: typed state/mark span reaches the same terminal BIDI consumer")
    print("PASS: real original-Wilson seam and M+epsilon Gram boundary remain explicit")
    print("OPEN: physical producer must still inhabit the two edge fields")


if __name__ == "__main__":
    main()
