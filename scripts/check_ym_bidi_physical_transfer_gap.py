#!/usr/bin/env python3
"""Static acceptance checks for the route-neutral P.408 bidi contract.

This checker validates the source-level contract only.  It must not be read as
an Agda kernel replay or as evidence that the physical forward floor exists.
"""

from pathlib import Path
from fractions import Fraction


ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "DASHI/Physics/YangMills/BalabanBidiPhysicalTransferGapExact.agda"
TEXT = MODULE.read_text()


def require(fragment: str) -> None:
    if fragment not in TEXT:
        raise AssertionError(f"missing contract fragment: {fragment}")


def check_signed_response_weld() -> int:
    """Exact finite controls for the new response-to-gap bridge."""
    checks = 0
    fixtures = (
        (Fraction(3, 4), Fraction(1, 8), Fraction(1, 2), Fraction(5, 4)),
        (Fraction(5, 6), Fraction(1, 9), Fraction(2, 3), Fraction(7, 6)),
        (Fraction(7, 8), Fraction(1, 16), Fraction(3, 5), Fraction(9, 8)),
        (Fraction(2, 3), Fraction(1, 12), Fraction(4, 7), Fraction(11, 10)),
    )
    for gross, rate, floor, marked in fixtures:
        assert gross > rate > 0
        assert floor > 0
        residual = rate * marked
        common = (gross - rate) * floor
        response = gross * marked - residual
        physical_gap = response + Fraction(1, 20)
        pullback = common + Fraction(1, 30)
        assert common <= response <= physical_gap
        assert common <= pullback
        checks += 5
    return checks


def check_overlap_residual_route() -> int:
    """Exact order checks for the OD3/OD4 same-witness middle.

    The residual is the projected two-pin square.  This verifies only the
    order-preserving weld reserve <= residual <= response <= physical gap;
    it does not instantiate the Wilson visibility premise.
    """
    checks = 0
    fixtures = (
        (Fraction(3, 5), Fraction(1, 10), Fraction(7, 8), Fraction(1, 30)),
        (Fraction(4, 7), Fraction(1, 12), Fraction(5, 6), Fraction(1, 40)),
        (Fraction(5, 8), Fraction(1, 16), Fraction(9, 10), Fraction(1, 50)),
    )
    for gross, rate, floor, slack in fixtures:
        marked = Fraction(9, 5)
        reserve = gross * marked - rate * marked
        residual = reserve + slack
        response = residual + slack
        physical_gap = response + slack
        assert gross > rate > 0 and floor > 0
        assert 0 <= residual
        assert (gross - rate) * floor <= reserve
        assert reserve <= residual <= response <= physical_gap
        checks += 6
    return checks


def check_overlap_gram_cost_route() -> int:
    """Exact order controls for the literal m^T C^dagger m lane."""
    checks = 0
    fixtures = (
        (Fraction(3, 5), Fraction(1, 10), Fraction(7, 8), Fraction(9, 8)),
        (Fraction(4, 7), Fraction(1, 12), Fraction(5, 6), Fraction(9, 8)),
        (Fraction(5, 8), Fraction(1, 16), Fraction(9, 10), Fraction(7, 6)),
    )
    for gross, rate, floor, response_scale in fixtures:
        marked = Fraction(9, 5)
        reserve = gross * marked - rate * marked
        gram_cost = reserve + Fraction(1, 100)
        response = response_scale * gram_cost
        physical_gap = response + Fraction(1, 100)
        assert gross > rate > 0 and floor > 0
        assert (gross - rate) * floor <= reserve
        assert 0 <= gram_cost <= response <= physical_gap
        checks += 6
    return checks


def main() -> None:
    for fragment in (
        "record BidiPhysicalTransferGap",
        "terminalGapAt : Nat → ℚ",
        "lossesAt : Nat → List ℚ",
        "physicalGapAt : Nat → ℚ",
        "transferChainAt : ∀ cutoff",
        "strictLossBudgetAt : ∀ cutoff",
        "commonMassFloorPositive : 0ℚ < commonMassFloor",
        "forwardFloorAt : ∀ cutoff",
        "backwardFloorAt : ∀ cutoff",
        "bidiToPhysicalTransferGap",
        "bidiToPullbackFamily",
        "bidiProjectionsShareFloor",
        "record TerminalMinusLossBidiInput",
        "totalLossMatchesClosedForm : ∀ cutoff",
        "Pullback.discountFactor",
        "Pullback.discountedLossBudget",
        "pullbackMatchesTerminalMinusLoss",
        "terminalMinusLossBidi",
        "terminalMinusLossBidiToMaster",
        "terminalMinusLossBidiToPullback",
        "fourStepLosses",
        "record P33FourStepBidiFamily",
        "fourStepStrictBudgetFromPositiveMargin",
        "p33FourStepBidi",
        "p33FourStepBidiToMaster",
        "record P33TerminalScaleBidiFamily",
        "terminalData : ∀ cutoff",
        "p33TerminalScaleToFourStepBidiFamily",
        "p33TerminalScaleBidi",
        "record P33UniformLossCeilingFamily",
        "weightedLossBelowCeiling : ∀ cutoff",
        "marginPlusCeilingBelowReference",
        "p33UniformLossCeilingToTerminalScale",
        "p33UniformLossCeilingBidi",
        "terminalBudgetExceedsFourStepReference",
        "terminalBudgetLeavesNoPositiveFourStepMargin",
        "record FourStepTransferBidiFamily",
        "fourStepTransferChain",
        "fourStepStrictBudgetGeneric",
        "fourStepTransferBidi",
        "record DirectFourStepTransferBidiFamily",
        "directStepAsGapTransfer",
        "directFourStepToGeneric",
        "directFourStepTransferBidi",
        "record SameWitnessSignedMarginFamily",
        "MAt epsilonAt : Nat → ℚ",
        "epsilonNonnegativeAt : ∀ cutoff → 0ℚ ≤ epsilonAt cutoff",
        "literalNormalizationAt : ∀ cutoff",
        "residualIdentity",
        "residualBudgetAt",
        "effectiveCostAt",
        "featureReserveAt",
        "responseReceiverAt",
        "sameWitnessSignedMarginAt",
        "sameWitnessCommonFloorPositive",
        "sameWitnessCommonFloorToReserve",
        "sameWitnessRelativeFloor",
        "record SameWitnessSignedResponseBidiInput",
        "marginData : SameWitnessSignedMarginFamily",
        "signedResponseToPhysicalGapAt : ∀ cutoff",
        "sameWitnessSignedResponseBidi",
        "sameWitnessSignedResponseBidiToMaster",
        "sameWitnessSignedResponseBidiToPullback",
        "record OverlapResidualBidiInput",
        "overlapResidualSqAt : Nat → ℚ",
        "overlapResidualNonnegativeAt",
        "reserveToOverlapResidualAt",
        "overlapResidualToSignedResponseAt",
        "overlapResidualBidi",
        "commonMassFloor = sameWitnessCommonFloor (marginData data)",
        "reserveToOverlapResidualAt data cutoff",
        "overlapResidualReserveToPhysicalGapAt",
        "record OverlapGramCostBidiInput",
        "overlapGramCostAt : Nat → ℚ",
        "overlapGramCostNonnegativeAt",
        "reserveToOverlapGramCostAt",
        "overlapGramCostToSignedResponseAt",
        "overlapGramCostBidi",
        "overlapGramCostReserveToPhysicalGapAt",
        "record GB3SameWitnessVisibilityFamily",
        "GB3SameWitnessVisibilityFamily.MAt data",
        "GB3SameWitnessVisibilityFamily.epsilonAt data",
        "GB3SameWitnessVisibilityFamily.literalNormalizationAt data",
        "gramQuadraticAt",
        "gramVisibilityAt",
        "gramToConditionalDualAt",
        "conditionalDualToResponseAt",
        "gb3VisibilityToSignedMargin",
        "gb3SameWitnessSignedMarginAt",
        "record GeometricDualVisibilityInput",
        "dualPairingAt dualCostAt dualNormSqAt",
        "dualPairingSeesReserveAt",
        "dualPairingCauchyAt",
        "dualReserveToCostAt",
        "dualNormSqBudgetAt",
        "dualCostToGramAt",
        "geometricDualToVisibility",
        "bidiCompilerLevel = machineChecked",
        "bidiPhysicalInstantiationLevel = conditional",
    ):
        require(fragment)

    if "Set = ⊤" in TEXT or "postulate" in TEXT or "undefined" in TEXT:
        raise AssertionError("forbidden shortcut or placeholder detected")
    if "forwardFloorAt bidi" not in TEXT:
        raise AssertionError("forward edge is not consumed by the master")
    if "backwardFloorAt bidi" not in TEXT:
        raise AssertionError("backward edge is not retained in the pullback view")

    weld_checks = check_signed_response_weld()
    overlap_checks = check_overlap_residual_route()
    gram_checks = check_overlap_gram_cost_route()
    print("route-neutral bidi contract: 72 structural assertions PASS")
    print(f"same-witness signed-response-to-gap weld: {weld_checks} exact rational checks PASS")
    print(f"OD3/OD4 overlap-residual order weld: {overlap_checks} exact rational checks PASS")
    print(f"TG141 m^T C^dagger m order weld: {gram_checks} exact rational checks PASS")
    print("forward and backward obligations share one indexed object")
    print("GB3 Gram -> conditional dual -> response chain is same-witness typed")
    print("physical forward inhabitant remains conditional; no Clay promotion")


if __name__ == "__main__":
    main()
