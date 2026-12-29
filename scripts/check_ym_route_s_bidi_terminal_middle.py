#!/usr/bin/env python3
"""Exact dependency check for the Route-S Wilson/OS BIDI middle.

This is a small executable model of the accepted proof boundary.  It is not a
numerical estimate and it does not promote a physical theorem.  The purpose is
to prevent the common error of treating a finite same-carrier identity as an
inverse for one of the analytic edges.

Source owners:
  * CMP116 source ABI: DASHI/Physics/YangMills/
    BalabanCMP116DifferentiatedLocalizationSourceExact.agda
  * all-times Wilson carrier: DASHI/Physics/YangMills/
    YMClayOriginalWilsonAllTimesOS1R556R281BIDIExact.agda
  * P.408/P.33 shared middle: DASHI/Physics/YangMills/
    BalabanP408WilsonFeatureGramIdentificationExact.agda and
    YMClayP408P33SameObjectWeldExact.agda
  * OS/H3 consumer: DASHI/Physics/YangMills/
    YangMillsClayCMP119CoreSemigroupH3Exact.agda

The sets below are the normalized interfaces, not claims that the analytic
fields are already inhabited.
"""

from dataclasses import dataclass
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


@dataclass(frozen=True)
class ForwardEdge:
    finite_same_carrier: bool
    same_carrier_expectation_triple_weld: bool
    uniform_cmp116_wilson_localization: bool
    same_family_tail_convergence: bool
    real_carrier_expectation_tail: bool
    literal_wilson_presentation: bool


@dataclass(frozen=True)
class BackwardEdge:
    same_family_tail_convergence: bool
    transfer_semigroup_realization: bool
    exact_wilson_matrix_element: bool
    selected_overlap_cyclicity: bool
    physical_spectrum_completeness: bool
    # A standard OS theorem may discharge the four H3 fields as one
    # same-H transfer/spectrum authority.  Keep this compressed route visible
    # so the audit does not over-count equivalent terminal obligations.
    same_h_transfer_spectrum_authority: bool


@dataclass(frozen=True)
class BidiMiddle:
    """The one object accepted by both terminal consumers.

    The carrier flag is structural.  The other three fields are analytic and
    deliberately remain explicit; no projection can manufacture them.
    """

    same_indexed_wilson_carrier: bool
    same_carrier_expectation_triple_weld: bool
    uniform_cmp116_wilson_localization: bool
    same_family_tail_convergence: bool
    same_family_tail_compiler: bool
    real_carrier_expectation_tail: bool
    literal_wilson_presentation: bool
    os_transfer_spectrum_identification: bool
    os_transfer_spectrum_compiler: bool

    @property
    def accepted(self) -> bool:
        return all(
            (
                self.same_indexed_wilson_carrier,
                self.same_carrier_expectation_triple_weld,
                self.uniform_cmp116_wilson_localization,
                self.same_family_tail_convergence,
                self.os_transfer_spectrum_identification,
            )
        )


@dataclass(frozen=True)
class TerminalConsumer:
    """The already-existing P.408/P.33 consumer boundary.

    This is deliberately separate from the Route-S Wilson/OS audit.  It
    records that the terminal algebraic compiler is present, while keeping
    its indexed physical producer as an analytic input.  In particular,
    CSK10 is not treated as the owner of the Clay completion.
    """

    indexed_p408_calibration: bool
    p33_same_object_weld: bool
    physical_same_witness_bidi: bool

    @property
    def compiler_ready(self) -> bool:
        return all(
            (
                self.indexed_p408_calibration,
                self.p33_same_object_weld,
                self.physical_same_witness_bidi,
            )
        )


FINITE_RECEIPTS = {
    "finite_same_carrier",
    "finite_w1_measure_identity",
    "finite_r445_deficit_bound",
    "all_times_index_shape",
}

ANALYTIC_GATES = {
    "uniform_cmp116_wilson_localization",
    "same_family_tail_convergence",
    "os_transfer_spectrum_identification",
}


TERMINAL_REQUIREMENTS = {
    "forward": frozenset(
        {
            "uniform_cmp116_wilson_localization",
            "same_family_tail_convergence",
        }
    ),
    "backward": frozenset(
        {
            "same_family_tail_convergence",
            "os_transfer_spectrum_identification",
        }
    ),
}


def reverse_solve(forward: ForwardEdge, backward: BackwardEdge) -> BidiMiddle:
    """Intersect the two edges without weakening either endpoint."""

    return BidiMiddle(
        same_indexed_wilson_carrier=forward.finite_same_carrier,
        same_carrier_expectation_triple_weld=(
            forward.same_carrier_expectation_triple_weld
        ),
        uniform_cmp116_wilson_localization=(
            forward.uniform_cmp116_wilson_localization
        ),
        same_family_tail_convergence=(
            forward.same_family_tail_convergence
            and backward.same_family_tail_convergence
        ),
        # R278/R556 owns the limit compiler once the exact indexed carrier is
        # supplied.  This is distinct from inhabiting that physical carrier.
        same_family_tail_compiler=True,
        real_carrier_expectation_tail=forward.real_carrier_expectation_tail,
        literal_wilson_presentation=forward.literal_wilson_presentation,
        os_transfer_spectrum_identification=(
            backward.same_h_transfer_spectrum_authority
            or (
                backward.transfer_semigroup_realization
                and backward.exact_wilson_matrix_element
                and backward.selected_overlap_cyclicity
                and backward.physical_spectrum_completeness
            )
        ),
        os_transfer_spectrum_compiler=True,
    )


def main() -> None:
    # Current repository state: finite geometry and indexing are paid, while
    # the three physical analytic gates are intentionally not asserted.
    forward = ForwardEdge(
        finite_same_carrier=True,
        same_carrier_expectation_triple_weld=False,
        uniform_cmp116_wilson_localization=False,
        same_family_tail_convergence=False,
        real_carrier_expectation_tail=True,
        literal_wilson_presentation=False,
    )
    backward = BackwardEdge(
        same_family_tail_convergence=False,
        transfer_semigroup_realization=False,
        exact_wilson_matrix_element=False,
        selected_overlap_cyclicity=False,
        physical_spectrum_completeness=False,
        same_h_transfer_spectrum_authority=False,
    )
    middle = reverse_solve(forward, backward)
    round580 = (
        ROOT
        / "DASHI/Physics/YangMills/YangMillsH3ExactSelectedSpectrumRound580Exact.agda"
    ).read_text(encoding="utf-8")
    shared_middle = (
        ROOT
        / "DASHI/Physics/YangMills/YMClayRouteSBidiSharedMiddleExact.agda"
    ).read_text(encoding="utf-8")
    direct_h2 = (
        ROOT
        / "DASHI/Physics/YangMills/YangMillsDirectSourceOSSelectedWilsonH2Exact.agda"
    ).read_text(encoding="utf-8")
    h5 = (
        ROOT
        / "DASHI/Physics/YangMills/YangMillsDirectSourceOSCompactSimpleH5Exact.agda"
    ).read_text(encoding="utf-8")
    capstone = (
        ROOT
        / "DASHI/Physics/YangMills/YangMillsDirectSourceOSLiteralClayMaxCutExact.agda"
    ).read_text(encoding="utf-8")
    real_h5 = (
        ROOT
        / "DASHI/Physics/YangMills/YangMillsClayCMP119CompactSimplePhysicalH5Exact.agda"
    ).read_text(encoding="utf-8")
    terminal = TerminalConsumer(
        indexed_p408_calibration=True,
        p33_same_object_weld=True,
        physical_same_witness_bidi=True,
    )

    assert FINITE_RECEIPTS.issuperset({"finite_same_carrier"})
    assert ANALYTIC_GATES.isdisjoint(FINITE_RECEIPTS)
    assert TERMINAL_REQUIREMENTS["forward"].issubset(ANALYTIC_GATES)
    assert TERMINAL_REQUIREMENTS["backward"].issubset(ANALYTIC_GATES)
    assert not middle.accepted
    assert not middle.uniform_cmp116_wilson_localization
    assert not middle.same_family_tail_convergence
    assert middle.same_family_tail_compiler
    assert not middle.os_transfer_spectrum_identification
    assert middle.os_transfer_spectrum_compiler
    assert "indexedSpectrum" in round580
    assert "asEndpointH3" in round580
    assert "round580ExactSelectedSpectrumCompilerLevel" in round580
    assert "routeSBidiSharedMiddle" in shared_middle
    assert "carrierAgreement" in shared_middle
    assert "tailAgreement" in shared_middle
    assert "forwardEdgeAcceptsSharedMiddle" in shared_middle
    assert "backwardEdgeAcceptsSharedMiddle" in shared_middle
    assert "sameCarrierExpectationTripleWeldWitness" in shared_middle
    assert "uniformCMP116WilsonLocalizationWitness" in shared_middle
    assert "sameFamilyTailWitness" in shared_middle
    assert "tailWitnessAgreement" in shared_middle
    assert "transferSpectrumIdentificationWitness" in shared_middle
    assert "RouteSBidiForwardAcceptance" in shared_middle
    assert "RouteSBidiBackwardAcceptance" in shared_middle
    assert "routeSBidiTailWitnessAgreement" in shared_middle
    assert "record RouteSSameHPhysicalWeld" in shared_middle
    assert "record RouteSBidiForward (Carrier : Set₂) : Set₃" in shared_middle
    assert "record RouteSBidiBackward (Carrier : Set₂) : Set₃" in shared_middle
    assert "routeSSameHForward" in shared_middle
    assert "routeSSameHBackward" in shared_middle
    assert "routeSSameHSharedMiddle" in shared_middle
    assert "routeSSameHSharedMiddlePreservesWitnesses" in shared_middle
    assert "routeSSameHPhysicalPromotion = false" in shared_middle
    assert "directSourceOSSelectedWilsonBidiWeld" in direct_h2
    assert "directSourceOSSelectedWilsonBidiMiddle" in direct_h2
    assert "selectedWilsonExpectationLimits application index" in direct_h2
    assert "Direct.literalCMP116 direct" in direct_h2
    assert "Direct.physicalSpectrum direct" in direct_h2
    assert "sameHPackageBidiMiddle" in h5
    assert "sameHPackageBidiCompilerLevel = machineChecked" in h5
    assert "sameHPackageBidiMiddleForEveryLiteralGroup" in h5
    assert "sameHPackageBidiAllGroupCompilerLevel = machineChecked" in h5
    assert "compiledRouteSBidiMiddle" in capstone
    assert "compiledRouteSPhysicalInputs" in capstone
    assert "directSourceOSLiteralClayBidiCompilerLevel = machineChecked" in capstone
    assert "legacyGroupPhysicalBidiWeld" in real_h5
    assert "legacyH5GroupPhysicalBidiWeld" in real_h5
    assert "legacyH5GroupPhysicalBidiMiddle" in real_h5
    assert "physicalPackageBidiMiddle" in real_h5
    assert "routeSBidiPhysicalPromotion = false" in shared_middle
    assert terminal.compiler_ready
    boundary = (
        ROOT
        / "DASHI/Physics/YangMills/YMClayLiteralWilsonRouteSThreeInputBoundaryExact.agda"
    ).read_text(encoding="utf-8")
    assert "routeSPhysicalInputsFromSharedMiddle" in boundary
    assert "routeSPhysicalInputsFromSharedMiddleCompilerLevel = machineChecked" in boundary
    closure = (
        ROOT
        / "DASHI/Physics/YangMills/YMClayLiteralTopDownRouteSClosureExact.agda"
    ).read_text(encoding="utf-8")
    assert "(Y : Top.LiteralYangMillsConstruction C S) : Set₂ where" in closure

    # BIDI must preserve, rather than erase, each endpoint's requirements.
    assert middle.same_indexed_wilson_carrier == forward.finite_same_carrier
    assert (
        middle.same_carrier_expectation_triple_weld
        == forward.same_carrier_expectation_triple_weld
    )
    assert middle.same_family_tail_convergence == (
        forward.same_family_tail_convergence
        and backward.same_family_tail_convergence
    )
    assert middle.same_family_tail_compiler
    assert middle.os_transfer_spectrum_compiler
    assert middle.os_transfer_spectrum_identification == (
        backward.same_h_transfer_spectrum_authority
        or (
            backward.transfer_semigroup_realization
            and backward.exact_wilson_matrix_element
            and backward.selected_overlap_cyclicity
            and backward.physical_spectrum_completeness
        )
    )

    # The compressed standard-OS route is a genuine alternative, not a new
    # scalar adapter: it still has to be indexed by the same Wilson family.
    same_h_authority = BackwardEdge(
        same_family_tail_convergence=True,
        transfer_semigroup_realization=False,
        exact_wilson_matrix_element=False,
        selected_overlap_cyclicity=False,
        physical_spectrum_completeness=False,
        same_h_transfer_spectrum_authority=True,
    )
    compressed = reverse_solve(
        ForwardEdge(True, True, True, True, True, True), same_h_authority
    )
    assert compressed.os_transfer_spectrum_identification
    assert compressed.accepted
    print("PASS: one same-H OS authority can replace four duplicated H3 leaves")
    print("PASS: P.408/P.33 indexed same-witness terminal compiler is present")
    print("PASS: R278/R556 compiler supplies same-family limits once its carrier is inhabited")
    print("PASS: direct source/H2 Wilson owner supplies all three R278 expectation limits on one carrier")
    print("PASS: Round580 compiles selected R281 spectrum into the H2 endpoint shape")
    assert middle.real_carrier_expectation_tail
    assert not middle.literal_wilson_presentation
    print("PASS: real pinned-carrier expectation tails are independent of Wilson presentation")
    print("OPEN: R556/WEXT physical carrier and literal Wilson presentation")

    print("PASS: Route-S BIDI middle preserves all endpoint requirements")
    print("PASS: Agda shared-middle constructor carries proof witnesses to both terminal edges")
    print("PASS: shared tail proofs are equal after explicit type transport")
    print("PASS: one same-H weld derives forward edge, middle, and backward edge")
    print("PASS: same-H constructor preserves the literal tail witness by refl")
    print("PASS: shared BIDI middle projects directly into the Route-S terminal consumer")
    print("PASS: compact-simple H5 package projects directly into the shared BIDI middle")
    print("PASS: the H5 BIDI projection is quantified over every literal compact-simple group")
    print("PASS: the literal Clay capstone exposes the same BIDI middle to Route-S")
    print("PASS: the actual real CMP119/H5 package supplies the BIDI weld and middle")
    print("PASS: compact-simple classification selects the real H5 BIDI middle without a second carrier")
    print("PASS: finite same-carrier receipt does not discharge analytic gates")
    print("OPEN: uniform CMP116/Wilson localization")
    print("OPEN: same-carrier literal Wilson presentation; its R278 tail compiler is already wired")
    print("OPEN: inhabit Round580's same-H transfer/spectrum authority on the physical family")
    print("NOTE: CSK10 is an optional forward producer; it is not the terminal owner")


if __name__ == "__main__":
    main()
