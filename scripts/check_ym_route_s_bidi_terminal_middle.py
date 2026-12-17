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
  * OS/H3 consumer: DASHI/Physics/YangMills/
    YangMillsClayCMP119CoreSemigroupH3Exact.agda

The sets below are the normalized interfaces, not claims that the analytic
fields are already inhabited.
"""

from dataclasses import dataclass


@dataclass(frozen=True)
class ForwardEdge:
    finite_same_carrier: bool
    same_carrier_expectation_triple_weld: bool
    uniform_cmp116_wilson_localization: bool
    same_family_tail_convergence: bool


@dataclass(frozen=True)
class BackwardEdge:
    same_family_tail_convergence: bool
    transfer_semigroup_realization: bool
    exact_wilson_matrix_element: bool
    selected_overlap_cyclicity: bool
    physical_spectrum_completeness: bool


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
    os_transfer_spectrum_identification: bool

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


FINITE_RECEIPTS = {
    "finite_same_carrier",
    "finite_w1_measure_identity",
    "finite_r445_deficit_bound",
    "all_times_index_shape",
}

ANALYTIC_GATES = {
    "same_carrier_expectation_triple_weld",
    "uniform_cmp116_wilson_localization",
    "same_family_tail_convergence",
    "os_transfer_spectrum_identification",
}


TERMINAL_REQUIREMENTS = {
    "forward": frozenset(
        {
            "same_carrier_expectation_triple_weld",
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
        os_transfer_spectrum_identification=(
            backward.transfer_semigroup_realization
            and backward.exact_wilson_matrix_element
            and backward.selected_overlap_cyclicity
            and backward.physical_spectrum_completeness
        ),
    )


def main() -> None:
    # Current repository state: finite geometry and indexing are paid, while
    # the three physical analytic gates are intentionally not asserted.
    forward = ForwardEdge(
        finite_same_carrier=True,
        same_carrier_expectation_triple_weld=False,
        uniform_cmp116_wilson_localization=False,
        same_family_tail_convergence=False,
    )
    backward = BackwardEdge(
        same_family_tail_convergence=False,
        transfer_semigroup_realization=False,
        exact_wilson_matrix_element=False,
        selected_overlap_cyclicity=False,
        physical_spectrum_completeness=False,
    )
    middle = reverse_solve(forward, backward)

    assert FINITE_RECEIPTS.issuperset({"finite_same_carrier"})
    assert ANALYTIC_GATES.isdisjoint(FINITE_RECEIPTS)
    assert TERMINAL_REQUIREMENTS["forward"].issubset(ANALYTIC_GATES)
    assert TERMINAL_REQUIREMENTS["backward"].issubset(ANALYTIC_GATES)
    assert not middle.accepted
    assert not middle.uniform_cmp116_wilson_localization
    assert not middle.same_family_tail_convergence
    assert not middle.os_transfer_spectrum_identification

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
    assert middle.os_transfer_spectrum_identification == (
        backward.transfer_semigroup_realization
        and backward.exact_wilson_matrix_element
        and backward.selected_overlap_cyclicity
        and backward.physical_spectrum_completeness
    )

    print("PASS: Route-S BIDI middle preserves all endpoint requirements")
    print("PASS: finite same-carrier receipt does not discharge analytic gates")
    print("OPEN: same-carrier rational/real expectation triple weld")
    print("OPEN: uniform CMP116/Wilson localization")
    print("OPEN: same-family thermodynamic/continuum tail convergence")
    print("OPEN: OS transfer semigroup realization")
    print("OPEN: exact Wilson matrix-element identity")
    print("OPEN: selected overlap/cyclicity")
    print("OPEN: physical-sector spectrum completeness")


if __name__ == "__main__":
    main()
