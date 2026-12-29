#!/usr/bin/env python3
"""Exact negative control for the CMP119 selected-limit carrier.

The current Agda path in
``YangMillsFinitePhysicalMeasureLimitExact.agda`` defines the continuum value
as ``Seq.limit sequenceLimit finite_sequence`` and then supplies the selected
convergence receipt by reflexivity.  ``RealSequenceLimitByVanishingError``
does not, by itself, identify that selected value with a physical limit: its
``limit`` operation is an input together with a conditional error principle.

This executable model keeps the finite Wilson family fixed and varies only
the selected limit authority.  It proves that the finite receipts do not
determine the continuum expectation.  A physical tail witness must therefore
carry a target, a cutoff-uniform error bound, and a vanishing-error proof.

This is a negative control, not a Clay theorem and not a promotion.
Repository owners:
  * DASHI/Physics/YangMills/YangMillsFinitePhysicalMeasureLimitExact.agda
  * DASHI/Physics/YangMills/YangMillsClayPinnedCMP119CovarianceCarrierExact.agda
  * DASHI/Physics/YangMills/BalabanRealSequenceLimitByVanishingErrorExact.agda
"""

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable


Sequence = Callable[[int], Fraction]


@dataclass(frozen=True)
class FiniteWilsonReceipts:
    """The receipts available before a physical tail estimate."""

    finite_expectation: Sequence
    finite_normalized: bool
    finite_positive: bool
    finite_reflection_positive: bool


@dataclass(frozen=True)
class LegacySelectedLimit:
    """The old carrier's unconstrained selected-limit interface."""

    receipts: FiniteWilsonReceipts
    selected_limit: Fraction

    def selected_converges_by_refl(self) -> bool:
        # This models `Converges sequence (Seq.limit sequence)` = refl.
        return True


@dataclass(frozen=True)
class PhysicalTailWitness:
    """The missing same-family input, in executable form."""

    target: Fraction
    error: Sequence
    error_vanishes: bool
    error_bound: bool

    def certifies_target(self) -> bool:
        return self.error_vanishes and self.error_bound


def same_finite_family_with_two_authorities() -> tuple[
    LegacySelectedLimit, LegacySelectedLimit
]:
    # A bounded, positive, normalized finite receipt with no supplied tail
    # estimate.  It is deliberately nonconstant, so the canonical constant
    # limit law does not decide its selected value.
    zero: Sequence = lambda cutoff: Fraction(cutoff % 2)
    receipts = FiniteWilsonReceipts(
        finite_expectation=zero,
        finite_normalized=True,
        finite_positive=True,
        finite_reflection_positive=True,
    )
    return (
        LegacySelectedLimit(receipts, Fraction(0)),
        LegacySelectedLimit(receipts, Fraction(1)),
    )


def main() -> None:
    first, second = same_finite_family_with_two_authorities()

    assert first.receipts == second.receipts
    assert first.selected_converges_by_refl()
    assert second.selected_converges_by_refl()
    assert first.selected_limit != second.selected_limit

    # For the alternating finite sequence, target 1 cannot be certified by a
    # zero error.  The missing physical estimate must be supplied rather than
    # inferred from boundedness or finite reflection positivity.
    zero_error: Sequence = lambda _cutoff: Fraction(0)
    false_target = PhysicalTailWitness(
        target=Fraction(1),
        error=zero_error,
        error_vanishes=True,
        error_bound=False,
    )
    assert not false_target.certifies_target()

    print("PASS: identical finite Wilson receipts admit two legacy limits")
    print("PASS: legacy selected convergence is reflexive for both authorities")
    print("PASS: zero-error physical tail witness rejects the false target")
    print("OPEN: supply target/error/vanishing bounds on the actual family")


if __name__ == "__main__":
    main()
