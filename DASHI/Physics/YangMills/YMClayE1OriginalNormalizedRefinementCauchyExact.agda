module DASHI.Physics.YangMills.YMClayE1OriginalNormalizedRefinementCauchyExact where

------------------------------------------------------------------------
-- E1 physical-source boundary for the ACTUAL selected normalized
-- Wilson expectations on the variable original SU(N) periodic tori.
--
-- The accepted E1 telescope turns a uniform vanishing tail of adjacent
-- real increments into a constructive Cauchy sequence.  This module
-- applies that telescope to the genuine sequence
--
--     n |-> nativeExpectationHere n (E1.selectedSection selection observable)
--
-- and isolates the only still-missing physical source as a typed record:
-- an adjacent-increment majorant whose telescoping tails vanish uniformly
-- in the starting cutoff.
--
-- No continuum limit, completeness, clustering, spectral gap or Clay
-- claim is introduced.  The zero and unit selected observables give
-- kernel-checked nonempty instances of the source record.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_≤_)
open import Relation.Binary.PropositionalEquality using
  (cong; cong₂; sym; trans; subst)
open import DASHI.Foundations.RealAnalysisAxioms
  using (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; absℝ; _≤ℝ_; _<ℝ_;
         ≤ℝ-refl; ≤ℝ-trans; absZero; subSelf; strictToNonnegative;
         absAddSubadditive; subAddCancelMiddle; +-mono-≤;
         +-identityʳ)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieLatticeGauge as Gauge
import DASHI.Physics.YangMills.BalabanScalarCylinderExpectationLimitExact as Shared
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.Foundations.CMP119AntigravityRealGibbsDensityPositiveExact as Exp
import DASHI.Physics.YangMills.BalabanRealSequenceLimitByVanishingErrorExact as Seq
import DASHI.Physics.YangMills.BalabanCanonicalRealLimitAlgebraExact as RealLimit
import DASHI.Physics.YangMills.BalabanNormalizedExpectationConvergenceExact as Quotient
import DASHI.Physics.YangMills.BalabanNormalizedCylinderExpectationLimitExact as Division
import DASHI.Physics.YangMills.YMClayE1OriginalSUNFiniteCylinderLawsExact as E1

module GroupRefinement
    {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Haar.OneLinkProductHaar Carrier)
    (bilateral : Bilateral.OneLinkGroupBilateralHaar groupHere oneLink)
    (algebra : Shared.ScalarCylinderLimitAlgebra ℝ)
    (quotient :
      Quotient.RealQuotientConvergenceAuthority
        (Shared.Converges algebra))
    (division :
      Division.RealDivisionAlgebra
        algebra quotient)
  where

  SelectedNativeCylinderAlgebraHere : Set₁
  SelectedNativeCylinderAlgebraHere =
    E1.GroupSelectedFinite.SelectedNativeCylinderAlgebra
      groupHere value classValue exponential beta oneLink bilateral
      algebra quotient division

  ActualNativeFiniteIntegrationHere : Set₁
  ActualNativeFiniteIntegrationHere =
    E1.GroupSelectedFinite.ActualNativeFiniteIntegration
      groupHere value classValue exponential beta oneLink bilateral
      algebra quotient division

  nativeExpectationHere =
    E1.GroupSelectedFinite.nativeExpectation
      groupHere value classValue exponential beta oneLink bilateral
      algebra quotient division

  nativeSelectedExpectationZeroHere =
    E1.GroupSelectedFinite.nativeSelectedExpectationZero
      groupHere value classValue exponential beta oneLink bilateral
      algebra quotient division

  nativeSelectedExpectationOneHere =
    E1.GroupSelectedFinite.nativeSelectedExpectationOne
      groupHere value classValue exponential beta oneLink bilateral
      algebra quotient division

  PhysicalRealCauchyHere : (Nat → ℝ) → Set
  PhysicalRealCauchyHere =
    E1.GroupSelectedFinite.PhysicalRealCauchy
      groupHere value classValue exponential beta oneLink bilateral
      algebra quotient division

  PhysicalRealConvergesHere : (Nat → ℝ) → ℝ → Set
  PhysicalRealConvergesHere =
    E1.GroupSelectedFinite.PhysicalRealConverges
      groupHere value classValue exponential beta oneLink bilateral
      algebra quotient division

  realCutoffTailHere : (Nat → ℝ) → Nat → Nat → ℝ
  realCutoffTailHere =
    E1.GroupSelectedFinite.realCutoffTail
      groupHere value classValue exponential beta oneLink bilateral
      algebra quotient division

  physicalCauchyFromVanishingCutoffTailHere =
    E1.GroupSelectedFinite.physicalCauchyFromVanishingCutoffTail
      groupHere value classValue exponential beta oneLink bilateral
      algebra quotient division

  absDifferenceCommuteHere =
    E1.GroupSelectedFinite.absDifferenceCommute
      groupHere value classValue exponential beta oneLink bilateral
      algebra quotient division

  twoTimesHere =
    E1.GroupSelectedFinite.twoTimes
      groupHere value classValue exponential beta oneLink bilateral
      algebra quotient division

  ActualSelectedOriginalSUNConvergenceHere :
    ActualNativeFiniteIntegrationHere →
    SelectedNativeCylinderAlgebraHere → Set₁
  ActualSelectedOriginalSUNConvergenceHere =
    E1.GroupSelectedFinite.ActualSelectedOriginalSUNConvergence
      groupHere value classValue exponential beta oneLink bilateral
      algebra quotient division

  actualSelectedSequence :
    (selection : SelectedNativeCylinderAlgebraHere) →
    E1.GroupSelectedFinite.Observable selection →
    Nat → ℝ
  actualSelectedSequence selection observable n =
    nativeExpectationHere n (E1.GroupSelectedFinite.selectedSection selection observable)

  actualSelectedIncrement :
    (selection : SelectedNativeCylinderAlgebraHere) →
    E1.GroupSelectedFinite.Observable selection →
    Nat → ℝ
  actualSelectedIncrement selection observable n =
    absℝ
      (actualSelectedSequence selection observable (suc n)
       -ℝ actualSelectedSequence selection observable n)

  actualSelectedAdjacentBound :
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.GroupSelectedFinite.Observable selection) →
    ∀ n →
    absℝ
      (actualSelectedSequence selection observable (suc n)
       -ℝ actualSelectedSequence selection observable n)
    ≤ℝ actualSelectedIncrement selection observable n
  actualSelectedAdjacentBound selection observable n = ≤ℝ-refl

  -- The precise physical source still required after E1: an adjacent
  -- increment majorant for the actual selected original Wilson
  -- expectations whose finite telescoping tails vanish uniformly in the
  -- starting cutoff.  This is the only extra datum consumed below.
  record ActualNormalizedRefinementSource
      (selection : SelectedNativeCylinderAlgebraHere)
      (observable : E1.GroupSelectedFinite.Observable selection) : Set where
    field
      increment : Nat → ℝ
      adjacentBound :
        ∀ n →
        absℝ
          (actualSelectedSequence selection observable (suc n)
           -ℝ actualSelectedSequence selection observable n)
        ≤ℝ increment n
      tailVanishes :
        ∀ epsilon → 0ℝ <ℝ epsilon →
        Σ Nat (λ threshold →
          ∀ start count → threshold ≤ start →
            realCutoffTailHere increment start count ≤ℝ epsilon)

  open ActualNormalizedRefinementSource public

  actualSelectedCauchyFromSource :
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.GroupSelectedFinite.Observable selection) →
    ActualNormalizedRefinementSource selection observable →
    PhysicalRealCauchyHere
      (actualSelectedSequence selection observable)
  actualSelectedCauchyFromSource selection observable source =
    physicalCauchyFromVanishingCutoffTailHere
      (actualSelectedSequence selection observable)
      (increment source)
      (adjacentBound source)
      (tailVanishes source)

  actualSelectedCauchyFromCanonicalIncrement :
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.GroupSelectedFinite.Observable selection) →
    (tailVanishes :
      ∀ epsilon → 0ℝ <ℝ epsilon →
      Σ Nat (λ threshold →
        ∀ start count → threshold ≤ start →
          realCutoffTailHere
            (actualSelectedIncrement selection observable)
            start count
          ≤ℝ epsilon)) →
    PhysicalRealCauchyHere
      (actualSelectedSequence selection observable)
  actualSelectedCauchyFromCanonicalIncrement
      selection observable tailVanishes =
    actualSelectedCauchyFromSource selection observable
      (record
        { increment = actualSelectedIncrement selection observable
        ; adjacentBound = actualSelectedAdjacentBound selection observable
        ; tailVanishes = tailVanishes
        })

  tailOfPointwiseZero :
    (increment : Nat → ℝ) →
    (∀ n → increment n ≡ 0ℝ) →
    ∀ start count → realCutoffTailHere increment start count ≡ 0ℝ
  tailOfPointwiseZero increment zeroAt start zero = refl
  tailOfPointwiseZero increment zeroAt start (suc count) =
    trans
      (cong₂ _+ℝ_
        (tailOfPointwiseZero increment zeroAt (suc start) count)
        (zeroAt start))
      (+-identityʳ 0ℝ)

  constantSelectedIncrementZero :
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.GroupSelectedFinite.Observable selection) →
    (value : ℝ) →
    (pointwise :
      ∀ n → actualSelectedSequence selection observable n ≡ value) →
    ∀ n →
    actualSelectedIncrement selection observable n ≡ 0ℝ
  constantSelectedIncrementZero selection observable value pointwise n =
    trans
      (cong absℝ
        (cong₂ _-ℝ_ (pointwise (suc n)) (pointwise n)))
      (trans (cong absℝ (subSelf value)) absZero)

  pointwiseConstantSource :
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.GroupSelectedFinite.Observable selection) →
    (value : ℝ) →
    (pointwise :
      ∀ n → actualSelectedSequence selection observable n ≡ value) →
    ActualNormalizedRefinementSource selection observable
  pointwiseConstantSource selection observable value pointwise =
    record
      { increment = λ _ → 0ℝ
      ; adjacentBound = λ n →
          subst
            (λ x → x ≤ℝ 0ℝ)
            (sym
              (constantSelectedIncrementZero
                selection observable value pointwise n))
            ≤ℝ-refl
      ; tailVanishes = λ epsilon positive →
          zero , λ start count _ →
            subst
              (λ x → x ≤ℝ epsilon)
              (sym
                (tailOfPointwiseZero
                  (λ _ → 0ℝ)
                  (λ _ → refl)
                  start count))
              (strictToNonnegative positive)
      }

  actualSelectedZeroSource :
    (finite : ActualNativeFiniteIntegrationHere) →
    (selection : SelectedNativeCylinderAlgebraHere) →
    ActualNormalizedRefinementSource
      selection (E1.GroupSelectedFinite.zeroObservable selection)
  actualSelectedZeroSource finite selection =
    pointwiseConstantSource selection (E1.GroupSelectedFinite.zeroObservable selection) 0ℝ
      (λ n → nativeSelectedExpectationZeroHere finite selection n)

  actualSelectedOneSource :
    (finite : ActualNativeFiniteIntegrationHere) →
    (selection : SelectedNativeCylinderAlgebraHere) →
    ActualNormalizedRefinementSource
      selection (E1.GroupSelectedFinite.oneObservable selection)
  actualSelectedOneSource finite selection =
    pointwiseConstantSource selection (E1.GroupSelectedFinite.oneObservable selection) 1ℝ
      (λ n → nativeSelectedExpectationOneHere finite selection n)

  actualSelectedZeroCauchy :
    (finite : ActualNativeFiniteIntegrationHere) →
    (selection : SelectedNativeCylinderAlgebraHere) →
    PhysicalRealCauchyHere
      (actualSelectedSequence selection (E1.GroupSelectedFinite.zeroObservable selection))
  actualSelectedZeroCauchy finite selection =
    actualSelectedCauchyFromSource selection (E1.GroupSelectedFinite.zeroObservable selection)
      (actualSelectedZeroSource finite selection)

  actualSelectedOneCauchy :
    (finite : ActualNativeFiniteIntegrationHere) →
    (selection : SelectedNativeCylinderAlgebraHere) →
    PhysicalRealCauchyHere
      (actualSelectedSequence selection (E1.GroupSelectedFinite.oneObservable selection))
  actualSelectedOneCauchy finite selection =
    actualSelectedCauchyFromSource selection (E1.GroupSelectedFinite.oneObservable selection)
      (actualSelectedOneSource finite selection)

  physicalCauchyFromConverges :
    (sequence : Nat → ℝ) →
    (target : ℝ) →
    PhysicalRealConvergesHere sequence target →
    PhysicalRealCauchyHere sequence
  physicalCauchyFromConverges sequence target converges
      epsilon positive
    with converges epsilon positive
  ... | threshold , bound =
    threshold , λ left right leftBeyond rightBeyond →
      let
        leftTail = bound left leftBeyond
        rightTail =
          subst
            (λ x → x ≤ℝ epsilon)
            (absDifferenceCommuteHere target (sequence right))
            (bound right rightBeyond)
        triangle =
          ≤ℝ-trans
            (subst
              (λ x →
                absℝ x
                ≤ℝ absℝ (sequence left -ℝ target)
                  +ℝ absℝ (target -ℝ sequence right))
              (subAddCancelMiddle
                (sequence left) target (sequence right))
              (absAddSubadditive
                (sequence left -ℝ target)
                (target -ℝ sequence right)))
            (+-mono-≤ leftTail rightTail)
      in
      subst
        (λ x → absℝ (sequence left -ℝ sequence right) ≤ℝ x)
        (sym (twoTimesHere epsilon))
        triangle

  actualSelectedCauchyFromConvergence :
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.GroupSelectedFinite.Observable selection) →
    (target : ℝ) →
    PhysicalRealConvergesHere
      (actualSelectedSequence selection observable)
      target →
    PhysicalRealCauchyHere
      (actualSelectedSequence selection observable)
  actualSelectedCauchyFromConvergence selection observable target converges =
    physicalCauchyFromConverges
      (actualSelectedSequence selection observable)
      target
      converges

  actualSelectedCauchyFromSelectedConvergence :
    (finite : ActualNativeFiniteIntegrationHere) →
    (selection : SelectedNativeCylinderAlgebraHere) →
    ActualSelectedOriginalSUNConvergenceHere finite selection →
    ∀ observable →
    PhysicalRealCauchyHere
      (actualSelectedSequence selection observable)
  actualSelectedCauchyFromSelectedConvergence
      finite selection selected observable =
    actualSelectedCauchyFromConvergence selection observable
      (E1.GroupSelectedFinite.continuumExpectation selected observable)
      (E1.GroupSelectedFinite.originalWilsonCylinderConverges selected observable)

  ----------------------------------------------------------------------
  -- The remaining physical obligation is now explicit:
  --
  --   ActualNormalizedRefinementSource selection observable
  --
  -- for each selected original Wilson observable.  Exact partition
  -- identities or normalization alone do not inhabit it; the existing
  -- negative controls rule out that inference.  What is still needed is
  -- an actual adjacent-cutoff normalized increment estimate, or a
  -- same-object coupling/thermodynamic-limit source that yields one.
  ----------------------------------------------------------------------


-- Historical argument order remains only a compatibility specialization.

module _
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    {sequenceLimit : Seq.RealSequenceLimitByVanishingError}
    (limitLaws : RealLimit.CanonicalRealLimitLaws sequenceLimit)
    (quotient :
      Quotient.RealQuotientConvergenceAuthority
        (RealLimit.Converges sequenceLimit))
    (division :
      Division.RealDivisionAlgebra
        (RealLimit.canonicalCylinderAlgebra limitLaws) quotient)
  where

  open GroupRefinement (SUN.sunMatrixGroup theory)
    (Trace.matrixWilsonValue traceData) (Trace.sunTraceClass traceData)
    exponential beta oneLink (Bilateral.sunAsGroupBilateral theory oneLink bilateral)
    (RealLimit.canonicalCylinderAlgebra limitLaws) quotient division public
