module DASHI.Physics.YangMills.YMClayE1OriginalDyadicRefinementSourceExact where

------------------------------------------------------------------------
-- Actual dyadic refinement on the original SU(N) Wilson/Haar family.
-- Reuses light99, native group-valued holonomy, and real ordered algebra.
-- Separate signed observable-transport and normalized measure residuals.
-- Source-written pending MCP kernel; no new axioms, no claimed uniform
-- physical estimate, no physical volume trajectory or Clay promotion.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality using
  (cong; cong₂; sym; trans; subst)
open import DASHI.Foundations.RealAnalysisAxioms
  using (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; absℝ; _≤ℝ_; _<ℝ_;
         ≤ℝ-refl; ≤ℝ-trans; absZero; subSelf; strictToNonnegative;
         absAddSubadditive; subAddCancelMiddle; +-mono-≤;
         +-identityʳ)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.Foundations.CMP119AntigravityRealGibbsDensityPositiveExact as Exp
import DASHI.Physics.YangMills.BalabanRealSequenceLimitByVanishingErrorExact as Seq
import DASHI.Physics.YangMills.BalabanCanonicalRealLimitAlgebraExact as RealLimit
import DASHI.Physics.YangMills.BalabanNormalizedExpectationConvergenceExact as Quotient
import DASHI.Physics.YangMills.BalabanNormalizedCylinderExpectationLimitExact as Division
import DASHI.Physics.YangMills.YMClayE1OriginalSUNFiniteCylinderLawsExact as E1
import DASHI.Physics.YangMills.YMClayE1OriginalNormalizedRefinementCauchyExact as Ref
import DASHI.Physics.YangMills.YMClaySUNNativeBlockedPositiveHolonomyExact as Block
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.YMClayOriginalVariableWilsonCovarianceSourceExact as Wilson

-- Use the literal native Block.FineTail at l=1, not a fresh carrier.
nextCutoff : Nat → Nat
nextCutoff m = 1 + m * 2

nextCutoffIsTowerIndex : ∀ m → nextCutoff m ≡ m + suc m
nextCutoffIsTowerIndex m =
  trans (cong suc (ℕP.*-suc m 1))
    (trans (cong (λ k → suc (m + k)) (ℕP.*-identityʳ m))
      (sym (ℕP.+-suc m m)))

dyadicCutoff : Nat → Nat → Nat
dyadicCutoff root zero = root
dyadicCutoff root (suc stage) = nextCutoff (dyadicCutoff root stage)

successorBelowNextCutoff : ∀ m → suc m ≤ nextCutoff m
successorBelowNextCutoff m =
  subst (λ k → suc m ≤ k)
    (sym (trans (nextCutoffIsTowerIndex m) (ℕP.+-suc m m)))
    (s≤s (ℕP.m≤m+n m m))

stageBelowDyadicCutoff : ∀ root stage → stage ≤ dyadicCutoff root stage
stageBelowDyadicCutoff root zero = z≤n
stageBelowDyadicCutoff root (suc stage) =
  ℕP.≤-trans (s≤s (stageBelowDyadicCutoff root stage))
    (successorBelowNextCutoff (dyadicCutoff root stage))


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

  SelectedNativeCylinderAlgebraHere : Set₁
  SelectedNativeCylinderAlgebraHere =
    E1.SelectedNativeCylinderAlgebra
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  actualSelectedSequenceHere =
    Ref.actualSelectedSequence
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  nativeMeasureHere =
    E1.nativeMeasure
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  PhysicalRealCauchyHere =
    Ref.PhysicalRealCauchyHere
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  PhysicalRealConvergesHere =
    Ref.PhysicalRealConvergesHere
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  realCutoffTailHere =
    Ref.realCutoffTailHere
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  physicalCauchyFromVanishingCutoffTailHere =
    Ref.physicalCauchyFromVanishingCutoffTailHere
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  -- Same physical Wilson source evaluated on a literal blocked coarse
  -- observable, NOT the independently chosen bare coarse measure.
  coarsePullbackMoment :
    (selection : SelectedNativeCylinderAlgebraHere) →
    E1.Observable selection → Nat → ℝ
  coarsePullbackMoment selection observable m =
    Physical.normalizedExpectation (nativeMeasureHere (nextCutoff m))
      (λ fine → E1.selectedSection selection observable m
        (Block.nativeSUNBlockLinks {m = m} {l = 1} theory fine))

  observableTransportResidual :
    (selection : SelectedNativeCylinderAlgebraHere) →
    E1.Observable selection → Nat → ℝ
  observableTransportResidual selection observable m =
    actualSelectedSequenceHere selection observable (nextCutoff m)
      -ℝ coarsePullbackMoment selection observable m

  normalizedMeasureResidual :
    (selection : SelectedNativeCylinderAlgebraHere) →
    E1.Observable selection → Nat → ℝ
  normalizedMeasureResidual selection observable m =
    coarsePullbackMoment selection observable m
      -ℝ actualSelectedSequenceHere selection observable m

  actualDyadicRefinementResidual :
    (selection : SelectedNativeCylinderAlgebraHere) →
    E1.Observable selection → Nat → ℝ
  actualDyadicRefinementResidual selection observable m =
    actualSelectedSequenceHere selection observable (nextCutoff m)
      -ℝ actualSelectedSequenceHere selection observable m

  -- Exact signed decomposition: separates observable transport from
  -- change of normalized law. All exceptional sectors are retained in
  -- the original fine integral, not discarded or implicitly bounded.
  actualDyadicResidualSplit :
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.Observable selection) → ∀ m →
    actualDyadicRefinementResidual selection observable m
      ≡ observableTransportResidual selection observable m
        +ℝ normalizedMeasureResidual selection observable m
  actualDyadicResidualSplit selection observable m =
    sym (subAddCancelMiddle
      (actualSelectedSequenceHere selection observable (nextCutoff m))
      (coarsePullbackMoment selection observable m)
      (actualSelectedSequenceHere selection observable m))

  -- For observables actually transported by this holonomy map, the
  -- observable residual vanishes. This is a theorem with a pointwise
  -- same-observable hypothesis, not an assertion about arbitrary words.
  exactTransportKillsObservableResidual :
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.Observable selection) →
    ∀ m →
    (∀ fine →
      E1.selectedSection selection observable (nextCutoff m) fine
        ≡ E1.selectedSection selection observable m
          (Block.nativeSUNBlockLinks {m = m} {l = 1} theory fine)) →
    observableTransportResidual selection observable m ≡ 0ℝ
  exactTransportKillsObservableResidual selection observable m same =
    trans
      (cong (λ value → value -ℝ coarsePullbackMoment selection observable m)
        (Wilson.originalWilsonExpectationExtensional
          theory traceData exponential beta oneLink bilateral
          (Quotient.divide quotient) (nextCutoff m)
          (E1.selectedSection selection observable (nextCutoff m))
          (λ fine → E1.selectedSection selection observable m
            (Block.nativeSUNBlockLinks {m = m} {l = 1} theory fine))
          same))
      (subSelf (coarsePullbackMoment selection observable m))

  actualDyadicResidualBound :
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.Observable selection) →
    ∀ m (transportBudget measureBudget : ℝ) →
    absℝ (observableTransportResidual selection observable m)
      ≤ℝ transportBudget →
    absℝ (normalizedMeasureResidual selection observable m)
      ≤ℝ measureBudget →
    absℝ (actualDyadicRefinementResidual selection observable m)
      ≤ℝ transportBudget +ℝ measureBudget
  actualDyadicResidualBound selection observable m
      transportBudget measureBudget transportBound measureBound =
    ≤ℝ-trans
      (subst (λ value → absℝ value
        ≤ℝ absℝ (observableTransportResidual selection observable m)
          +ℝ absℝ (normalizedMeasureResidual selection observable m))
        (sym (actualDyadicResidualSplit selection observable m))
        (absAddSubadditive
          (observableTransportResidual selection observable m)
          (normalizedMeasureResidual selection observable m)))
      (+-mono-≤ transportBound measureBound)

  -- Reindex only the actual physical sequence. No claim of convergence
  -- on intermediate lattice sizes is inferred from this subsequence.
  actualDyadicSequence :
    Nat → (selection : SelectedNativeCylinderAlgebraHere) →
    E1.Observable selection → Nat → ℝ
  actualDyadicSequence root selection observable stage =
    actualSelectedSequenceHere selection observable (dyadicCutoff root stage)

  actualDyadicCauchyFromSourceBudgets :
    (root : Nat) →
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.Observable selection) →
    (transportBudget measureBudget : Nat → ℝ) →
    (∀ stage →
      absℝ (observableTransportResidual selection observable
        (dyadicCutoff root stage)) ≤ℝ transportBudget stage) →
    (∀ stage →
      absℝ (normalizedMeasureResidual selection observable
        (dyadicCutoff root stage)) ≤ℝ measureBudget stage) →
    (∀ epsilon → 0ℝ <ℝ epsilon →
      Σ Nat (λ threshold →
        ∀ start count → threshold ≤ start →
          realCutoffTailHere
            (λ stage → transportBudget stage +ℝ measureBudget stage)
            start count ≤ℝ epsilon)) →
    PhysicalRealCauchyHere (actualDyadicSequence root selection observable)
  actualDyadicCauchyFromSourceBudgets root selection observable
      transportBudget measureBudget transportBound measureBound tail =
    physicalCauchyFromVanishingCutoffTailHere
      (actualDyadicSequence root selection observable)
      (λ stage → transportBudget stage +ℝ measureBudget stage)
      (λ stage → actualDyadicResidualBound selection observable
        (dyadicCutoff root stage)
        (transportBudget stage) (measureBudget stage)
        (transportBound stage) (measureBound stage))
      tail

  -- Reverse check: if all original sizes converge, the cofinal dyadic
  -- sequence has exactly the same limit. The converse needs additional
  -- control and is deliberately not claimed.
  actualDyadicConvergenceFromFullConvergence :
    (root : Nat) →
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.Observable selection) →
    (target : ℝ) →
    PhysicalRealConvergesHere
      (actualSelectedSequenceHere selection observable) target →
    PhysicalRealConvergesHere
      (actualDyadicSequence root selection observable) target
  actualDyadicConvergenceFromFullConvergence root selection observable
      target converges epsilon positive
    with converges epsilon positive
  ... | threshold , bound =
    threshold , λ stage beyond →
      bound (dyadicCutoff root stage)
        (ℕP.≤-trans beyond (stageBelowDyadicCutoff root stage))
