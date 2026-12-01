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
  using (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; absℝ; _≤ℝ_; _<ℝ_;
         ≤ℝ-refl; ≤ℝ-trans; absZero; subSelf; strictToNonnegative;
         absAddSubadditive; subAddCancelMiddle; +-mono-≤;
         +-identityʳ; *-comm; *-assoc; mulOneʳ; subMulDistributes;
         +-comm; subNonnegative; subAddCancel; absMul;
         mulNonnegative; absOfNonnegative)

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
import DASHI.Physics.YangMills.YangMillsPhysicalFiniteMeasureCylinderAlgebraExact as Finite
import DASHI.Physics.YangMills.YMClayE1OriginalSUNDependentCylinderExact as Native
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

  -- The old side-four cross-numerator theorem requested positive
  -- division cancellation as a separate input. On the accepted E1
  -- source it follows from the already-selected quotient scale and
  -- self laws. No inverse authority or fresh scalar field axiom.
  partitionCancellationFromExistingDivision :
    ∀ numerator z →
    Quotient.Nonzero quotient z →
    Quotient.divide quotient numerator z *ℝ z ≡ numerator
  partitionCancellationFromExistingDivision numerator z nonzero =
    trans (*-comm (Quotient.divide quotient numerator z) z)
      (trans
        (sym (Division.divideScaleNumerator division z numerator z nonzero))
        (trans
          (cong (λ value → Quotient.divide quotient value z)
            (*-comm z numerator))
          (trans
            (Division.divideScaleNumerator division numerator z z nonzero)
            (trans
              (cong (λ value → numerator *ℝ value)
                (Division.divideSelf division z nonzero))
              (mulOneʳ numerator)))))

  ActualNativeFiniteIntegrationHere =
    Ref.ActualNativeFiniteIntegrationHere
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  LinksAt : Nat → Set
  LinksAt =
    Native.ActualLinks theory traceData exponential beta oneLink bilateral
      (Quotient.divide quotient)

  sourcePartition : Nat → ℝ
  sourcePartition n = Physical.partitionFunction (nativeMeasureHere n)

  sourceNumerator : (n : Nat) → (LinksAt n → ℝ) → ℝ
  sourceNumerator n = Finite.unnormalizedNumerator (nativeMeasureHere n)

  sourceMoment : (n : Nat) → (LinksAt n → ℝ) → ℝ
  sourceMoment n = Physical.normalizedExpectation (nativeMeasureHere n)

  sourceMomentTimesPartition :
    (finite : ActualNativeFiniteIntegrationHere) →
    ∀ n (test : LinksAt n → ℝ) →
    sourceMoment n test *ℝ sourcePartition n ≡ sourceNumerator n test
  sourceMomentTimesPartition finite n test =
    partitionCancellationFromExistingDivision
      (sourceNumerator n test) (sourcePartition n)
      (E1.nonzero finite n)

  -- One source-level cross numerator for any two genuine native
  -- cutoff tests. Specialize it below to the native dyadic block map;
  -- the finite scalar proof is shared by all actual selected words.
  nativeMomentCrossNumerator :
    ∀ fine coarse → (LinksAt fine → ℝ) → (LinksAt coarse → ℝ) → ℝ
  nativeMomentCrossNumerator fine coarse f b =
    sourceNumerator fine f *ℝ sourcePartition coarse
      -ℝ sourceNumerator coarse b *ℝ sourcePartition fine

  nativeMomentCrossFactor :
    (finite : ActualNativeFiniteIntegrationHere) →
    ∀ fine coarse (f : LinksAt fine → ℝ) (b : LinksAt coarse → ℝ) →
    nativeMomentCrossNumerator fine coarse f b
      ≡ (sourceMoment fine f -ℝ sourceMoment coarse b)
        *ℝ (sourcePartition fine *ℝ sourcePartition coarse)
  nativeMomentCrossFactor finite fine coarse f b =
    let
      ef = sourceMoment fine f
      eb = sourceMoment coarse b
      zf = sourcePartition fine
      zb = sourcePartition coarse
    in
    trans
      (cong₂ _-ℝ_
        (cong (λ numerator → numerator *ℝ zb)
          (sym (sourceMomentTimesPartition finite fine f)))
        (cong (λ numerator → numerator *ℝ zf)
          (sym (sourceMomentTimesPartition finite coarse b))))
      (trans
        (cong₂ _-ℝ_ (*-assoc ef zf zb)
          (trans (*-assoc eb zb zf)
            (cong (λ value → eb *ℝ value) (*-comm zb zf))))
        (sym (subMulDistributes ef eb (zf *ℝ zb))))

  actualCoarsePullbackNumerator :
    (selection : SelectedNativeCylinderAlgebraHere) →
    E1.Observable selection → Nat → ℝ
  actualCoarsePullbackNumerator selection observable m =
    sourceNumerator (nextCutoff m)
      (λ fine → E1.selectedSection selection observable m
        (Block.nativeSUNBlockLinks {m = m} {l = 1} theory fine))

  actualCoarseBareNumerator :
    (selection : SelectedNativeCylinderAlgebraHere) →
    E1.Observable selection → Nat → ℝ
  actualCoarseBareNumerator selection observable m =
    sourceNumerator m (E1.selectedSection selection observable m)

  actualDyadicCrossNumerator :
    (selection : SelectedNativeCylinderAlgebraHere) →
    E1.Observable selection → Nat → ℝ
  actualDyadicCrossNumerator selection observable m =
    actualCoarsePullbackNumerator selection observable m
      *ℝ sourcePartition m
      -ℝ actualCoarseBareNumerator selection observable m
      *ℝ sourcePartition (nextCutoff m)

  -- Lift the existing fixed-side normalized cross-numerator
  -- factorization to every literal native dyadic refinement.
  -- Both partitions are the original Wilson partitions; no equality
  -- of bare coarse and fine pushed-forward laws is asserted.
  actualDyadicCrossNumeratorFactor :
    (finite : ActualNativeFiniteIntegrationHere) →
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.Observable selection) → ∀ m →
    actualDyadicCrossNumerator selection observable m
      ≡ normalizedMeasureResidual selection observable m
        *ℝ (sourcePartition (nextCutoff m) *ℝ sourcePartition m)
  actualDyadicCrossNumeratorFactor finite selection observable m =
    nativeMomentCrossFactor finite (nextCutoff m) m
      (λ fine → E1.selectedSection selection observable m
        (Block.nativeSUNBlockLinks {m = m} {l = 1} theory fine))
      (E1.selectedSection selection observable m)

  -- Order reflection of multiplication by the actual partition follows
  -- from positive linear division, not a new uniform partition lower
  -- bound. This is valid at each cutoff independently.
  divideMonotoneNumerator :
    ∀ a b z → Quotient.Nonzero quotient z → a ≤ℝ b →
    Quotient.divide quotient a z ≤ℝ Quotient.divide quotient b z
  divideMonotoneNumerator a b z nonzero order =
    let
      d = b -ℝ a
      qa = Quotient.divide quotient a z
      qd = Quotient.divide quotient d z
      dNonnegative = subNonnegative {a = b} {b = a} order
      qdNonnegative = Division.dividePreservesNonnegative division
        d z dNonnegative nonzero
      sumIsB = trans (+-comm a d) (subAddCancel b a)
      quotientSum = trans
        (sym (Division.divideAddNumerator division a d z nonzero))
        (cong (λ value → Quotient.divide quotient value z) sumIsB)
    in
    subst (λ value → qa ≤ℝ value) quotientSum
      (subst (λ value → value ≤ℝ qa +ℝ qd) (+-identityʳ qa)
        (+-mono-≤ (≤ℝ-refl {a = qa}) qdNonnegative))

  divideScaledPartition :
    ∀ a z → Quotient.Nonzero quotient z →
    Quotient.divide quotient (a *ℝ z) z ≡ a
  divideScaledPartition a z nonzero =
    trans (Division.divideScaleNumerator division a z z nonzero)
      (trans (cong (λ value → a *ℝ value)
        (Division.divideSelf division z nonzero)) (mulOneʳ a))

  cancelPartitionOrder :
    ∀ a b z → Quotient.Nonzero quotient z →
    a *ℝ z ≤ℝ b *ℝ z → a ≤ℝ b
  cancelPartitionOrder a b z nonzero order =
    subst (λ value → value ≤ℝ b) (divideScaledPartition a z nonzero)
      (subst (λ value →
        Quotient.divide quotient (a *ℝ z) z ≤ℝ value)
        (divideScaledPartition b z nonzero)
        (divideMonotoneNumerator (a *ℝ z) (b *ℝ z) z nonzero order))

  sourcePartitionNonnegative :
    (finite : ActualNativeFiniteIntegrationHere) →
    ∀ n → 0ℝ ≤ℝ sourcePartition n
  sourcePartitionNonnegative finite n =
    subst (λ value → 0ℝ ≤ℝ value)
      (sym (Finite.partitionFunctionIsDensityIntegral (E1.integrals finite n)))
      (Finite.haarIntegralPositive (E1.integrals finite n)
        (Physical.density (nativeMeasureHere n))
        (Finite.densityNonnegative (E1.integrals finite n)))

  -- A relative cross-numerator estimate yields a normalized source
  -- bound without requiring inf_n Z_n > 0, for any two actual native
  -- cutoffs. No estimate on the cross numerator itself is assumed true.
  nativeRelativeCrossBudgetBoundsMomentDefect :
    (finite : ActualNativeFiniteIntegrationHere) →
    ∀ fine coarse (f : LinksAt fine → ℝ) (b : LinksAt coarse → ℝ)
      budget →
    absℝ (nativeMomentCrossNumerator fine coarse f b)
      ≤ℝ budget *ℝ (sourcePartition fine *ℝ sourcePartition coarse) →
    absℝ (sourceMoment fine f -ℝ sourceMoment coarse b) ≤ℝ budget
  nativeRelativeCrossBudgetBoundsMomentDefect
      finite fine coarse f b budget crossBound =
    let
      d = sourceMoment fine f -ℝ sourceMoment coarse b
      zf = sourcePartition fine
      zb = sourcePartition coarse
      product = zf *ℝ zb
      productNonnegative = mulNonnegative
        (sourcePartitionNonnegative finite fine)
        (sourcePartitionNonnegative finite coarse)
      absFactor = trans
        (cong absℝ (nativeMomentCrossFactor finite fine coarse f b))
        (trans (absMul d product)
          (cong (λ value → absℝ d *ℝ value)
            (absOfNonnegative productNonnegative)))
      factored = subst (λ value → value ≤ℝ budget *ℝ product)
        absFactor crossBound
      reassociated = subst
        (λ value → (absℝ d *ℝ zf) *ℝ zb ≤ℝ value)
        (sym (*-assoc budget zf zb))
        (subst (λ value → value ≤ℝ budget *ℝ product)
          (sym (*-assoc (absℝ d) zf zb)) factored)
      cancelBare = cancelPartitionOrder (absℝ d *ℝ zf)
        (budget *ℝ zf) zb (E1.nonzero finite coarse) reassociated
    in
    cancelPartitionOrder (absℝ d) budget zf
      (E1.nonzero finite fine) cancelBare

  actualRelativeCrossBudgetBoundsMeasureResidual :
    (finite : ActualNativeFiniteIntegrationHere) →
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.Observable selection) →
    ∀ m budget →
    absℝ (actualDyadicCrossNumerator selection observable m)
      ≤ℝ budget *ℝ
        (sourcePartition (nextCutoff m) *ℝ sourcePartition m) →
    absℝ (normalizedMeasureResidual selection observable m) ≤ℝ budget
  actualRelativeCrossBudgetBoundsMeasureResidual
      finite selection observable m budget =
    nativeRelativeCrossBudgetBoundsMomentDefect finite (nextCutoff m) m
      (λ fine → E1.selectedSection selection observable m
        (Block.nativeSUNBlockLinks {m = m} {l = 1} theory fine))
      (E1.selectedSection selection observable m) budget

  -- Construct the entire compatible observable family from ONE root
  -- test, using the native holonomy at every refinement. This is not
  -- a chosen independent sequence of test functions. The root test
  -- can be a genuine original gauge-invariant Wilson word. Physical
  -- spacing/support calibration and pointwise gauge/continuity proofs
  -- must still be attached for a continuum local-field application.
  iteratedNativeTest :
    (root : Nat) → (LinksAt root → ℝ) →
    (stage : Nat) → LinksAt (dyadicCutoff root stage) → ℝ
  iteratedNativeTest root test zero links = test links
  iteratedNativeTest root test (suc stage) fine =
    iteratedNativeTest root test stage
      (Block.nativeSUNBlockLinks
        {m = dyadicCutoff root stage} {l = 1} theory fine)

  iteratedNativeTestTransport :
    ∀ root (test : LinksAt root → ℝ) stage
      (fine : LinksAt (dyadicCutoff root (suc stage))) →
    iteratedNativeTest root test (suc stage) fine
      ≡ iteratedNativeTest root test stage
        (Block.nativeSUNBlockLinks
          {m = dyadicCutoff root stage} {l = 1} theory fine)
  iteratedNativeTestTransport root test stage fine = refl

  iteratedNativeMoment :
    (root : Nat) → (LinksAt root → ℝ) → Nat → ℝ
  iteratedNativeMoment root test stage =
    sourceMoment (dyadicCutoff root stage)
      (iteratedNativeTest root test stage)

  iteratedNativeCrossNumerator :
    (root : Nat) → (LinksAt root → ℝ) → Nat → ℝ
  iteratedNativeCrossNumerator root test stage =
    nativeMomentCrossNumerator
      (dyadicCutoff root (suc stage)) (dyadicCutoff root stage)
      (iteratedNativeTest root test (suc stage))
      (iteratedNativeTest root test stage)

  -- Direct physical-source target for a compatible holonomy word:
  -- only the normalized-law cross defect remains. No separate
  -- observable-transport estimate is needed on this exact family.
  iteratedNativeCauchyFromRelativeCrossTail :
    (finite : ActualNativeFiniteIntegrationHere) →
    (root : Nat) → (test : LinksAt root → ℝ) →
    (budget : Nat → ℝ) →
    (∀ stage →
      absℝ (iteratedNativeCrossNumerator root test stage)
        ≤ℝ budget stage *ℝ
          (sourcePartition (dyadicCutoff root (suc stage))
            *ℝ sourcePartition (dyadicCutoff root stage))) →
    (∀ epsilon → 0ℝ <ℝ epsilon →
      Σ Nat (λ threshold →
        ∀ start count → threshold ≤ start →
          realCutoffTailHere budget start count ≤ℝ epsilon)) →
    PhysicalRealCauchyHere (iteratedNativeMoment root test)
  iteratedNativeCauchyFromRelativeCrossTail finite root test budget
      crossBound tail =
    physicalCauchyFromVanishingCutoffTailHere
      (iteratedNativeMoment root test) budget
      (λ stage → nativeRelativeCrossBudgetBoundsMomentDefect finite
        (dyadicCutoff root (suc stage)) (dyadicCutoff root stage)
        (iteratedNativeTest root test (suc stage))
        (iteratedNativeTest root test stage)
        (budget stage) (crossBound stage))
      tail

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
