module DASHI.Physics.YangMills.YMClayE1NativeCenteredRefinementApplicationExact where

-- Apply the actual centered/marginal density estimate to light101's
-- genuine native sequence. No unrelated observable/limit carrier.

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


open import Data.Vec.Base using (Vec)
import DASHI.Physics.YangMills.YMClayNativeEffectiveRefinementCenteredSourceExact as Center
import DASHI.Physics.YangMills.YMClayE1OriginalDyadicRefinementSourceExact as DRef
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as CoreExp
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as Ordered
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayNative1024WeightedWilsonReindexExact as Cong
import DASHI.Physics.YangMills.YMClaySUNPeriodicWilsonDensityCoreExact as Density
import DASHI.Physics.YangMills.YMClayNativeBlockedPositiveHolonomyGaugeExact as NativeBlock
import DASHI.Physics.YangMills.YMClayW1VariableDyadicArityExact as Arity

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

  coreExp : CoreExp.StrictPositiveRealExponential
  coreExp = record
    { expReal = Exp.expReal exponential
    ; expPositive = Exp.expPositive exponential
    }

  Links = DRef.LinksAt theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  finiteMeasure = DRef.nativeMeasureHere theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  numerator = DRef.sourceNumerator theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  partition = DRef.sourcePartition theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  iterated = DRef.iteratedNativeTest theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  iteratedCross = DRef.iteratedNativeCrossNumerator theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  iteratedMoment = DRef.iteratedNativeMoment theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  FiniteIntegration = DRef.ActualNativeFiniteIntegrationHere theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  Cauchy = DRef.PhysicalRealCauchyHere theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  tailSum = DRef.realCutoffTailHere theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  Link = SUN.SUNMatrixElement theory

  Pointwise : (n : Nat) → (Links n → ℝ) → Set
  Pointwise n f =
    ∀ (left right : Links n) →
    (∀ bond → left bond ≡ right bond) → f left ≡ f right

  iteratedPointwise :
    ∀ root (test : Links root → ℝ) →
    Pointwise root test → ∀ stage →
    Pointwise (DRef.dyadicCutoff root stage) (iterated root test stage)
  iteratedPointwise root test ext zero = ext
  iteratedPointwise root test ext (suc stage) left right same =
    let m = DRef.dyadicCutoff root stage in
    iteratedPointwise root test ext stage
      (Block.nativeSUNBlockLinks {m = m} {l = 1} theory left)
      (Block.nativeSUNBlockLinks {m = m} {l = 1} theory right)
      (NativeBlock.nativeBlockedPositiveLinksPointwise {m = m} {l = 1}
        (Density.periodicSUNLinkGroup theory) left right same)

  numeratorExt :
    ∀ n (f g : Links n → ℝ) →
    (∀ links → f links ≡ g links) →
    numerator n f ≡ numerator n g
  numeratorExt n f g ext =
    Cong.productIntegralCongruent oneLink _ _
      (λ v → let links = Codec.decodeOriginalBonds (suc n) v in
        cong (λ x → Physical.density (finiteMeasure n) links *ℝ x)
          (ext links))

  vectorTest :
    ∀ root (test : Links root → ℝ) stage →
    Vec Link (Arity.pairCount (DRef.dyadicCutoff root stage)) → ℝ
  vectorTest root test stage v =
    iterated root test stage
      (Codec.decodeOriginalBonds (suc (DRef.dyadicCutoff root stage)) v)

  vectorRoundTripTest :
    ∀ root (test : Links root → ℝ) →
    Pointwise root test → ∀ stage links →
    iterated root test stage links ≡
      vectorTest root test stage
        (Codec.encodeOriginalBonds (suc (DRef.dyadicCutoff root stage)) links)
  vectorRoundTripTest root test ext stage links =
    sym (iteratedPointwise root test ext stage
      (Codec.decodeOriginalBonds (suc (DRef.dyadicCutoff root stage))
        (Codec.encodeOriginalBonds (suc (DRef.dyadicCutoff root stage)) links))
      links
      (Codec.originalBondsDecodeEncodeAt
        (suc (DRef.dyadicCutoff root stage)) links))

  module _ (ordered : Ordered.OneLinkOrderedHaarAlgebra oneLink) where

    nativeCrossHere = Center.nativeCross theory traceData coreExp beta oneLink bilateral
      (Quotient.divide quotient) ordered
    crossDensityHere = Center.crossDensity theory traceData coreExp beta oneLink bilateral
      (Quotient.divide quotient) ordered
    localCrossDensityHere = Center.localCrossDensity theory traceData coreExp beta oneLink bilateral
      (Quotient.divide quotient) ordered

    integral : ∀ {n} → (Vec Link n → ℝ) → ℝ
    integral = Haar.productIntegral oneLink

    iteratedCrossIsNativeCenteredCross :
      ∀ root (test : Links root → ℝ) →
      Pointwise root test → ∀ stage →
      iteratedCross root test stage ≡
        nativeCrossHere (DRef.dyadicCutoff root stage)
          (vectorTest root test stage)
    iteratedCrossIsNativeCenteredCross root test ext stage =
      let m = DRef.dyadicCutoff root stage in
      cong₂ _-ℝ_
        (cong (λ x → x *ℝ partition m)
          (numeratorExt (DRef.nextCutoff m)
            (iterated root test (suc stage))
            (λ links → vectorTest root test stage
              (Codec.encodeOriginalBonds (suc m)
                (Block.nativeSUNBlockLinks {m = m} {l = 1} theory links)))
            (λ links → vectorRoundTripTest root test ext stage
              (Block.nativeSUNBlockLinks {m = m} {l = 1} theory links))))
        (cong (λ x → x *ℝ partition (DRef.nextCutoff m))
          (numeratorExt m (iterated root test stage)
            (λ links → vectorTest root test stage
              (Codec.encodeOriginalBonds (suc m) links))
            (vectorRoundTripTest root test ext stage)))

    -- Direct use of the local marginal on each actual physical stage.
    -- The support permutation and support equality may come from the
    -- native all-depth word support theorem; no global TV assumption.
    iteratedLocalCrossBound :
      ∀ root (test : Links root → ℝ) →
      Pointwise root test → ∀ stage {k e}
        (eq : k + e ≡ Arity.pairCount (DRef.dyadicCutoff root stage))
        (order : Haar.LinkPermutation (k + e))
        (local : Vec Link k → ℝ) c →
      (∀ front outside →
        vectorTest root test stage
          (Center.originalOfSorted theory traceData coreExp beta oneLink bilateral
      (Quotient.divide quotient) ordered
            {m = DRef.dyadicCutoff root stage} {k} {e}
            eq order front outside) ≡ local front) →
      absℝ (iteratedCross root test stage) ≤ℝ
        integral (λ front →
          absℝ (localCrossDensityHere
            {m = DRef.dyadicCutoff root stage} {k} {e} eq order front)
          *ℝ absℝ (local front -ℝ c))
    iteratedLocalCrossBound root test ext stage {k} {e} eq order local c support =
      subst (λ x → x ≤ℝ integral (λ front →
        absℝ (localCrossDensityHere {m = DRef.dyadicCutoff root stage}
          {k} {e} eq order front) *ℝ absℝ (local front -ℝ c)))
        (sym (cong absℝ
          (iteratedCrossIsNativeCenteredCross root test ext stage)))
        (Center.nativeCrossLocalAbsoluteBound theory traceData coreExp beta oneLink bilateral
      (Quotient.divide quotient) ordered
          {m = DRef.dyadicCutoff root stage} {k} {e} eq order
          (vectorTest root test stage) local c support)

    -- Full exact native Cauchy application for a centered source budget.
    -- Actual physical majorant/tail is still a mathematical input;
    -- no abstract samePhysicalRefinementSource field.
    iteratedCauchyFromCenteredTail :
      (finite : FiniteIntegration) →
      ∀ root (test : Links root → ℝ) →
      Pointwise root test →
      (center budget : Nat → ℝ) →
      (∀ stage → integral (λ v →
        absℝ (crossDensityHere (DRef.dyadicCutoff root stage) v)
        *ℝ absℝ (vectorTest root test stage v -ℝ center stage))
        ≤ℝ budget stage *ℝ
          (partition (DRef.dyadicCutoff root (suc stage))
            *ℝ partition (DRef.dyadicCutoff root stage))) →
      (∀ epsilon → 0ℝ <ℝ epsilon →
        Σ Nat (λ threshold → ∀ start count → threshold ≤ start →
          tailSum budget start count ≤ℝ epsilon)) →
      Cauchy (iteratedMoment root test)
    iteratedCauchyFromCenteredTail finite root test ext center budget bound tail =
      DRef.iteratedNativeCauchyFromRelativeCrossTail theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
        finite root test budget
        (λ stage →
          subst (λ x → x ≤ℝ budget stage *ℝ
            (partition (DRef.dyadicCutoff root (suc stage))
              *ℝ partition (DRef.dyadicCutoff root stage)))
            (sym (cong absℝ
              (iteratedCrossIsNativeCenteredCross root test ext stage)))
            (≤ℝ-trans
              (Center.actualCenteredCrossBound theory traceData coreExp beta oneLink bilateral
      (Quotient.divide quotient) ordered
                (DRef.dyadicCutoff root stage) (vectorTest root test stage)
                (center stage))
              (bound stage)))
        tail

    -- The local route is the weaker sufficient physical target:
    -- exterior cancellation precedes absolute value at EVERY stage.
    iteratedCauchyFromLocalMarginalTail :
      (finite : FiniteIntegration) →
      ∀ root (test : Links root → ℝ) →
      Pointwise root test →
      (k e : Nat → Nat) →
      (eq : ∀ stage → k stage + e stage
        ≡ Arity.pairCount (DRef.dyadicCutoff root stage)) →
      (order : ∀ stage → Haar.LinkPermutation (k stage + e stage)) →
      (local : ∀ stage → Vec Link (k stage) → ℝ) →
      (center budget : Nat → ℝ) →
      (∀ stage front outside →
        vectorTest root test stage
          (Center.originalOfSorted theory traceData coreExp beta oneLink bilateral
      (Quotient.divide quotient) ordered
            {m = DRef.dyadicCutoff root stage} {k = k stage} {e = e stage}
            (eq stage) (order stage) front outside) ≡ local stage front) →
      (∀ stage → integral (λ front →
        absℝ (localCrossDensityHere {m = DRef.dyadicCutoff root stage}
          {k = k stage} {e = e stage} (eq stage) (order stage) front)
        *ℝ absℝ (local stage front -ℝ center stage))
        ≤ℝ budget stage *ℝ
          (partition (DRef.dyadicCutoff root (suc stage))
            *ℝ partition (DRef.dyadicCutoff root stage))) →
      (∀ epsilon → 0ℝ <ℝ epsilon →
        Σ Nat (λ threshold → ∀ start count → threshold ≤ start →
          tailSum budget start count ≤ℝ epsilon)) →
      Cauchy (iteratedMoment root test)
    iteratedCauchyFromLocalMarginalTail finite root test ext k e eq order
        local center budget support bound tail =
      DRef.iteratedNativeCauchyFromRelativeCrossTail theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
        finite root test budget
        (λ stage → ≤ℝ-trans
          (iteratedLocalCrossBound root test ext stage
            {k = k stage} {e = e stage} (eq stage) (order stage)
            (local stage) (center stage) (support stage))
          (bound stage))
        tail

    -- B: exact normalization of the two-support connected marginal
    -- on the SAME native measure. Cancel the actual positive partition
    -- twice; do not demand a volume-uniform partition lower bound.
    module NativeJoint
        (m k l e : Nat)
        (eq : k + (l + e) ≡ Arity.pairCount m)
        (order : Haar.LinkPermutation (k + (l + e)))
        where

      module J = Center.Joint theory traceData coreExp beta oneLink bilateral
      (Quotient.divide quotient) ordered m k l e eq order

      Coarse = Vec Link (Arity.pairCount m)

      encodeTest : (Coarse → ℝ) → Links m → ℝ
      encodeTest f links = f (Codec.encodeOriginalBonds (suc m) links)

      moment = DRef.sourceMoment theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division m

      covariance : (Coarse → ℝ) → (Coarse → ℝ) → ℝ
      covariance f g =
        moment (encodeTest (λ v → f v *ℝ g v))
          -ℝ moment (encodeTest f) *ℝ moment (encodeTest g)

      numeratorExact : ∀ f →
        numerator m (encodeTest f) ≡
          integral (λ v → Center.bare theory traceData coreExp beta oneLink bilateral
      (Quotient.divide quotient) ordered m v *ℝ f v)
      numeratorExact f = Center.actualBareNumerator theory traceData coreExp beta oneLink bilateral
      (Quotient.divide quotient) ordered m f

      crossFactor :
        (finite : FiniteIntegration) → ∀ f g →
        J.nativeCovarianceCross f g ≡
          covariance f g *ℝ (partition m *ℝ partition m)
      crossFactor finite f g =
        let z = partition m
            a = moment (encodeTest f)
            b = moment (encodeTest g)
            c = moment (encodeTest (λ v → f v *ℝ g v))
            cancel = DRef.sourceMomentTimesPartition theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division finite m
            integralEqualsProduct = λ h → trans (sym (numeratorExact h))
              (sym (cancel (encodeTest h)))
        in trans
          (cong₂ _-ℝ_
            (cong₂ _*ℝ_
              (sym (Center.actualBarePartition theory traceData coreExp beta oneLink bilateral
      (Quotient.divide quotient) ordered m))
              (integralEqualsProduct (λ v → f v *ℝ g v)))
            (cong₂ _*ℝ_ (integralEqualsProduct f) (integralEqualsProduct g)))
          (trans
            (cong₂ _-ℝ_
              (trans (*-comm z (c *ℝ z)) (*-assoc c z z))
              (J.interleaveScalars a z b z))
            (sym (subMulDistributes c (a *ℝ b) (z *ℝ z))))

      relativeConnectedBound :
        (finite : FiniteIntegration) →
        ∀ f g (F : J.X → ℝ) (G : J.Y → ℝ) budget →
        (∀ x y outside → f (J.original x y outside) ≡ F x) →
        (∀ x y outside → g (J.original x y outside) ≡ G y) →
        J.J (λ x y → absℝ (J.connected x y) *ℝ
          (absℝ (F x) *ℝ absℝ (G y)))
          ≤ℝ budget *ℝ (partition m *ℝ partition m) →
        absℝ (covariance f g) ≤ℝ budget
      relativeConnectedBound finite f g F G budget fs gs bound =
        let z = partition m
            d = covariance f g
            nonzero = E1.nonzero finite m
            positive = DRef.sourcePartitionNonnegative theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division finite m
            absFactor = trans
              (cong absℝ (crossFactor finite f g))
              (trans (absMul d (z *ℝ z))
                (cong (absℝ d *ℝ_)
                  (absOfNonnegative (mulNonnegative positive positive))))
            factored = subst (λ x → x ≤ℝ budget *ℝ (z *ℝ z))
              absFactor (≤ℝ-trans (J.nativeCovarianceCrossBound f g F G fs gs) bound)
            associated = subst (λ x → (absℝ d *ℝ z) *ℝ z ≤ℝ x)
              (sym (*-assoc budget z z))
              (subst (λ x → x ≤ℝ budget *ℝ (z *ℝ z))
                (sym (*-assoc (absℝ d) z z)) factored)
            cancel = DRef.cancelPartitionOrder theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
        in cancel (absℝ d) budget z nonzero
          (cancel (absℝ d *ℝ z) (budget *ℝ z) z nonzero associated)
