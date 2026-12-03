module DASHI.Physics.YangMills.YMClayE1D1NativeSelectedCovarianceLimitExact where

-- Selected genuine epsilon convergence of the actual original Wilson
-- three-word covariance, and passage of a finite physical envelope.
-- Unlike R278's legacy carrier, no all-sequences limit is used.
-- Product and order closure below are proof bodies, not new authorities.
-- Source-written pending Agda; no uniform physical estimate asserted.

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
         mulNonnegative; absOfNonnegative; absOfNonpositive;
         absNonnegative; leAbs; negLeAbs; mulMonotoneNonnegative;
         mulSubDistributes; mulZeroʳ; +-identityˡ; negℝ-mulˡ;
         -ℝ_; subEqAddNeg; zeroLtOne; ≤ℝ-total)

open import Data.Sum using (inj₁; inj₂)
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.Foundations.CMP119AntigravityRealGibbsDensityPositiveExact as Exp
import DASHI.Physics.YangMills.BalabanRealSequenceLimitByVanishingErrorExact as Seq
import DASHI.Physics.YangMills.BalabanCanonicalRealLimitAlgebraExact as RealLimit
import DASHI.Physics.YangMills.BalabanConnectedCovarianceExpectationLimitRound278Exact as R278
import DASHI.Physics.YangMills.BalabanNormalizedExpectationConvergenceExact as Quotient
import DASHI.Physics.YangMills.BalabanNormalizedCylinderExpectationLimitExact as Division
import DASHI.Physics.YangMills.YMClayE1OriginalSUNFiniteCylinderLawsExact as E1
import DASHI.Physics.YangMills.YMClayE1OriginalNormalizedRefinementCauchyExact as Ref
import DASHI.Physics.YangMills.YMClaySUNNativeBlockedPositiveHolonomyExact as Block
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.YangMillsPhysicalFiniteMeasureCylinderAlgebraExact as Finite
import DASHI.Physics.YangMills.YMClayE1OriginalSUNDependentCylinderExact as Native
import DASHI.Physics.YangMills.YMClayOriginalVariableWilsonCovarianceSourceExact as Wilson

import DASHI.Physics.YangMills.YMClayE1D1NativeDyadicWilsonWordPhysicalSourceExact as WordSrc
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus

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

  TopologyHere = WordSrc.Topology theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  ConvergesHere = WordSrc.Converges theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  WordHere = WordSrc.Word theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  nativeWordMomentHere = WordSrc.nativeWordMoment theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  nativeWordCovarianceHere = WordSrc.nativeWordCovariance theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  nativeWordCovarianceIsThreeMomentsHere = WordSrc.nativeWordCovarianceIsThreeMoments theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  subZero : ∀ a → a -ℝ 0ℝ ≡ a
  subZero a = trans (sym (+-identityʳ (a -ℝ 0ℝ))) (subAddCancel a 0ℝ)

  minusOneMul : ∀ a → (-ℝ 1ℝ) *ℝ a ≡ -ℝ a
  minusOneMul a =
    trans (negℝ-mulˡ 1ℝ a)
      (cong (-ℝ_) (trans (*-comm 1ℝ a) (mulOneʳ a)))

  selectedNegConverges :
    (topology : TopologyHere) (sequence : Nat → ℝ) (target : ℝ) →
    ConvergesHere sequence target →
    ConvergesHere (λ n → -ℝ sequence n) (-ℝ target)
  selectedNegConverges topology sequence target converges =
    E1.convergenceCongruent topology
      (λ n → -ℝ sequence n)
      (λ n → (-ℝ 1ℝ) *ℝ sequence n)
      (-ℝ target)
      (λ n → sym (minusOneMul (sequence n)))
      (subst
        (ConvergesHere (λ n → (-ℝ 1ℝ) *ℝ sequence n))
        (minusOneMul target)
        (E1.multiplyConstantConverges topology
          (-ℝ 1ℝ) sequence target converges))

  selectedSubConverges :
    (topology : TopologyHere) (x y : Nat → ℝ) (a b : ℝ) →
    ConvergesHere x a → ConvergesHere y b →
    ConvergesHere (λ n → x n -ℝ y n) (a -ℝ b)
  selectedSubConverges topology x y a b xc yc =
    E1.convergenceCongruent topology
      (λ n → x n -ℝ y n) (λ n → x n +ℝ (-ℝ y n))
      (a -ℝ b) (λ n → subEqAddNeg (x n) (y n))
      (subst (ConvergesHere (λ n → x n +ℝ (-ℝ y n)))
        (sym (subEqAddNeg a b))
        (E1.addConverges topology x (λ n → -ℝ y n) a (-ℝ b)
          xc (selectedNegConverges topology y b yc)))

  -- Convergence of the absolute error to zero uses the literal E1
  -- epsilon predicate. It does not require a magnitude-limit authority.
  absoluteErrorConverges :
    (sequence : Nat → ℝ) (target : ℝ) →
    ConvergesHere sequence target →
    ConvergesHere (λ n → absℝ (sequence n -ℝ target)) 0ℝ
  absoluteErrorConverges sequence target converges epsilon positive
    with converges epsilon positive
  ... | threshold , bound =
    threshold , λ n beyond →
      subst (λ value → value ≤ℝ epsilon)
        (sym (trans (cong absℝ (subZero (absℝ (sequence n -ℝ target))))
          (absOfNonnegative (absNonnegative (sequence n -ℝ target)))))
        (bound n beyond)

  eventualMagnitude :
    ∀ x a →
    absℝ (x -ℝ a) ≤ℝ 1ℝ →
    absℝ x ≤ℝ absℝ a +ℝ 1ℝ
  eventualMagnitude x a error =
    ≤ℝ-trans
      (subst (λ value → absℝ value ≤ℝ absℝ (x -ℝ a) +ℝ absℝ a)
        (subAddCancel x a) (absAddSubadditive (x -ℝ a) a))
      (subst (λ value → absℝ (x -ℝ a) +ℝ absℝ a ≤ℝ value)
        (+-comm 1ℝ (absℝ a))
        (+-mono-≤ error (≤ℝ-refl {a = absℝ a})))

  -- Exact signed factorization followed by an ordered bound.
  -- The coefficient cap is used only after an eventual epsilon-1 bound
  -- has been constructed; no global moment norm hypothesis is needed.
  productErrorBound :
    ∀ x y a b cap → absℝ x ≤ℝ cap →
    absℝ (x *ℝ y -ℝ a *ℝ b)
      ≤ℝ cap *ℝ absℝ (y -ℝ b)
        +ℝ absℝ b *ℝ absℝ (x -ℝ a)
  productErrorBound x y a b cap xBound =
    let
      split = trans
        (cong₂ _+ℝ_
          (mulSubDistributes x y b) (subMulDistributes x a b))
        (subAddCancelMiddle (x *ℝ y) (x *ℝ b) (a *ℝ b))
      firstBound = subst
        (λ value → value ≤ℝ cap *ℝ absℝ (y -ℝ b))
        (sym (absMul x (y -ℝ b)))
        (mulMonotoneNonnegative
          (absNonnegative x) xBound
          (absNonnegative (y -ℝ b)) ≤ℝ-refl)
      secondBound = subst
        (λ value → value ≤ℝ absℝ b *ℝ absℝ (x -ℝ a))
        (sym (trans (absMul (x -ℝ a) b)
          (*-comm (absℝ (x -ℝ a)) (absℝ b))))
        ≤ℝ-refl
    in ≤ℝ-trans
      (subst (λ value → absℝ value ≤ℝ
        absℝ (x *ℝ (y -ℝ b)) +ℝ absℝ ((x -ℝ a) *ℝ b))
        split (absAddSubadditive
          (x *ℝ (y -ℝ b)) ((x -ℝ a) *ℝ b)))
      (+-mono-≤ firstBound secondBound)

  selectedProductConverges :
    (topology : TopologyHere) (x y : Nat → ℝ) (a b : ℝ) →
    ConvergesHere x a → ConvergesHere y b →
    ConvergesHere (λ n → x n *ℝ y n) (a *ℝ b)
  selectedProductConverges topology x y a b xc yc epsilon positive
    with xc 1ℝ zeroLtOne
  ... | first , xBound =
    let
      cap = absℝ a +ℝ 1ℝ
      envelope = λ n → cap *ℝ absℝ (y n -ℝ b)
        +ℝ absℝ b *ℝ absℝ (x n -ℝ a)
      envelopeZero = trans
        (cong₂ _+ℝ_ (mulZeroʳ cap) (mulZeroʳ (absℝ b)))
        (+-identityʳ 0ℝ)
      envelopeConverges = subst (ConvergesHere envelope) envelopeZero
        (E1.addConverges topology
          (λ n → cap *ℝ absℝ (y n -ℝ b))
          (λ n → absℝ b *ℝ absℝ (x n -ℝ a))
          (cap *ℝ 0ℝ) (absℝ b *ℝ 0ℝ)
          (E1.multiplyConstantConverges topology cap
            (λ n → absℝ (y n -ℝ b)) 0ℝ
            (absoluteErrorConverges y b yc))
          (E1.multiplyConstantConverges topology (absℝ b)
            (λ n → absℝ (x n -ℝ a)) 0ℝ
            (absoluteErrorConverges x a xc)))
    in finish first xBound
      (envelopeConverges epsilon positive)
    where
      finish : ∀ first →
        (∀ n → first ≤ n → absℝ (x n -ℝ a) ≤ℝ 1ℝ) →
        Σ Nat (λ threshold → ∀ n → threshold ≤ n →
          absℝ (((absℝ a +ℝ 1ℝ) *ℝ absℝ (y n -ℝ b)
            +ℝ absℝ b *ℝ absℝ (x n -ℝ a)) -ℝ 0ℝ) ≤ℝ epsilon) →
        Σ Nat (λ threshold → ∀ n → threshold ≤ n →
          absℝ (x n *ℝ y n -ℝ a *ℝ b) ≤ℝ epsilon)
      finish first xb (second , tail) =
        -- cap and envelope are the specific terms above. Their equality
        -- is enforced below by using the literal expressions, not by a
        -- separate majorant authority.
        first + second , λ n beyond →
          ≤ℝ-trans
            (productErrorBound (x n) (y n) a b (absℝ a +ℝ 1ℝ)
              (eventualMagnitude (x n) a
                (xb n (ℕP.≤-trans (ℕP.m≤m+n first second) beyond))))
            (≤ℝ-trans
              (leAbs ((absℝ a +ℝ 1ℝ) *ℝ absℝ (y n -ℝ b)
                +ℝ absℝ b *ℝ absℝ (x n -ℝ a)))
              (subst (λ value → value ≤ℝ epsilon)
                (cong absℝ (subZero ((absℝ a +ℝ 1ℝ) *ℝ absℝ (y n -ℝ b)
                  +ℝ absℝ b *ℝ absℝ (x n -ℝ a))))
                (tail n (ℕP.≤-trans
                  (subst (λ k → second ≤ k)
                    (ℕP.+-comm second first)
                    (ℕP.m≤m+n second first)) beyond))))

  selectedUpperClosed :
    (topology : TopologyHere) (sequence : Nat → ℝ) (target upper : ℝ) →
    ConvergesHere sequence target →
    (∀ n → sequence n ≤ℝ upper) → target ≤ℝ upper
  selectedUpperClosed topology sequence target upper converges bound =
    let
      diffNonnegative = E1.nonnegativeClosed topology
        (λ n → upper -ℝ sequence n) (upper -ℝ target)
        (selectedSubConverges topology (λ _ → upper) sequence
          upper target (E1.constantConverges topology upper) converges)
        (λ n → subNonnegative (bound n))
    in subst (λ value → target ≤ℝ value) (subAddCancel upper target)
      (subst (λ value → value ≤ℝ (upper -ℝ target) +ℝ target)
        (+-identityˡ target)
        (+-mono-≤ diffNonnegative (≤ℝ-refl {a = target})))

  selectedMagnitudeUpperClosed :
    (topology : TopologyHere) (sequence : Nat → ℝ) (target upper : ℝ) →
    ConvergesHere sequence target →
    (∀ n → absℝ (sequence n) ≤ℝ upper) → absℝ target ≤ℝ upper
  selectedMagnitudeUpperClosed topology sequence target upper converges bound
    with ≤ℝ-total target 0ℝ
  ... | inj₁ nonpositive =
    subst (λ value → value ≤ℝ upper)
      (sym (absOfNonpositive nonpositive))
      (selectedUpperClosed topology (λ n → -ℝ sequence n) (-ℝ target)
        upper (selectedNegConverges topology sequence target converges)
        (λ n → ≤ℝ-trans (negLeAbs (sequence n)) (bound n)))
  ... | inj₂ nonnegative =
    subst (λ value → value ≤ℝ upper)
      (sym (absOfNonnegative nonnegative))
      (selectedUpperClosed topology sequence target upper converges
        (λ n → ≤ℝ-trans (leAbs (sequence n)) (bound n)))

  -- Direct native analogue of the R278 limit theorem on the selected
  -- word class, with the actual three moments and genuine epsilon-N.
  limitCovariance : ∀ root → (WordHere root → ℝ) →
    WordHere root → WordHere root → ℝ
  limitCovariance root limit f g =
    limit (Torus._++_ f g) -ℝ (limit f *ℝ limit g)

  nativeWordCovarianceConverges :
    (topology : TopologyHere) (root : Nat)
    (limit : WordHere root → ℝ) →
    (∀ word → ConvergesHere (nativeWordMomentHere root word) (limit word)) →
    ∀ f g →
    ConvergesHere (nativeWordCovarianceHere root f g)
      (limitCovariance root limit f g)
  nativeWordCovarianceConverges topology root limit converges f g =
    let
      scalar = E1.selectedAsSharedGramAlgebra
        (E1.realSelectedScalarLaws theory traceData exponential beta oneLink
          bilateral {sequenceLimit = sequenceLimit} limitLaws quotient division topology)
      left = nativeWordMomentHere root f
      right = nativeWordMomentHere root g
      mixed = nativeWordMomentHere root (Torus._++_ f g)
      signed = λ n → mixed n +ℝ (-ℝ (left n *ℝ right n))
      shared = R278.threeSelectedMomentsCovarianceConverges
        scalar (-ℝ_) (selectedProductConverges topology)
        (selectedNegConverges topology) left right mixed
        (limit f) (limit g) (limit (Torus._++_ f g))
        (converges f) (converges g) (converges (Torus._++_ f g))
    in E1.convergenceCongruent topology
      (nativeWordCovarianceHere root f g) signed
      (limitCovariance root limit f g)
      (λ n → trans (nativeWordCovarianceIsThreeMomentsHere root f g n)
        (subEqAddNeg (mixed n) (left n *ℝ right n)))
      (subst (ConvergesHere signed)
        (sym (subEqAddNeg (limit (Torus._++_ f g))
          (limit f *ℝ limit g))) shared)

  -- A genuinely uniform physical finite envelope survives the selected
  -- continuum passage. The envelope must come from actual physical
  -- localization and calibrated distance, not a lattice q alone.
  nativeWordContinuumCovarianceBelowEnvelope :
    (topology : TopologyHere) (root : Nat)
    (limit : WordHere root → ℝ) →
    (∀ word → ConvergesHere (nativeWordMomentHere root word) (limit word)) →
    ∀ f g upper →
    (∀ stage → absℝ (nativeWordCovarianceHere root f g stage) ≤ℝ upper) →
    absℝ (limitCovariance root limit f g) ≤ℝ upper
  nativeWordContinuumCovarianceBelowEnvelope topology root limit
      converges f g upper bound =
    selectedMagnitudeUpperClosed topology (nativeWordCovarianceHere root f g)
      (limitCovariance root limit f g) upper
      (nativeWordCovarianceConverges topology root limit converges f g)
      bound
