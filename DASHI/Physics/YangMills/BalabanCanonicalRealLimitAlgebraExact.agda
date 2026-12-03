module DASHI.Physics.YangMills.BalabanCanonicalRealLimitAlgebraExact where

------------------------------------------------------------------------
-- ONE REAL LIMIT OBJECT FOR CYLINDER A AND T5/OS GRAM CONVERGENCE
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)

open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; _≤ℝ_;
   +-mono-≤; +-identityˡ; +-identityʳ; subNonnegative; subAddCancel;
   ≤ℝ-refl; zeroLtOne; positiveAddRight; notLeOfLt)
open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanRealSequenceLimitByVanishingErrorExact as Seq
import DASHI.Physics.YangMills.BalabanScalarCylinderExpectationLimitExact as Cylinder
import DASHI.Physics.YangMills.BalabanClayT5PhysicalMeasureGramContinuityExact as Gram

-- Legacy total-limit authority. Standard real convergence does NOT provide
-- a positive additive finite limit on every (including unbounded) sequence.
-- See totalPositiveLimitEscapingSequenceNoGo below. For the physical
-- construction use selected convergent expectation sequences and the
-- existing ScalarCylinderLimitAlgebra relational interface; do not promote
-- this total authority merely because its conditional compilers typecheck.
record CanonicalRealLimitLaws
    (sequenceLimit : Seq.RealSequenceLimitByVanishingError) : Set₁ where
  field
    constantLimit :
      ∀ value →
      Seq.limit sequenceLimit (λ _ → value) ≡ value

    addLimit :
      ∀ left right →
      Seq.limit sequenceLimit
        (λ n → left n +ℝ right n)
      ≡
      Seq.limit sequenceLimit left
        +ℝ Seq.limit sequenceLimit right

    multiplyConstantLimit :
      ∀ scalar sequence →
      Seq.limit sequenceLimit
        (λ n → scalar *ℝ sequence n)
      ≡
      scalar *ℝ Seq.limit sequenceLimit sequence

    nonnegativeLimitClosed :
      ∀ sequence →
      (∀ n → 0ℝ ≤ℝ sequence n) →
      0ℝ ≤ℝ Seq.limit sequenceLimit sequence

open CanonicalRealLimitLaws public

Converges :
  Seq.RealSequenceLimitByVanishingError →
  (Nat → ℝ) → ℝ → Set
Converges sequenceLimit sequence target =
  Seq.limit sequenceLimit sequence ≡ target

cong₂ :
  ∀ {A B C : Set} {a a' : A} {b b' : B}
    (f : A → B → C) →
  a ≡ a' → b ≡ b' → f a b ≡ f a' b'
cong₂ f refl refl = refl

canonicalCylinderAlgebra :
  ∀ {sequenceLimit} →
  CanonicalRealLimitLaws sequenceLimit →
  Cylinder.ScalarCylinderLimitAlgebra ℝ
canonicalCylinderAlgebra
    {sequenceLimit = sequenceLimit} laws = record
  { zero = 0ℝ
  ; one = 1ℝ
  ; add = _+ℝ_
  ; multiply = _*ℝ_
  ; LessEqual = _≤ℝ_
  ; Converges =
      Converges sequenceLimit
  ; convergenceUnique =
      λ sequence left right leftConv rightConv →
        trans (sym leftConv) rightConv
  ; convergencePointwiseCongruent =
      λ left right target pointwise rightConv →
        trans
          (Seq.limitCongruent sequenceLimit left right pointwise)
          rightConv
  ; constantConverges =
      constantLimit laws
  ; addConverges =
      λ left right leftLimit rightLimit leftConv rightConv →
        trans
          (addLimit laws left right)
          (cong₂ _+ℝ_ leftConv rightConv)
  ; multiplyConstantConverges =
      λ scalar sequence target converges →
        trans
          (multiplyConstantLimit laws scalar sequence)
          (cong (λ value → scalar *ℝ value) converges)
  ; nonnegativeClosedUnderLimit =
      λ sequence target converges pointwise →
        substRight
          (nonnegativeLimitClosed laws sequence pointwise)
          converges
  }
  where
  substRight :
    ∀ {left right : ℝ} →
    0ℝ ≤ℝ left → left ≡ right → 0ℝ ≤ℝ right
  substRight proof refl = proof

canonicalGramScalarConvergence :
  ∀ {sequenceLimit} →
  CanonicalRealLimitLaws sequenceLimit →
  Gram.ScalarConvergenceAlgebra ℝ 0ℝ _+ℝ_ _*ℝ_
canonicalGramScalarConvergence
    {sequenceLimit = sequenceLimit} laws = record
  { Converges =
      Converges sequenceLimit
  ; constantConverges =
      constantLimit laws
  ; addConverges =
      λ firstSequence firstLimit secondSequence secondLimit
         firstConv secondConv →
        trans
          (addLimit laws firstSequence secondSequence)
          (cong₂ _+ℝ_ firstConv secondConv)
  ; multiplyConstantConverges =
      λ coefficient sequence target converges →
        trans
          (multiplyConstantLimit laws coefficient sequence)
          (cong (λ value → coefficient *ℝ value) converges)
  ; limit =
      Seq.limit sequenceLimit
  ; sequenceConvergesToLimit =
      λ sequence → refl
  }

cylinderAndGramShareConvergence :
  ∀ {sequenceLimit}
    (laws : CanonicalRealLimitLaws sequenceLimit)
    sequence target →
  Cylinder.Converges
    (canonicalCylinderAlgebra laws)
    sequence target
  ≡
  Gram.Converges
    (canonicalGramScalarConvergence laws)
    sequence target
cylinderAndGramShareConvergence laws sequence target = refl

canonicalRealLimitCylinderCompilerLevel : ProofLevel
canonicalRealLimitCylinderCompilerLevel = machineChecked

canonicalRealLimitGramCompilerLevel : ProofLevel
canonicalRealLimitGramCompilerLevel = machineChecked

canonicalRealLimitSameConvergenceLevel : ProofLevel
canonicalRealLimitSameConvergenceLevel = machineChecked

canonicalRealLimitLawsAuthorityLevel : ProofLevel
canonicalRealLimitLawsAuthorityLevel = conditional

-- Positivity plus additivity imply monotonicity on the entire old domain.
totalPositiveLimitMonotone :
  ∀ {sequenceLimit} →
  (laws : CanonicalRealLimitLaws sequenceLimit) →
  (left right : Nat → ℝ) →
  (∀ n → left n ≤ℝ right n) →
  Seq.limit sequenceLimit left ≤ℝ Seq.limit sequenceLimit right
totalPositiveLimitMonotone {sequenceLimit} laws left right pointwise =
  let
    d = λ n → right n -ℝ left n
    L = Seq.limit sequenceLimit
    dNN = nonnegativeLimitClosed laws d (λ n → subNonnegative (pointwise n))
    comparison : L left ≤ℝ L d +ℝ L left
    comparison = subst (λ x → x ≤ℝ L d +ℝ L left)
      (+-identityˡ (L left)) (+-mono-≤ dNN ≤ℝ-refl)
    sumIdentity : L right ≡ L d +ℝ L left
    sumIdentity = trans
      (Seq.limitCongruent sequenceLimit right (λ n → d n +ℝ left n)
        (λ n → sym (subAddCancel (right n) (left n))))
      (addLimit laws d left)
  in subst (λ x → L left ≤ℝ x) (sym sumIdentity) comparison

-- In ordinary real analysis take f(n)=n and bump_r(n)=max(r-n,0).
-- Each bump is eventually zero, has ordinary limit zero, and f+bump>=r.
-- The old total authority cannot agree with those vanishing-sequence
-- facts for all r. The premise below exposes exactly those facts;
-- no Archimedean or finite-support limit axiom is introduced.
totalPositiveLimitEscapingSequenceNoGo :
  ∀ {sequenceLimit} →
  (laws : CanonicalRealLimitLaws sequenceLimit) →
  (f : Nat → ℝ) →
  (∀ floor → Σ (Nat → ℝ) (λ bump →
    (Seq.limit sequenceLimit bump ≡ 0ℝ) ×
    (∀ n → floor ≤ℝ f n +ℝ bump n))) →
  ⊥
totalPositiveLimitEscapingSequenceNoGo {sequenceLimit} laws f escapes =
  let
    L = Seq.limit sequenceLimit
    floor = L f +ℝ 1ℝ
    witness = escapes floor
    bump = proj₁ witness
    bumpZero = proj₁ (proj₂ witness)
    lower = proj₂ (proj₂ witness)
    upper = totalPositiveLimitMonotone laws (λ _ → floor)
      (λ n → f n +ℝ bump n) lower
    rhsIdentity : L (λ n → f n +ℝ bump n) ≡ L f
    rhsIdentity = trans (addLimit laws f bump)
      (trans (cong (λ value → L f +ℝ value) bumpZero)
        (+-identityʳ (L f)))
    impossible : floor ≤ℝ L f
    impossible = subst (λ x → floor ≤ℝ x) rhsIdentity
      (subst (λ x → x ≤ℝ L (λ n → f n +ℝ bump n))
        (constantLimit laws floor) upper)
  in notLeOfLt (positiveAddRight zeroLtOne) impossible
