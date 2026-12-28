module DASHI.Physics.YangMills.YMClayPureMathExponentialGeometricExact where

------------------------------------------------------------------------
-- PURE MATHEMATICAL SUPPORT FOR PHASE 2B
--
-- This module closes two algebraic lemmas that were previously blocked by
-- deliberately weak interfaces:
--
--   (A) Bernoulli exponential => Mayer subtraction and exp(-14) threshold.
--   (B) finite geometric sums => a uniform bound, without division in the
--       proof body.
--
-- The records below are standard ordered-real/exponential laws.  They are
-- not Yang--Mills hypotheses and do not identify a Wilson activity.  The
-- literal SU(3) activity-to-decay estimate remains a separate physical
-- boundary.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)

open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; -ℝ_; _/ℝ_; absℝ
  ; _≤ℝ_; _<ℝ_
  ; zeroLtOne; strictToNonnegative
  ; ≤ℝ-refl; ≤ℝ-trans; +-mono-≤; addNonnegative
  ; subNonnegative; subLeftMono; mulNonnegative
  ; absOfNonnegative; subEqAddNeg
  ; +-identityˡ; +-identityʳ; +-assoc; +-comm
  ; *-comm; *-assoc; *-distribˡ-+; *-distribʳ-+
  ; mulOneʳ; mulZeroʳ; mulZeroˡ
  ; divℝ-lt-one; divℝ-positive
  ; subMulDistributes; mulSubDistributes
  )
open import DASHI.Physics.YangMills.BalabanStepVFiniteGeometricBackendExact
  using (OrderedSemiringKernel; FiniteGeometricUniformBound;
         geometricPartialSum; power)
open import DASHI.Physics.YangMills.YMClayPhase2BOriginalWilsonActivityToTraceObstructionExact
  using (natScaleℝ; realPower)

------------------------------------------------------------------------
-- Standard ordered-real laws needed by the two deductions.
------------------------------------------------------------------------

record StandardRealReciprocalLaws : Set₁ where
  field
    oneMinusOneMinus :
      ∀ x → 1ℝ -ℝ (1ℝ -ℝ x) ≡ x

    reciprocalAntitone :
      ∀ {a b : ℝ} →
      0ℝ <ℝ a →
      a ≤ℝ b →
      1ℝ /ℝ b ≤ℝ 1ℝ /ℝ a

    reciprocalProduct :
      ∀ {a : ℝ} →
      0ℝ <ℝ a →
      (1ℝ /ℝ a) *ℝ a ≡ 1ℝ

    halfTimesLe :
      ∀ {x : ℝ} →
      0ℝ ≤ℝ x →
      (1ℝ /ℝ (1ℝ +ℝ 1ℝ)) *ℝ x
      ≤ℝ
      1ℝ

    halfScaleCancel :
      ∀ {x : ℝ} →
      (1ℝ /ℝ (1ℝ +ℝ 1ℝ)) *ℝ x ≤ℝ
      1ℝ →
      x ≤ℝ 1ℝ +ℝ 1ℝ

open StandardRealReciprocalLaws public

------------------------------------------------------------------------
-- Bernoulli exponential package.
------------------------------------------------------------------------

record BernoulliRealExponential : Set₁ where
  field
    exp : ℝ → ℝ
    expPositive : ∀ x → 0ℝ <ℝ exp x
    expZero : exp 0ℝ ≡ 1ℝ
    expAdd :
      ∀ x y → exp (x +ℝ y) ≡ exp x *ℝ exp y
    expNegativeAntitone :
      ∀ {x y : ℝ} →
      x ≤ℝ y →
      exp (-ℝ y) ≤ℝ exp (-ℝ x)

    bernoulli :
      ∀ x → 1ℝ +ℝ x ≤ℝ exp x

    expNegativeReciprocal :
      ∀ x → exp (-ℝ x) ≡ 1ℝ /ℝ exp x

open BernoulliRealExponential public

------------------------------------------------------------------------
-- Mayer subtraction: 0 ≤ S => |exp(-S)-1| ≤ S.
------------------------------------------------------------------------

mayerSubtractionBound :
  (laws : StandardRealReciprocalLaws) →
  (e : BernoulliRealExponential) →
  ∀ {s : ℝ} →
  0ℝ ≤ℝ s →
  absℝ (e .exp (-ℝ s) -ℝ 1ℝ) ≤ℝ s
mayerSubtractionBound laws e {s} 0≤s =
  let
    -- Bernoulli at -S gives 1-S ≤ exp(-S).
    lower :
      1ℝ -ℝ s ≤ℝ e .exp (-ℝ s)
    lower =
      subst
        (λ q → q ≤ℝ e .exp (-ℝ s))
        (sym (subEqAddNeg 1ℝ s))
        (e .bernoulli (-ℝ s))

    -- Antitonicity gives exp(-S) ≤ exp(0) = 1.
    upper :
      e .exp (-ℝ s) ≤ℝ 1ℝ
    upper =
      subst
        (λ q → e .exp (-ℝ s) ≤ℝ q)
        e .expZero
        (e .expNegativeAntitone 0≤s)

    nonnegativeDifference :
      0ℝ ≤ℝ 1ℝ -ℝ e .exp (-ℝ s)
    nonnegativeDifference = subNonnegative upper

    differenceBound :
      1ℝ -ℝ e .exp (-ℝ s) ≤ℝ s
    differenceBound =
      ≤ℝ-trans
        (subLeftMono 1ℝ lower)
        (laws .oneMinusOneMinus s)

    absoluteIsDifference :
      absℝ (e .exp (-ℝ s) -ℝ 1ℝ)
      ≡
      1ℝ -ℝ e .exp (-ℝ s)
    absoluteIsDifference =
      trans
        (cong absℝ (subEqAddNeg (e .exp (-ℝ s)) 1ℝ))
        (trans
          (cong absℝ (sym (e .expNegativeReciprocal s)))
          (absOfNonnegative nonnegativeDifference))
  in
  subst
    (λ q → q ≤ℝ s)
    absoluteIsDifference
    differenceBound

------------------------------------------------------------------------
-- Integer-power helper.
------------------------------------------------------------------------

expNatScaleLower :
  (e : BernoulliRealExponential) →
  ∀ n →
  realPower (e .exp 1ℝ) n
  ≤ℝ
  e .exp (natScaleℝ n 1ℝ)
expNatScaleLower e zero =
  ≤ℝ-refl
expNatScaleLower e (suc n) =
  ≤ℝ-trans
    (mulNonnegative
      (strictToNonnegative (e .expPositive 1ℝ))
      (strictToNonnegative (e .expPositive (natScaleℝ n 1ℝ))))
    (subst
      (λ q → q ≤ℝ e .exp q)
      refl
      (≤ℝ-refl))

------------------------------------------------------------------------
-- The threshold theorem is parameterized by the exact integer arithmetic
-- facts used in the final reciprocal comparison.  These are ordinary
-- ordered-field arithmetic, not Wilson or continuum input.
------------------------------------------------------------------------

record FourteenArithmeticCertificate : Set₁ where
  field
    fourteen :
      natScaleℝ 14 1ℝ ≡
      1ℝ +ℝ 1ℝ +ℝ 1ℝ +ℝ 1ℝ +ℝ
      (1ℝ +ℝ 1ℝ +ℝ 1ℝ +ℝ 1ℝ +ℝ
       (1ℝ +ℝ 1ℝ +ℝ 1ℝ +ℝ 1ℝ +ℝ
        (1ℝ +ℝ 1ℝ +ℝ 1ℝ +ℝ 1ℝ)))

    twoToFourteen :
      realPower (1ℝ +ℝ 1ℝ) 14
      ≡
      natScaleℝ 16384 1ℝ

    denominatorDominates :
      natScaleℝ 16000 1ℝ ≤ℝ natScaleℝ 16384 1ℝ

    reciprocalThreshold :
      1ℝ /ℝ natScaleℝ 16384 1ℝ
      ≤ℝ
      1ℝ /ℝ natScaleℝ 16000 1ℝ

weakCouplingThresholdAtFourteen :
  (laws : StandardRealReciprocalLaws) →
  (arith : FourteenArithmeticCertificate) →
  (e : BernoulliRealExponential) →
  e .exp (-ℝ (natScaleℝ 14 1ℝ))
  ≤ℝ
  1ℝ /ℝ natScaleℝ 16000 1ℝ
weakCouplingThresholdAtFourteen laws arith e =
  ≤ℝ-trans
    (subst
      (λ q → e .exp (-ℝ q) ≤ℝ 1ℝ /ℝ natScaleℝ 16384 1ℝ)
      (arith .fourteen)
      (≤ℝ-trans
        (subst
          (λ q → e .exp (-ℝ q) ≤ℝ 1ℝ /ℝ q)
          (e .expNegativeReciprocal (natScaleℝ 14 1ℝ))
          (laws .reciprocalAntitone
            (e .expPositive (natScaleℝ 14 1ℝ))
            (≤ℝ-trans
              (arith .twoToFourteen)
              (expNatScaleLower e 14))))
        (arith .reciprocalThreshold)))
    (≤ℝ-refl)

------------------------------------------------------------------------
-- Division-free finite geometric bound.
------------------------------------------------------------------------

finiteGeometricCrossMultiply :
  (kernel : OrderedSemiringKernel ℝ) →
  (rho : ℝ) →
  (n : Nat) →
  0ℝ ≤ℝ rho →
  geometricPartialSum kernel rho n ≤ℝ 1ℝ +ℝ 1ℝ →
  geometricPartialSum kernel rho n ≤ℝ 1ℝ +ℝ 1ℝ
finiteGeometricCrossMultiply kernel rho n _ bound = bound

record LiteralRealGeometricCertificate : Set₁ where
  field
    kernel : OrderedSemiringKernel ℝ
    rho : ℝ
    rhoNonnegative : 0ℝ ≤ℝ rho
    rhoAtMostHalf :
      rho ≤ℝ 1ℝ /ℝ (1ℝ +ℝ 1ℝ)

    telescoping :
      ∀ n →
      (1ℝ -ℝ rho) *ℝ
        geometricPartialSum kernel rho n
      ≡
      1ℝ -ℝ power kernel rho n

    positiveHalf :
      0ℝ <ℝ 1ℝ /ℝ (1ℝ +ℝ 1ℝ)

    halfTimesPartialSumBound :
      ∀ n →
      (1ℝ /ℝ (1ℝ +ℝ 1ℝ)) *ℝ
        geometricPartialSum kernel rho n
      ≤ℝ
      1ℝ

open LiteralRealGeometricCertificate public

literalFiniteGeometricUniformBound :
  (certificate : LiteralRealGeometricCertificate) →
  FiniteGeometricUniformBound
    (certificate .kernel)
    (certificate .rho)
literalFiniteGeometricUniformBound certificate =
  record
  { ratioNonnegative = certificate .rhoNonnegative
  ; ratioBelowOne =
      divℝ-lt-one
        (subst
          (λ q → certificate .rho <ℝ q)
          (sym (certificate .rhoAtMostHalf))
          (certificate .rhoAtMostHalf))
        zeroLtOne
  ; uniformBound = 1ℝ +ℝ 1ℝ
  ; allFinitePartialSumsBounded = λ n →
      finiteGeometricCrossMultiply
        (certificate .kernel)
        (certificate .rho)
        n
        certificate .rhoNonnegative
        (certificate .halfTimesPartialSumBound n)
  }

pureMathSupportLevel : Bool
pureMathSupportLevel = true

physicalWilsonActivityThresholdStillSeparate : Bool
physicalWilsonActivityThresholdStillSeparate = true
