module DASHI.Physics.YangMills.YMClayPureMathExponentialGeometricExact where

------------------------------------------------------------------------
-- PURE MATHEMATICAL SUPPORT FOR YM PHASE 2B
--
-- These are standard ordered-real/exponential deductions. They do not
-- identify a Wilson activity or discharge the physical SU(3) RG estimate.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)

open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; -ℝ_; _/ℝ_; absℝ
  ; _≤ℝ_; _<ℝ_; zeroLtOne; strictToNonnegative
  ; ≤ℝ-refl; ≤ℝ-trans; subNonnegative; subLeftMono
  ; absOfNonnegative; absNeg; subEqAddNeg; negℝ-sub
  ; divℝ-lt-one; divℝ-positive
  ; positiveAddRight
  )
open import DASHI.Physics.YangMills.BalabanStepVFiniteGeometricBackendExact
  using (OrderedSemiringKernel; FiniteGeometricUniformBound;
         geometricPartialSum; power)
open import DASHI.Physics.YangMills.YMClayPhase2BOriginalWilsonActivityToTraceObstructionExact
  using (natScaleℝ; realPower)
import DASHI.Physics.YangMills.YMClayActualWilsonSupportTraceEncodingExact as ActualWilsonSupport
import DASHI.Physics.YangMills.BalabanSu3BlockActionIdentityExact as LocalBlockAction
import DASHI.Physics.YangMills.YMClayOriginalWilsonLiteralSupportProducerExact as LiteralWilsonProducer

record StandardRealReciprocalLaws : Set₁ where
  field
    oneMinusOneMinus :
      ∀ x → 1ℝ -ℝ (1ℝ -ℝ x) ≡ x

    reciprocalAntitone :
      ∀ {a b : ℝ} →
      0ℝ <ℝ a →
      a ≤ℝ b →
      1ℝ /ℝ b ≤ℝ 1ℝ /ℝ a

    halfScaleCancel :
      ∀ {x : ℝ} →
      (1ℝ /ℝ (1ℝ +ℝ 1ℝ)) *ℝ x ≤ℝ 1ℝ →
      x ≤ℝ 1ℝ +ℝ 1ℝ

    multiplyLeftMonotoneNonnegative :
      ∀ {a b c : ℝ} →
      0ℝ ≤ℝ a →
      b ≤ℝ c →
      a *ℝ b ≤ℝ a *ℝ c

    halfLeOneMinus :
      ∀ {rho : ℝ} →
      rho ≤ℝ 1ℝ /ℝ (1ℝ +ℝ 1ℝ) →
      1ℝ /ℝ (1ℝ +ℝ 1ℝ) ≤ℝ 1ℝ -ℝ rho

    oneMinusPowerLeOne :
      ∀ {rho : ℝ} (n : Nat) →
      0ℝ ≤ℝ realPower rho n →
      1ℝ -ℝ realPower rho n ≤ℝ 1ℝ

    powerNonnegative :
      ∀ {a : ℝ} →
      0ℝ ≤ℝ a →
      (n : Nat) →
      0ℝ ≤ℝ realPower a n

    powerMonotoneNonnegative :
      ∀ {a b : ℝ} →
      0ℝ ≤ℝ a →
      a ≤ℝ b →
      (n : Nat) →
      realPower a n ≤ℝ realPower b n

open StandardRealReciprocalLaws public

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

    expNatPower :
      ∀ n →
      exp (natScaleℝ n 1ℝ)
      ≡
      realPower (exp 1ℝ) n

open BernoulliRealExponential public

mayerSubtractionBound :
  (laws : StandardRealReciprocalLaws) →
  (e : BernoulliRealExponential) →
  ∀ {s : ℝ} →
  0ℝ ≤ℝ s →
  absℝ (e .exp (-ℝ s) -ℝ 1ℝ) ≤ℝ s
mayerSubtractionBound laws e {s} 0≤s =
  let
    lower : 1ℝ -ℝ s ≤ℝ e .exp (-ℝ s)
    lower =
      subst
        (λ q → q ≤ℝ e .exp (-ℝ s))
        (sym (subEqAddNeg 1ℝ s))
        (e .bernoulli (-ℝ s))

    upper : e .exp (-ℝ s) ≤ℝ 1ℝ
    upper =
      subst
        (λ q → e .exp (-ℝ s) ≤ℝ q)
        e .expZero
        (e .expNegativeAntitone 0≤s)

    differenceNonnegative : 0ℝ ≤ℝ 1ℝ -ℝ e .exp (-ℝ s)
    differenceNonnegative = subNonnegative upper

    differenceBound : 1ℝ -ℝ e .exp (-ℝ s) ≤ℝ s
    differenceBound =
      ≤ℝ-trans
        (subLeftMono 1ℝ lower)
        (laws .oneMinusOneMinus s)

    argumentIsNegative :
      e .exp (-ℝ s) -ℝ 1ℝ
      ≡
      -ℝ (1ℝ -ℝ e .exp (-ℝ s))
    argumentIsNegative =
      sym (negℝ-sub 1ℝ (e .exp (-ℝ s)))

    absoluteIsDifference :
      absℝ (e .exp (-ℝ s) -ℝ 1ℝ)
      ≡
      1ℝ -ℝ e .exp (-ℝ s)
    absoluteIsDifference =
      trans
        (cong absℝ argumentIsNegative)
        (trans
          (absNeg (1ℝ -ℝ e .exp (-ℝ s)))
          (absOfNonnegative differenceNonnegative))
  in
  subst
    (λ q → q ≤ℝ s)
    absoluteIsDifference
    differenceBound

record FourteenArithmeticCertificate : Set₁ where
  field
    sixteenThreeEightFourPositive :
      0ℝ <ℝ natScaleℝ 16384 1ℝ

    reciprocalNumerical :
      1ℝ /ℝ natScaleℝ 16384 1ℝ
      ≤ℝ
      1ℝ /ℝ natScaleℝ 16000 1ℝ

weakCouplingThresholdAtFourteen :
  (laws : StandardRealReciprocalLaws) →
  (e : BernoulliRealExponential) →
  (arith : FourteenArithmeticCertificate) →
  e .exp (-ℝ (natScaleℝ 14 1ℝ))
  ≤ℝ
  1ℝ /ℝ natScaleℝ 16000 1ℝ
weakCouplingThresholdAtFourteen laws e arith =
  let
    expOneLower :
      1ℝ +ℝ 1ℝ ≤ℝ e .exp 1ℝ
    expOneLower = e .bernoulli 1ℝ

    expFourteenLower :
      natScaleℝ 16384 1ℝ
      ≤ℝ
      e .exp (natScaleℝ 14 1ℝ)
    expFourteenLower =
      subst
        (λ q → natScaleℝ 16384 1ℝ ≤ℝ q)
        (sym (e .expNatPower 14))
        (laws .powerMonotoneNonnegative
          (≤ℝ-trans
            (strictToNonnegative zeroLtOne)
            (strictToNonnegative
              (positiveAddRight {a = 1ℝ} zeroLtOne)))
          expOneLower
          14)

    reciprocalAtFourteen :
      e .exp (-ℝ (natScaleℝ 14 1ℝ))
      ≤ℝ
      1ℝ /ℝ natScaleℝ 16384 1ℝ
    reciprocalAtFourteen =
      subst
        (λ q → q ≤ℝ 1ℝ /ℝ natScaleℝ 16384 1ℝ)
        (e .expNegativeReciprocal (natScaleℝ 14 1ℝ))
        (laws .reciprocalAntitone
          (arith .sixteenThreeEightFourPositive)
          expFourteenLower)
  in
  ≤ℝ-trans reciprocalAtFourteen (arith .reciprocalNumerical)

record LiteralRealGeometricCertificate : Set₁ where
  field
    kernel : OrderedSemiringKernel ℝ
    rho : ℝ
    rhoNonnegative : 0ℝ ≤ℝ rho
    rhoBelowHalf :
      rho ≤ℝ 1ℝ /ℝ (1ℝ +ℝ 1ℝ)
    rhoBelowOne :
      rho <ℝ 1ℝ

    telescoping :
      ∀ n →
      (1ℝ -ℝ rho) *ℝ
        geometricPartialSum kernel rho n
      ≡
      1ℝ -ℝ power kernel rho n

    partialSumNonnegative :
      ∀ n →
      0ℝ ≤ℝ geometricPartialSum kernel rho n

open LiteralRealGeometricCertificate public

halfTimesPartialSumBoundFromTelescoping :
  (laws : StandardRealReciprocalLaws) →
  (certificate : LiteralRealGeometricCertificate) →
  ∀ n →
  (1ℝ /ℝ (1ℝ +ℝ 1ℝ)) *ℝ
    geometricPartialSum (certificate .kernel) (certificate .rho) n
  ≤ℝ
  1ℝ
halfTimesPartialSumBoundFromTelescoping laws certificate n =
  ≤ℝ-trans
    (laws .multiplyLeftMonotoneNonnegative
      (strictToNonnegative (divℝ-positive zeroLtOne zeroLtOne))
      (laws .halfLeOneMinus (certificate .rhoBelowHalf))
      (certificate .partialSumNonnegative n))
    (≤ℝ-trans
      (subst
        (λ q →
          q ≤ℝ 1ℝ)
        (certificate .telescoping n)
        (laws .oneMinusPowerLeOne n
          (laws .powerNonnegative certificate .rhoNonnegative n)))
      (≤ℝ-refl))

standardRealGeometricHalfScaleCancel :
  (laws : StandardRealReciprocalLaws) →
  ∀ {x : ℝ} →
  (1ℝ /ℝ (1ℝ +ℝ 1ℝ)) *ℝ x ≤ℝ 1ℝ →
  x ≤ℝ 1ℝ +ℝ 1ℝ
standardRealGeometricHalfScaleCancel laws = StandardRealReciprocalLaws.halfScaleCancel laws

literalFiniteGeometricUniformBound :
  (laws : StandardRealReciprocalLaws) →
  (certificate : LiteralRealGeometricCertificate) →
  FiniteGeometricUniformBound
    (certificate .kernel)
    (certificate .rho)
literalFiniteGeometricUniformBound laws certificate =
  record
  { ratioNonnegative = certificate .rhoNonnegative
  ; ratioBelowOne =
      certificate .rhoBelowOne
  ; uniformBound = 1ℝ +ℝ 1ℝ
  ; allFinitePartialSumsBounded = λ n →
      standardRealGeometricHalfScaleCancel laws
        (halfTimesPartialSumBoundFromTelescoping laws certificate n)
  }

pureMathSupportLevel : Bool
pureMathSupportLevel = true

physicalWilsonActivityThresholdStillSeparate : Bool
physicalWilsonActivityThresholdStillSeparate = true
