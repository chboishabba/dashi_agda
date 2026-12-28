module DASHI.Physics.YangMills.YMClayPureMathExponentialGeometricExact where

------------------------------------------------------------------------
-- PURE MATHEMATICAL SUPPORT FOR YM PHASE 2B
--
-- These are standard ordered-real/exponential deductions. They do not
-- identify a Wilson activity or discharge the physical SU(3) RG estimate.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)

open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; -ℝ_; _/ℝ_; absℝ
  ; _≤ℝ_; _<ℝ_; zeroLtOne; strictToNonnegative
  ; positiveAddRight; addPositive; divℝ-positive; mulNonnegative
  ; ≤ℝ-refl; ≤ℝ-trans; subNonnegative; subLeftMono
  ; absOfNonnegative; absNeg; subEqAddNeg; negℝ-sub
  ; negEqSubZero; subSelf; *-comm
  ; divℝ-lt-one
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

private
  negZeroℝ : (-ℝ 0ℝ) ≡ 0ℝ
  negZeroℝ = trans (negEqSubZero 0ℝ) (subSelf 0ℝ)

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
        (BernoulliRealExponential.expZero e)
        (subst
          (λ q → e .exp (-ℝ s) ≤ℝ q)
          (cong (e .exp) negZeroℝ)
          (e .expNegativeAntitone 0≤s))

    differenceNonnegative : 0ℝ ≤ℝ 1ℝ -ℝ e .exp (-ℝ s)
    differenceNonnegative = subNonnegative upper

    differenceBound : 1ℝ -ℝ e .exp (-ℝ s) ≤ℝ s
    differenceBound =
      ≤ℝ-trans
        (subLeftMono 1ℝ lower)
        (subst
          (λ q → 1ℝ -ℝ (1ℝ -ℝ s) ≤ℝ q)
          (laws .oneMinusOneMinus s)
          (≤ℝ-refl))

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
    (sym absoluteIsDifference)
    differenceBound

record FourteenArithmeticCertificate : Set₁ where
  field
    powerOfTwoFourteen :
      realPower (1ℝ +ℝ 1ℝ) 14 ≡ natScaleℝ 16384 1ℝ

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
        (subst
          (λ q → q ≤ℝ realPower (e .exp 1ℝ) 14)
          (FourteenArithmeticCertificate.powerOfTwoFourteen arith)
          (laws .powerMonotoneNonnegative
            (strictToNonnegative
              (addPositive zeroLtOne zeroLtOne))
            expOneLower
            14))

    reciprocalAtFourteen :
      e .exp (-ℝ (natScaleℝ 14 1ℝ))
      ≤ℝ
      1ℝ /ℝ natScaleℝ 16384 1ℝ
    reciprocalAtFourteen =
      subst
        (λ q → q ≤ℝ 1ℝ /ℝ natScaleℝ 16384 1ℝ)
        (sym (e .expNegativeReciprocal (natScaleℝ 14 1ℝ)))
        (laws .reciprocalAntitone
          (FourteenArithmeticCertificate.sixteenThreeEightFourPositive arith)
          expFourteenLower)
  in
  ≤ℝ-trans reciprocalAtFourteen
    (FourteenArithmeticCertificate.reciprocalNumerical arith)

record LiteralRealGeometricCertificate : Set₁ where
  field
    kernel : OrderedSemiringKernel ℝ
    rho : ℝ
    kernelRhoNonnegative :
      OrderedSemiringKernel.LessEqual kernel
        (OrderedSemiringKernel.zero kernel) rho
    kernelRhoBelowOne :
      OrderedSemiringKernel.StrictlyLess kernel rho
        (OrderedSemiringKernel.one kernel)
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

    powerMatchesReal :
      ∀ n →
      power kernel rho n ≡ realPower rho n

    partialSumNonnegative :
      ∀ n →
      0ℝ ≤ℝ geometricPartialSum kernel rho n

    kernelPartialSumsBounded :
      ∀ n →
      OrderedSemiringKernel.LessEqual kernel
        (geometricPartialSum kernel rho n)
        (1ℝ +ℝ 1ℝ)

open LiteralRealGeometricCertificate public

private
  realPowerNonnegativeFromRho :
    ∀ {rho : ℝ} →
    0ℝ ≤ℝ rho →
    ∀ n →
    0ℝ ≤ℝ realPower rho n
  realPowerNonnegativeFromRho 0≤rho zero =
    strictToNonnegative zeroLtOne
  realPowerNonnegativeFromRho 0≤rho (suc n) =
    mulNonnegative 0≤rho
      (realPowerNonnegativeFromRho 0≤rho n)

halfTimesPartialSumBoundFromTelescoping :
  (laws : StandardRealReciprocalLaws) →
  (certificate : LiteralRealGeometricCertificate) →
  ∀ n →
  (1ℝ /ℝ (1ℝ +ℝ 1ℝ)) *ℝ
    geometricPartialSum (certificate .kernel) (certificate .rho) n
  ≤ℝ
  1ℝ
halfTimesPartialSumBoundFromTelescoping laws certificate n =
  let
    partial = geometricPartialSum (certificate .kernel) (certificate .rho) n
    half = 1ℝ /ℝ (1ℝ +ℝ 1ℝ)
    oneMinus = 1ℝ -ℝ certificate .rho

    scaledBound : half *ℝ partial ≤ℝ oneMinus *ℝ partial
    scaledBound =
      subst
        (λ q → half *ℝ partial ≤ℝ q)
        (*-comm partial oneMinus)
        (subst
          (λ q → q ≤ℝ partial *ℝ oneMinus)
          (*-comm partial half)
          (laws .multiplyLeftMonotoneNonnegative
            (certificate .partialSumNonnegative n)
            (laws .halfLeOneMinus (certificate .rhoBelowHalf))))

    telescoped : half *ℝ partial ≤ℝ 1ℝ -ℝ realPower (certificate .rho) n
    telescoped =
      subst
        (λ q → half *ℝ partial ≤ℝ q)
        (trans
          (certificate .telescoping n)
          (cong
            (λ q → 1ℝ -ℝ q)
            (certificate .powerMatchesReal n)))
        scaledBound
  in
  ≤ℝ-trans
    telescoped
    (laws .oneMinusPowerLeOne n
      (realPowerNonnegativeFromRho
        (certificate .rhoNonnegative)
        n))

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
  { ratioNonnegative = certificate .kernelRhoNonnegative
  ; ratioBelowOne =
      certificate .kernelRhoBelowOne
  ; uniformBound = 1ℝ +ℝ 1ℝ
  ; allFinitePartialSumsBounded =
      certificate .kernelPartialSumsBounded
  }

pureMathSupportLevel : Bool
pureMathSupportLevel = true

physicalWilsonActivityThresholdStillSeparate : Bool
physicalWilsonActivityThresholdStillSeparate = true
