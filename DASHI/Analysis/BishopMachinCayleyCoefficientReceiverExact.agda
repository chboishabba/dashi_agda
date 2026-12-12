module DASHI.Analysis.BishopMachinCayleyCoefficientReceiverExact where

-- Johl Brown / DASHI: coefficient-level cut for the original Machin
-- arctan and signed-factorial imaginary exponential. Classical formal
-- differentiation, geometric series and Machin identity retain prior art.
-- The original two pointwise Bishop limit equalities are NOT assumed proved.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_; _+_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Data.Product.Base using (proj₁; proj₂)
import Real as R
import RealProperties as RP
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as C
import DASHI.Foundations.BishopMachinOriginalCayleyFormalSeriesExact as Formal
import DASHI.Analysis.BishopMachinTwoPiPeriodFromImaginaryProductExact as Period
import DASHI.Analysis.BishopMachinTwoPointCayleyCompositionExact as Two
import DASHI.Analysis.BishopSetoidComplexExact as CBridge
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as RationalBridge
import DASHI.Analysis.BishopMachinQuarterPhaseQuadruplicationAlgebraExact as Quad
import DASHI.Analysis.BishopMachinCayleyHalfPhaseToFirstZeroExact as Half
import DASHI.Analysis.BishopImaginaryProductPythagoreanReuseExact as Product
import DASHI.Analysis.BishopMachinFirstPositiveSineZeroFromNativePhaseExact as First
import DASHI.Analysis.BishopMachinPiGlobalSineSignFromTwoBallExact as Global
import DASHI.Foundations.BishopMachinArctanConstructionExact as Machin
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11

i : C.RationalComplex
i = Formal.imaginaryUnit

two : ℚ
two = + 2 / 1

scale : ℚ → C.RationalComplex → C.RationalComplex
scale t (C.complex a b) = C.complex (t * a) (t * b)

rotate : C.RationalComplex → C.RationalComplex
rotate z = C._*c_ i z

-- c0=1, c1=2i, c(n+2)=i*c(n+1).
coefficient : Nat → C.RationalComplex
coefficient = Formal.cayleyFormalCoefficient

-- Universal cleared recurrence. For c(n+1)=i*c(n),
-- (n+2)c(n+2)+n*c(n)=2i*c(n+1), including every n>=1.
rotationRecurrence : (n : ℚ) (z : C.RationalComplex) →
  C._+c_ (scale (n + two) (rotate (rotate z))) (scale n z)
  ≡ scale two (rotate (rotate z))
rotationRecurrence n (C.complex a b) =
  C.complexExt (solve (n ∷ a ∷ b ∷ [])) (solve (n ∷ a ∷ b ∷ []))

firstCoefficient : coefficient 1 ≡ scale two (rotate (coefficient 0))
firstCoefficient = refl

secondCoefficient : scale two (coefficient 2) ≡ scale two (rotate (coefficient 1))
secondCoefficient = refl

coefficientRecurrence : (n : Nat) (r : ℚ) →
  C._+c_ (scale (r + two) (coefficient (suc (suc (suc n)))))
          (scale r (coefficient (suc n)))
  ≡ scale two (rotate (coefficient (suc (suc n))))
coefficientRecurrence n r = rotationRecurrence r (coefficient (suc n))

-- The algebraic coefficients are exact. The remaining native analytic
-- seam is the absolutely convergent composition/degree regrouping of the
-- ORIGINAL atan_B terms with the ORIGINAL exp_C terms, not a new pi object.

module OriginalEndpoints
  (inputs : Round11.BishopCutset)
  (five : Two.OriginalAtanFiveCayleyEvaluation inputs)
  (twoThreeNine : Two.OriginalAtan239CayleyEvaluation inputs) where

  product : Product.Round11ImaginaryExpMultiplicative inputs
  product = Two.nativeExpImagProduct inputs

  halfPhase : Half.OriginalMachinCayleySameObjectEvaluation inputs
  halfPhase = Two.nativeCombinedCayleyFromTwoOriginalAtanValues inputs five twoThreeNine

  quarterEqual : R._≃_ (Quad.quarterCos inputs) (Quad.quarterSin inputs)
  quarterEqual = Half.sourceMachinQuarterEqualityFromCayley inputs product
    (CBridge.≈C-trans halfPhase RationalBridge.originalMachinRationalCayleyIsBishopImaginaryUnit)

  firstPositiveZero : First.SourceMachinFirstPositiveSineZero inputs
  firstPositiveZero = Two.originalMachinFirstPositiveSineZeroFromTwoAtanCayleyValues
    inputs five twoThreeNine

  positiveBeforePi : First.NativeSinePositiveBeforeMachinPi inputs
  positiveBeforePi = Global.round11SinePositiveBeforeMachinPi inputs product quarterEqual

  sineTwoPiShift : (x : R.ℝ) →
    R._≃_ (Product.sinB inputs (R._+_ (R._+_ x Machin.bishopMachinPi) Machin.bishopMachinPi))
      (Product.sinB inputs x)
  sineTwoPiShift x = RP.≃-trans
    (Product.round11SineShiftByMachinPi inputs product quarterEqual (R._+_ x Machin.bishopMachinPi))
    (RP.≃-trans (RP.-‿cong (Product.round11SineShiftByMachinPi inputs product quarterEqual x))
      (RP.neg-involutive (Product.sinB inputs x)))

  cosineTwoPiShift : (x : R.ℝ) →
    R._≃_ (Product.cosB inputs (R._+_ (R._+_ x Machin.bishopMachinPi) Machin.bishopMachinPi))
      (Product.cosB inputs x)
  cosineTwoPiShift x = RP.≃-trans
    (Product.round11CosineShiftByMachinPi inputs product quarterEqual (R._+_ x Machin.bishopMachinPi))
    (RP.≃-trans (RP.-‿cong (Product.round11CosineShiftByMachinPi inputs product quarterEqual x))
      (RP.neg-involutive (Product.cosB inputs x)))

  -- The original literal two-pi period owner is reused directly.
  originalSinePeriod : (x : R.ℝ) →
    R._≃_ (Product.sinB inputs (R._+_ x Period.twoMachinPi)) (Product.sinB inputs x)
  originalSinePeriod = Period.round11SineTwoPiPeriod inputs product quarterEqual

  originalCosinePeriod : (x : R.ℝ) →
    R._≃_ (Product.cosB inputs (R._+_ x Period.twoMachinPi)) (Product.cosB inputs x)
  originalCosinePeriod = Period.round11CosineTwoPiPeriod inputs product quarterEqual
