module DASHI.Analysis.BishopMachinOriginalAtanFiniteStageLimitExact where

-- Johl Brown / DASHI: literal finite-input phase convergence and exact
-- target Cayley prefix convergence on the same Bishop carrier. The
-- remaining comparison is the actual nested finite-stage composition
-- error, not an independent sine/cosine continuity or target-limit axiom.

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Real as R
import RealProperties as RP
import Sequence as Seq
import DASHI.Foundations.BishopMachinArctanConstructionExact as Atan
import DASHI.Foundations.BishopExponentialSeriesConvergenceExact as Exp
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Foundations.BishopPowerSeriesElementaryBridgeExact as E
import DASHI.Analysis.BishopMachinTwoPointCayleyCompositionExact as Two
import DASHI.Analysis.BishopOriginalImaginaryFactorialContinuityExact as Trig
import DASHI.Analysis.BishopMachinOriginalCayleyFinitePrefixExact as Prefix
import DASHI.Analysis.BishopMachinOriginalCayleyPrefixLimitExact as Limit
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Bridge
import DASHI.Foundations.BishopMachinOriginalCayleyRationalPointAlgebraExact as Points
import DASHI.Foundations.BishopMachinExistingCayleyReuseExact as Cayley
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as Q
import DASHI.Analysis.BishopPowerFirstOrderDifferenceFactorisationExact as Power
import DASHI.Analysis.BishopVanishingDifferenceConvergenceExact as Vanish
import DASHI.Moonshine.BishopMachinSetoidComplexInstanceExact as Route
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11

atanPartial : R.ℝ → Nat → R.ℝ
atanPartial x n = Seq.SeriesOf (Atan.atanSignedTerm x) n

doubleInput : R.ℝ → Nat → R.ℝ
doubleInput x n = Two.double (atanPartial x n)

doubleInputConverges : ∀ x inside →
  Seq._ConvergesTo_ (doubleInput x) (Two.double (Atan.bishopAtanHalfBall x inside))
doubleInputConverges x inside =
  Seq.xₙ+yₙ→x₀+y₀
    (Atan.bishopAtanHalfBall x inside , Atan.bishopAtanHalfBallConverges x inside)
    (Atan.bishopAtanHalfBall x inside , Atan.bishopAtanHalfBallConverges x inside)

finitePhase : Round11.BishopCutset → R.ℝ → Nat → C.BishopComplex
finitePhase inputs x n = Two.expImag inputs (doubleInput x n)

ComplexConverges : (Nat → C.BishopComplex) → C.BishopComplex → Set
ComplexConverges f z =
  Seq._ConvergesTo_ (λ n → C.re (f n)) (C.re z)
  × Seq._ConvergesTo_ (λ n → C.im (f n)) (C.im z)

finitePhaseConverges : ∀ inputs x inside →
  ComplexConverges (finitePhase inputs x)
    (Two.expImag inputs (Two.double (Atan.bishopAtanHalfBall x inside)))
finitePhaseConverges inputs x inside =
  let
    T = Route.machinTranscendentals inputs
    target = Two.double (Atan.bishopAtanHalfBall x inside)
    e = Exp.bishopExp R.0ℝ
    conv = doubleInputConverges x inside
  in
  Seq.xₙyₙ→x₀y₀
    (e , Power.constantConverges e)
    (E.bishopCos (C.dataSet T) target ,
      Trig.originalCosineSequentiallyContinuous T (doubleInput x) target conv)
  ,
  Seq.xₙyₙ→x₀y₀
    (e , Power.constantConverges e)
    (E.bishopSin (C.dataSet T) target ,
      Trig.originalSineSequentiallyContinuous T (doubleInput x) target conv)

fiveFiniteConverges : ∀ inputs →
  ComplexConverges (finitePhase inputs Atan.bishopOneFifth)
    (Two.expImag inputs (Two.double Two.atanFive))
fiveFiniteConverges inputs =
  finitePhaseConverges inputs Atan.bishopOneFifth Atan.bishopOneFifthInsideHalf

twoThreeNineFiniteConverges : ∀ inputs →
  ComplexConverges (finitePhase inputs Atan.bishopOneTwoHundredThirtyNinth)
    (Two.expImag inputs (Two.double Two.atan239))
twoThreeNineFiniteConverges inputs =
  finitePhaseConverges inputs Atan.bishopOneTwoHundredThirtyNinth Atan.bishopOneTwoHundredThirtyNinthInsideHalf

-- Original rational targets: the previous literal point owners and the
-- original Machin phase owner have equal normalized coordinates.
fiveTargetSame : Points.cayleyAtOneFifth ≡ Cayley.fivePhase
fiveTargetSame = refl

twoThreeNineTargetSame : Points.cayleyAtOneTwoHundredThirtyNinth ≡ Cayley.twoHundredThirtyNinePhase
twoThreeNineTargetSame = refl

-- This is an exact transfer, not an analytic evaluation assumption
-- hidden in a new carrier: the only remaining proof is the explicit
-- finite-stage difference bound against the already convergent target.
transportComparison : (left right : Nat → C.BishopComplex) →
  (target : C.BishopComplex) →
  (error : Nat → R.ℝ) →
  ComplexConverges right target →
  Seq._ConvergesTo_ error R.0ℝ →
  (∀ n → R._≤_ (R.∣ R._-_ (C.re (left n)) (C.re (right n)) ∣) (R.∣ error n ∣)) →
  (∀ n → R._≤_ (R.∣ R._-_ (C.im (left n)) (C.im (right n)) ∣) (R.∣ error n ∣)) →
  ComplexConverges left target
transportComparison left right target error conv err realBound imagBound =
  Vanish.vanishingDifferenceConvergence (proj₁ conv) err realBound ,
  Vanish.vanishingDifferenceConvergence (proj₂ conv) err imagBound

complexLimitUnique : ∀ f x y →
  ComplexConverges f x → ComplexConverges f y → C._≈C_ x y
complexLimitUnique f x y first second =
  C.complex-equivalent
    (Seq.uniqueness-of-limits (proj₁ first) (proj₁ second))
    (Seq.uniqueness-of-limits (proj₂ first) (proj₂ second))

fiveFromComparison : (inputs : Round11.BishopCutset) →
  (error : Nat → R.ℝ) →
  Seq._ConvergesTo_ error R.0ℝ →
  (∀ n → R._≤_ (R.∣ R._-_ (C.re (finitePhase inputs Atan.bishopOneFifth n))
    (C.re (Bridge.embedOriginalComplex (Prefix.prefix Points.oneFifth n))) ∣) (R.∣ error n ∣)) →
  (∀ n → R._≤_ (R.∣ R._-_ (C.im (finitePhase inputs Atan.bishopOneFifth n))
    (C.im (Bridge.embedOriginalComplex (Prefix.prefix Points.oneFifth n))) ∣) (R.∣ error n ∣)) →
  Two.OriginalAtanFiveCayleyEvaluation inputs
fiveFromComparison inputs error err reBound imBound =
  C.≈C-trans
    (complexLimitUnique (finitePhase inputs Atan.bishopOneFifth) _ _
      (fiveFiniteConverges inputs)
      (transportComparison (finitePhase inputs Atan.bishopOneFifth)
        (λ n → Bridge.embedOriginalComplex (Prefix.prefix Points.oneFifth n))
        (Bridge.embedOriginalComplex Points.cayleyAtOneFifth)
        error Limit.fivePrefixLimit err reBound imBound))
    (Bridge.embedOriginalComplexCongruent fiveTargetSame)

twoThreeNineFromComparison : (inputs : Round11.BishopCutset) →
  (error : Nat → R.ℝ) →
  Seq._ConvergesTo_ error R.0ℝ →
  (∀ n → R._≤_ (R.∣ R._-_ (C.re (finitePhase inputs Atan.bishopOneTwoHundredThirtyNinth n))
    (C.re (Bridge.embedOriginalComplex (Prefix.prefix Points.oneTwoHundredThirtyNinth n))) ∣) (R.∣ error n ∣)) →
  (∀ n → R._≤_ (R.∣ R._-_ (C.im (finitePhase inputs Atan.bishopOneTwoHundredThirtyNinth n))
    (C.im (Bridge.embedOriginalComplex (Prefix.prefix Points.oneTwoHundredThirtyNinth n))) ∣) (R.∣ error n ∣)) →
  Two.OriginalAtan239CayleyEvaluation inputs
twoThreeNineFromComparison inputs error err reBound imBound =
  C.≈C-trans
    (complexLimitUnique (finitePhase inputs Atan.bishopOneTwoHundredThirtyNinth) _ _
      (twoThreeNineFiniteConverges inputs)
      (transportComparison (finitePhase inputs Atan.bishopOneTwoHundredThirtyNinth)
        (λ n → Bridge.embedOriginalComplex (Prefix.prefix Points.oneTwoHundredThirtyNinth n))
        (Bridge.embedOriginalComplex Points.cayleyAtOneTwoHundredThirtyNinth)
        error Limit.twoThreeNinePrefixLimit err reBound imBound))
    (Bridge.embedOriginalComplexCongruent twoThreeNineTargetSame)
