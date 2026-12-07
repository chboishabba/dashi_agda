module DASHI.Analysis.BishopOriginalImaginaryDiagonalLimitExact where

-- Johl Brown / DASHI: actual diagonal finite-factorial approximants to
-- the original imaginary phase, using the existing compact-uniform
-- tail proof and original atan convergence. No composition premise.
-- Bishop/Bridges, Murray, Csimma and original source owners retain credit.
-- Source-written; exact-head Agda acceptance outstanding.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Real as R
import RealProperties as RP
import Sequence as Seq
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopOriginalImaginaryFactorialContinuityExact as T
import DASHI.Analysis.BishopOriginalExponentialUniformCompactTailExact as Tail
import DASHI.Analysis.BishopUniformLimitSequentialContinuityExact as Uniform
import DASHI.Analysis.BishopMachinOriginalAtanFiniteStageLimitExact as Stage
import DASHI.Analysis.BishopMachinTwoPointCayleyCompositionExact as Two
import DASHI.Analysis.BishopPowerFirstOrderDifferenceFactorisationExact as Power
import DASHI.Foundations.BishopMachinArctanConstructionExact as Atan
import DASHI.Foundations.BishopExponentialSeriesConvergenceExact as Exp
import DASHI.Moonshine.BishopMachinSetoidComplexInstanceExact as Route
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11

module Diagonal
  (trig : C.BishopSetoidComplexTranscendentals)
  (component : T.Component)
  (input : Nat → R.ℝ)
  (target : R.ℝ)
  (inputConverges : Seq._ConvergesTo_ input target)
  where

  module Actual = T.Actual trig component

  approximation : Nat → R.ℝ
  approximation n = Seq.SeriesOf (T.term component (input n)) n

  -- The cutoff is chosen from one common compact ball, not from a
  -- point-dependent sequence of unbounded factorial tail constants.
  diagonalConverges : Seq._ConvergesTo_ approximation (T.value trig component target)
  diagonalConverges with Seq.convergent⇒bounded (target , inputConverges)
  ... | sequenceBound , Seq.bound* positiveIndexBound =
    let
      bound = R._⊔_ sequenceBound (R.∣ target ∣)
      targetBound = RP.x≤y⊔x (R.∣ target ∣) sequenceBound
      boundNN = RP.0≤x⇒nonNegx
        (RP.≤-trans (RP.nonNegx⇒0≤x (RP.nonNeg∣x∣ target)) targetBound)

      inputBound : (n : Nat) → .{{_ : N.NonZero n}} → R._≤_ (R.∣ input n ∣) bound
      inputBound n = RP.≤-trans (positiveIndexBound n)
        (RP.x≤x⊔y sequenceBound (R.∣ target ∣))

      continuous = Actual.sequentiallyContinuous input target inputConverges
    in
    Seq.con* (λ
      { (suc k-1) →
        let
          k = suc k-1
          precision = 2 * k
          tailIndex = Tail.sourceExpUniformTailCutoff bound precision
          receipt = Seq.convergence-getter
            (T.value trig component target , continuous) precision
          cutoff = N._⊔_ tailIndex (proj₁ receipt)
          half = Uniform.inversePrecision precision
        in
        cutoff ,
        (λ { (suc n-1) past →
          let
            n = suc n-1
            beyond : N._≤_ cutoff n
            beyond = NP.≤-trans (NP.n≤1+n cutoff) past
            tailPast = NP.≤-trans (NP.m≤m⊔n tailIndex (proj₁ receipt)) beyond
            valuePast = NP.≤-trans
              (NP.s≤s (NP.m≤n⊔m tailIndex (proj₁ receipt))) past
            p = approximation n
            v = T.value trig component (input n)
            z = T.value trig component target
            tailError = RP.≤-respˡ-≃ (RP.∣x-y∣≃∣y-x∣ p v)
              (Actual.TailProof.sourceExpUniformLimitError
                bound boundNN (input n) (inputBound n) precision n tailPast)
            valueError = proj₂ receipt n valuePast
            open RP.ℝ-Solver
            open RP.≤-Reasoning
          in begin
            R.∣ R._-_ p z ∣
            ≈⟨ RP.∣-∣-cong
                  (solve 3 (λ p v z → p ⊖ z ⊜ (p ⊖ v) ⊕ (v ⊖ z))
                    RP.≃-refl p v z) ⟩
            R.∣ R._+_ (R._-_ p v) (R._-_ v z) ∣
            ≤⟨ RP.∣x+y∣≤∣x∣+∣y∣ (R._-_ p v) (R._-_ v z) ⟩
            R._+_ (R.∣ R._-_ p v ∣) (R.∣ R._-_ v z ∣)
            ≤⟨ RP.+-mono-≤ tailError valueError ⟩
            R._+_ half half
            ≈⟨ Uniform.halfPlusHalf k ⟩
            Uniform.inversePrecision k ∎
        })
      })

-- The literal exp_B(0) factor is retained, so this has exactly the
-- same target as the original Bishop Cartesian imaginary exponential.
diagonalPhase : Round11.BishopCutset → R.ℝ → Nat → C.BishopComplex
diagonalPhase inputs x n =
  C.complex
    (R._*_ (Exp.bishopExp R.0ℝ)
      (Seq.SeriesOf (T.term T.real (Stage.doubleInput x n)) n))
    (R._*_ (Exp.bishopExp R.0ℝ)
      (Seq.SeriesOf (T.term T.imag (Stage.doubleInput x n)) n))

diagonalPhaseConverges : ∀ inputs x inside →
  Stage.ComplexConverges (diagonalPhase inputs x)
    (Two.expImag inputs (Two.double (Atan.bishopAtanHalfBall x inside)))
diagonalPhaseConverges inputs x inside =
  let
    trig = Route.machinTranscendentals inputs
    target = Two.double (Atan.bishopAtanHalfBall x inside)
    e = Exp.bishopExp R.0ℝ
    conv = Stage.doubleInputConverges x inside
    module Re = Diagonal trig T.real (Stage.doubleInput x) target conv
    module Im = Diagonal trig T.imag (Stage.doubleInput x) target conv
  in
  Seq.xₙyₙ→x₀y₀
    (e , Power.constantConverges e)
    (T.value trig T.real target , Re.diagonalConverges)
  ,
  Seq.xₙyₙ→x₀y₀
    (e , Power.constantConverges e)
    (T.value trig T.imag target , Im.diagonalConverges)

fiveDiagonalConverges : ∀ inputs →
  Stage.ComplexConverges (diagonalPhase inputs Atan.bishopOneFifth)
    (Two.expImag inputs (Two.double Two.atanFive))
fiveDiagonalConverges inputs =
  diagonalPhaseConverges inputs Atan.bishopOneFifth Atan.bishopOneFifthInsideHalf

twoThreeNineDiagonalConverges : ∀ inputs →
  Stage.ComplexConverges (diagonalPhase inputs Atan.bishopOneTwoHundredThirtyNinth)
    (Two.expImag inputs (Two.double Two.atan239))
twoThreeNineDiagonalConverges inputs =
  diagonalPhaseConverges inputs Atan.bishopOneTwoHundredThirtyNinth Atan.bishopOneTwoHundredThirtyNinthInsideHalf
