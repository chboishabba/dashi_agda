module DASHI.Analysis.BishopOriginalDominatedFactorialContinuityExact where

-- Johl Brown / DASHI: generalize the actual existing compact-uniform
-- factorial tail and sequential continuity proof, to consume the original
-- imaginary factorial component series. No new real series evaluator.
-- Proof bodies adapted from BishopOriginalExponentialUniformCompactTailExact
-- and BishopOriginalExponentialSequentialContinuityExact, retaining
-- original source ownership and the original reference cutoff.
-- Source-written; exact-head native kernel check outstanding.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
import Data.Nat.Base as N using (NonZero; _≤_; _≥_)
open N using (NonZero; _≤_; _≥_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Rational.Unnormalised using (_/_; 0ℚᵘ)
import Real as R
import RealProperties as RP
import Sequence as Seq
import DASHI.Foundations.BishopExponentialSeriesConvergenceExact as Exp
import DASHI.Analysis.BishopOriginalExponentialUniformCompactTailExact as Tail
import DASHI.Analysis.BishopUniformLimitSequentialContinuityExact as Uniform

module Series
  (terms : R.ℝ → Nat → R.ℝ)
  (f : R.ℝ → R.ℝ)
  (converges : ∀ point → Seq._ConvergesTo_ (Seq.SeriesOf (terms point)) (f point))
  (majorizes : (bound : R.ℝ) → R.NonNegative bound →
    (point : R.ℝ) → R._≤_ (R.∣ point ∣) bound → (degree : Nat) →
    R._≤_ (R.∣ terms point degree ∣) (Exp.expMagnitudeTerm bound degree))
  where

  partial : R.ℝ → Nat → R.ℝ
  partial point count = Seq.SeriesOf (terms point) count

  orderedSourceExpUniformFiniteTail :
    (bound : R.ℝ) →
    R.NonNegative bound →
    (point : R.ℝ) →
    R._≤_ (R.∣ point ∣) bound →
    (k : Nat) → .{{_ : NonZero k}} →
    (m n : Nat) →
    m ≤ n →
    m ≥ Tail.sourceExpUniformTailCutoff bound k →
    n ≥ Tail.sourceExpUniformTailCutoff bound k →
    R._≤_
      (R.∣ Seq.∑ (terms point) m n ∣)
      (Uniform.inversePrecision k)
  orderedSourceExpUniformFiniteTail bound nn point inside k
      m n m≤n mPast nPast =
    RP.≤-trans
      (Seq.∑-triangle-inequality (terms point) m n m≤n)
      (RP.≤-trans
        (Seq.∑-mono-≤
          (majorizes bound nn point inside)
          m n m≤n)
        (RP.≤-trans
          (RP.x≤∣x∣ {x = Seq.∑ (Exp.expMagnitudeTerm bound) m n})
          (proj₂
            (Seq.cauchyConvergenceTest-if
              (Exp.expMagnitudeTerm bound)
              (Exp.expMagnitudeSeriesConvergent bound) k)
            m n mPast nPast)))

  sourceExpUniformFiniteTail :
    (bound : R.ℝ) →
    R.NonNegative bound →
    (point : R.ℝ) →
    R._≤_ (R.∣ point ∣) bound →
    (k : Nat) → .{{_ : NonZero k}} →
    (m n : Nat) →
    m ≥ Tail.sourceExpUniformTailCutoff bound k →
    n ≥ Tail.sourceExpUniformTailCutoff bound k →
    R._≤_
      (R.∣ Seq.∑ (terms point) m n ∣)
      (Uniform.inversePrecision k)
  sourceExpUniformFiniteTail bound nn point inside k m n mPast nPast
      with NP.≤-total m n
  ... | inj₁ m≤n =
    orderedSourceExpUniformFiniteTail
      bound nn point inside k m n m≤n mPast nPast
  ... | inj₂ n≤m =
    RP.≤-respˡ-≃
      (RP.≃-trans
        (RP.≃-symm
          (RP.∣-x∣≃∣x∣ {x = Seq.∑ (terms point) m n}))
        (RP.∣-∣-cong
          (Seq.neg-flips-∑ (terms point) m n)))
      (orderedSourceExpUniformFiniteTail
        bound nn point inside k n m n≤m nPast mPast)

  sourceExpFinitePartialMinusIsTail :
    (point : R.ℝ) (m n : Nat) →
    R._≃_
      (R._-_
        (Seq.SeriesOf (terms point) n)
        (Seq.SeriesOf (terms point) m))
      (Seq.∑ (terms point) m n)
  sourceExpFinitePartialMinusIsTail point zero n =
    let open RP.ℝ-Solver
    in solve 1
      (λ prefix → prefix ⊖ Κ 0ℚᵘ ⊜ prefix)
      RP.≃-refl (Seq.SeriesOf (terms point) n)
  sourceExpFinitePartialMinusIsTail point (suc m) n = RP.≃-refl

  -- Original SOURCE exp(x) is definitionally the unique limit of the
  -- selected terms series; never name a second "exp" evaluator.
  sourceExpUniformLimitError :
    (bound : R.ℝ) →
    R.NonNegative bound →
    (point : R.ℝ) →
    R._≤_ (R.∣ point ∣) bound →
    (k : Nat) → .{{_ : NonZero k}} →
    (m : Nat) →
    m ≥ Tail.sourceExpUniformTailCutoff bound k →
    R._≤_
      (R.∣
        R._-_
          (f point)
          (Seq.SeriesOf (terms point) m)
      ∣)
      (Uniform.inversePrecision k)
  sourceExpUniformLimitError bound nn point inside k m mPast =
    let
      convergent = f point , converges point
      cutoff = Tail.sourceExpUniformTailCutoff bound k
      partial = Seq.SeriesOf (terms point)
      limit = f point

      shifted : Nat → R.ℝ
      shifted n = partial (n + cutoff)

      shiftedConverges : Seq._ConvergesTo_ shifted limit
      shiftedConverges =
        Seq.xₙ⊆yₙ∧yₙ→y⇒xₙ→y
          (Seq.subseq*
            ((λ n → n + cutoff)
            , (λ n → RP.≃-refl)
            , (λ n → NP.n<1+n (n + cutoff))))
          convergent

      constantNegative : Nat → R.ℝ
      constantNegative n = R.-_ (partial m)

      constantConverges : Seq._isConvergent constantNegative
      constantConverges =
        (R.-_ (partial m)) ,
        Seq.xₙ≃c⇒xₙ→c
          (λ {(suc n) → RP.≃-refl})

      differenceConverges :
        Seq._ConvergesTo_
          (λ n → R._-_ (shifted n) (partial m))
          (R._-_ limit (partial m))
      differenceConverges =
        Seq.xₙ+yₙ→x₀+y₀
          (limit , shiftedConverges)
          constantConverges

      absConvergent :
        Seq._isConvergent
          (λ n → R.∣ R._-_ (shifted n) (partial m) ∣)
      absConvergent =
        (R.∣ R._-_ limit (partial m) ∣) ,
        Seq.∣xₙ∣→∣x₀∣
          ((R._-_ limit (partial m)) , differenceConverges)

      boundEach : (n : Nat) →
        R._≤_
          (R.∣ R._-_ (shifted n) (partial m) ∣)
          (Uniform.inversePrecision k)
      boundEach n =
        RP.≤-respˡ-≃
          (RP.∣-∣-cong
            (sourceExpFinitePartialMinusIsTail point m (n + cutoff)))
          (sourceExpUniformFiniteTail
            bound nn point inside k m (n + cutoff)
            mPast (NP.m≤n+m cutoff n))
    in
    Seq.xₙ≤y⇒limxₙ≤y boundEach absConvergent

  -- An all-point uniform original EXP approximation on each fixed ball,
  -- with exactly one cutoff from the convergent reference majorant.
  sourceExpUniformApproximationOnBall :
    (bound : R.ℝ) →
    R.NonNegative bound →
    (k : Nat) → .{{_ : NonZero k}} →
    (point : R.ℝ) →
    R._≤_ (R.∣ point ∣) bound →
    R._≤_
      (R.∣
        R._-_
          (Seq.SeriesOf (terms point)
            (Tail.sourceExpUniformTailCutoff bound k))
          (f point)
      ∣)
      (Uniform.inversePrecision k)
  sourceExpUniformApproximationOnBall bound nn k point inside =
    RP.≤-respˡ-≃
      (RP.∣x-y∣≃∣y-x∣
        (f point)
        (Seq.SeriesOf (terms point)
          (Tail.sourceExpUniformTailCutoff bound k)))
      (sourceExpUniformLimitError
        bound nn point inside
        k (Tail.sourceExpUniformTailCutoff bound k)
        NP.≤-refl)


  module Continuous
    (finiteContinuous : (input : Nat → R.ℝ) → (limit : R.ℝ) →
      Seq._ConvergesTo_ input limit → (count : Nat) →
      Seq._ConvergesTo_ (λ n → partial (input n) count) (partial limit count))
    where

    sequentiallyContinuous :
      Uniform.SequentiallyContinuous f
    sequentiallyContinuous
        input limit inputConverges
        with Seq.convergent⇒bounded (limit , inputConverges)
    ... | sequenceBound , Seq.bound* positiveIndexBound =
      let
        bound = R._⊔_ sequenceBound (R.∣ limit ∣)

        pointBounded : (n : Nat) → .{{_ : N.NonZero n}} →
          R._≤_ (R.∣ input n ∣) bound
        pointBounded n =
          RP.≤-trans
            (positiveIndexBound n)
            (RP.x≤x⊔y sequenceBound (R.∣ limit ∣))

        limitBounded : R._≤_ (R.∣ limit ∣) bound
        limitBounded =
          RP.x≤y⊔x (R.∣ limit ∣) sequenceBound

        boundNonnegative : R.NonNegative bound
        boundNonnegative =
          RP.0≤x⇒nonNegx
            (RP.≤-trans
              (RP.nonNegx⇒0≤x (RP.nonNeg∣x∣ limit))
              limitBounded)

        open RP.ℝ-Solver
      in
      Seq.con*
        (λ
          { (suc k-1) →
            let
              k = suc k-1
              fine = 2 * (2 * k)
              cutoffIndex = Tail.sourceExpUniformTailCutoff bound fine
              finiteConverges =
                finiteContinuous
                  input limit inputConverges cutoffIndex
              receipt =
                Seq.convergence-getter
                  (partial limit cutoffIndex , finiteConverges)
                  (2 * k)
              cutoff = suc (proj₁ receipt)
              quarter = Uniform.inversePrecision fine
              half = Uniform.inversePrecision (2 * k)
              whole = Uniform.inversePrecision k
            in
            proj₁ receipt ,
            (λ
              { (suc n-1) n≥cutoff →
                let
                  n = suc n-1

                  tailAtInput =
                    sourceExpUniformApproximationOnBall
                      bound boundNonnegative fine
                      (input n) (pointBounded n)

                  tailAtLimit =
                    sourceExpUniformApproximationOnBall
                      bound boundNonnegative fine
                      limit limitBounded

                  middle =
                    proj₂ receipt n n≥cutoff

                  reversedFirst =
                    RP.≤-respˡ-≃
                      (RP.∣x-y∣≃∣y-x∣
                        (partial (input n) cutoffIndex)
                        (f (input n)))
                      tailAtInput
                in
                let open RP.≤-Reasoning
                in begin
                  R.∣ R._-_
                    (f (input n))
                    (f limit) ∣
                    ≤⟨ Uniform.threeLegTriangle
                          (f (input n))
                          (partial (input n) cutoffIndex)
                          (partial limit cutoffIndex)
                          (f limit) ⟩
                  R._+_
                    (R.∣ R._-_
                      (f (input n))
                      (partial (input n) cutoffIndex) ∣)
                    (R._+_
                      (R.∣ R._-_
                        (partial (input n) cutoffIndex)
                        (partial limit cutoffIndex) ∣)
                      (R.∣ R._-_
                        (partial limit cutoffIndex)
                        (f limit) ∣))
                    ≤⟨ RP.+-mono-≤ reversedFirst
                          (RP.+-mono-≤ middle tailAtLimit) ⟩
                  R._+_ quarter (R._+_ half quarter)
                    ≈⟨ solve 3
                          (λ q h q′ →
                            q ⊕ (h ⊕ q′) ⊜ (q ⊕ q′) ⊕ h)
                          RP.≃-refl quarter half quarter ⟩
                  R._+_ (R._+_ quarter quarter) half
                    ≈⟨ RP.+-congˡ half (Uniform.halfPlusHalf (2 * k)) ⟩
                  R._+_ half half
                    ≈⟨ Uniform.halfPlusHalf k ⟩
                  whole ∎
              })
          })

