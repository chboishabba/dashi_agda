module DASHI.Physics.YangMills.YMClayCoherentResponseTailExact where

-- P.53 finite rational telescope on the same separated positive response.
-- No continuum or interacting exponential rate claimed; kernel not run.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as QP
import Data.Rational.Tactic.RingSolver as Ring
open import Relation.Binary.PropositionalEquality using (cong; subst; sym; trans)
import DASHI.Physics.YangMills.BalabanYM4CubicCouplingDriftTelescopeExact as C

diff : (Nat → ℚ) → Nat → ℚ
diff k n = k n - k (suc n)

-- Index n denotes n+1 separated placements, including placement zero.
count : Nat → ℚ
count zero = 1ℚ
count (suc n) = count n + 1ℚ

countNN : ∀ n → 0ℚ ≤ count n
countNN zero = QP.nonNegative⁻¹ 1ℚ
countNN (suc n) =
  subst (λ x → x ≤ count (suc n))
    (QP.+-identityˡ 0ℚ)
    (QP.+-mono-≤ (countNN n) (QP.nonNegative⁻¹ 1ℚ))

sumDiff : (Nat → ℚ) → Nat → ℚ
sumDiff k zero = diff k zero
sumDiff k (suc n) = sumDiff k n + diff k (suc n)

telescope : ∀ k n → sumDiff k n ≡ k zero - k (suc n)
telescope k zero = refl
telescope k (suc n) =
  trans (cong (λ x → x + diff k (suc n)) (telescope k n))
    (Ring.solve-∀ (k zero) (k (suc n)) (k (suc (suc n))))

lastBelowSum : ∀ k →
  (∀ j → diff k (suc j) ≤ diff k j) →
  ∀ n → count n * diff k n ≤ sumDiff k n
lastBelowSum k mono zero =
  C.transport-≤ (Ring.solve-∀ (diff k zero)) refl QP.≤-refl
lastBelowSum k mono (suc n) =
  let
    prior = lastBelowSum k mono n
    scaled = C.scaleˡ-nonNeg (countNN n) (mono n)
    added = QP.+-mono-≤ (QP.≤-trans scaled prior) QP.≤-refl
  in
  subst (λ x → x ≤ sumDiff k (suc n))
    (Ring.solve-∀ (count n) (diff k (suc n))) added

-- Nonnegative endpoint is all that is needed for this finite prefix bound.
prefixResponseBound : ∀ k →
  (∀ j → diff k (suc j) ≤ diff k j) →
  ∀ n → 0ℚ ≤ k (suc n) → count n * diff k n ≤ k zero
prefixResponseBound k mono n endNN =
  let
    belowTel = subst (λ x → count n * diff k n ≤ x)
      (telescope k n) (lastBelowSum k mono n)
    lower = k zero - k (suc n)
    endBound : lower ≤ k zero
    endBound = C.transport-≤
      (QP.+-identityʳ lower)
      (Ring.solve-∀ (k zero) (k (suc n)))
      (QP.+-mono-≤ QP.≤-refl endNN)
  in QP.≤-trans belowTel endBound
