{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.YMClayRelativeStaplePairContactExact where

-- Binary rational scalar component of conditional product centering.
-- Not a continuous Haar or physical gap theorem. Kernel not run.
open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring

interaction : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ
interaction p q x y k = ((x - p) * (y - q)) * k

firstMarginalZero : ∀ p q y k →
  (1ℚ - p) * interaction p q 0ℚ y k
    + p * interaction p q 1ℚ y k ≡ 0ℚ
firstMarginalZero p q y k = Ring.solve-∀ p q y k

secondMarginalZero : ∀ p q x k →
  (1ℚ - q) * interaction p q x 0ℚ k
    + q * interaction p q x 1ℚ k ≡ 0ℚ
secondMarginalZero p q x k = Ring.solve-∀ p q x k

varianceFactor : ∀ p →
  (1ℚ - p) * ((0ℚ - p) * (0ℚ - p))
    + p * ((1ℚ - p) * (1ℚ - p)) ≡ p * (1ℚ - p)
varianceFactor p = Ring.solve-∀ p
