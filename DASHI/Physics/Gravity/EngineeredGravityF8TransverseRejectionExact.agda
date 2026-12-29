{-# OPTIONS --safe #-}
module DASHI.Physics.Gravity.EngineeredGravityF8TransverseRejectionExact where

-- Exact entrywise algebra for the original W107 bounded-z, large-k vector
-- chart. Analytic normal expansion and root existence belong to the proof.
open import Agda.Builtin.Equality using (_≡_)
open import Data.List.Base using ([]; _∷_)
import Data.Integer.Base as Int
open import Data.Rational.Base using (ℚ; _/_; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)

two three four half : ℚ
two = Int.+ 2 / 1
three = Int.+ 3 / 1
four = Int.+ 4 / 1
half = Int.+ 1 / 2

-- Frozen quadratic in the dimensionless temporal frequency x = t z.
frozenDiscriminant : ∀ x →
  four * (x * x - x + (Int.+ 1 / 1))
  ≡ (two * x - (Int.+ 1 / 1)) * (two * x - (Int.+ 1 / 1)) + three
frozenDiscriminant x = solve (x ∷ [])

-- The leading matrix response gives i q y = b x at the wall.
-- Keep the four original connection contributions before that substitution.
harmonicLeading : ∀ z b x →
  - ((z + four * b) * x) + b * x
  ≡ - ((z + three * b) * x)
harmonicLeading z b x = solve (z ∷ b ∷ x ∷ [])

-- Real and imaginary parts of (z-b)(z+3b), z=(b+i s b)/2.
-- Retain s^2-3 as a signed residual rather than replacing it silently.
rootProductReal : ∀ b s →
  (- (half * b)) * ((Int.+ 7 / 2) * b)
    - (half * s * b) * (half * s * b)
  ≡ - ((Int.+ 5 / 2) * b * b)
    - (Int.+ 1 / 4) * b * b * (s * s - three)
rootProductReal b s = solve (b ∷ s ∷ [])

rootProductImag : ∀ b s →
  (- (half * b)) * (half * s * b)
    + (half * s * b) * ((Int.+ 7 / 2) * b)
  ≡ (Int.+ 3 / 2) * s * b * b
rootProductImag b s = solve (b ∷ s ∷ [])

-- Actual time-dependent decoupled transverse Euler equation:
-- v=t y(log t), t v_tt=y_tau+y_tautau, v_t=y+y_tau, v/t=y.
eulerRechart : ∀ y dy ddy →
  dy + ddy - (y + dy) + y ≡ ddy
eulerRechart y dy ddy = solve (y ∷ dy ∷ ddy ∷ [])
