{-# OPTIONS --safe #-}
module DASHI.Physics.Motors.SmithFilsingerResonanceParityExact where

-- Scalar pieces of the signed projection / work square.
-- No claim of an inhabited material or physical frequency conversion.
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; _+_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)

oddLinear : (a b x u : ℚ) →
  a * (- x) + b * (- u) ≡ - (a * x + b * u)
oddLinear a b x u = solve (a ∷ b ∷ x ∷ u ∷ [])

evenWork : (x y : ℚ) →
  (- x) * (- y) ≡ x * y
evenWork x y = solve (x ∷ y ∷ [])

signedReconstruct : (a b : ℚ) →
  (a + b) + (a + (- b)) ≡ a + a
signedReconstruct a b = solve (a ∷ b ∷ [])
