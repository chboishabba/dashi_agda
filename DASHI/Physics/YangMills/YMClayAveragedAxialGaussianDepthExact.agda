{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.YMClayAveragedAxialGaussianDepthExact where

-- Arithmetic fragment of the actual averaged axial Schur formula.
-- x is the reciprocal square of the cumulative block factor.
-- Reuse the rational ring convention of BalabanYM4RGCommonBudgetClosureExact.
-- The Fourier/alias and analytic source proofs are in the accompanying note;
-- this file does not assert an interacting RG invariant or mass gap.

open import Agda.Builtin.Equality using (_≡_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 1ℚ; _/_; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring

axialInverseCorrection : ℚ → ℚ
axialInverseCorrection x = (+ 1 / 6) * (1ℚ - x)

nestedAxialInverseCorrection :
  ∀ x y →
  axialInverseCorrection (x * y)
  ≡ axialInverseCorrection y + y * axialInverseCorrection x
nestedAxialInverseCorrection x y = Ring.solve-∀ x y

axialTaylorFourth : ℚ → ℚ
axialTaylorFourth x = (+ 1 / 12) * (1ℚ - (+ 2 / 1) * x)

axialTaylorFromInverseCorrection :
  ∀ x →
  axialTaylorFourth x ≡ axialInverseCorrection x - (+ 1 / 12)
axialTaylorFromInverseCorrection x = Ring.solve-∀ x
