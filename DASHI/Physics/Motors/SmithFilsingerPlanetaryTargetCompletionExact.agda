{-# OPTIONS --safe #-}
module DASHI.Physics.Motors.SmithFilsingerPlanetaryTargetCompletionExact where

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring

-- Scalar polarized component of the target ellipsoid, written without
-- inverses. Summing components requires the actual positive metric and
-- centre equation, not an assumed physical receiving-state witness.
targetCompletion :
  (h x c : ℚ) →
  (h * c + h * c) * x - h * x * x
  ≡ h * c * c - h * (x - c) * (x - c)
targetCompletion h x c = Ring.solve-∀ h x c
