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

-- Polarization of the scalar target completion: the same cross term
-- occurs in each pair of source columns. This is an exact scalar
-- identity, not an asserted matrix PSD or physical material witness.
polarizedTargetCompletion :
  (h x y c d : ℚ) →
  h * c * y + h * x * d - h * x * y
  ≡ h * c * d - h * (x - c) * (y - d)
polarizedTargetCompletion h x y c d = Ring.solve-∀ h x y c d

-- Cross-block cancellation on the same observed/hidden decomposition.
-- Scalar real/imaginary components of skew cross action contribute
-- zero to the Hermitian sum; the matrix support identities are separate.
skewCrossCancellation : (x y : ℚ) →
  x * y + (x - x - y * x) ≡ x - x
skewCrossCancellation x y = Ring.solve-∀ x y
