{-# OPTIONS --safe #-}
module DASHI.Physics.Motors.SmithFilsingerPlanetaryInternalFaceWorkExact where

-- Signed rational work: cancel the SAME two directed internal wave
-- tranches. Never replace outer forcing by fixed internal incidence.
-- Finite identity only; field equations and measurement separate.

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; _+_; _-_)
import Data.Rational.Tactic.RingSolver as Ring

internalWaveCancellation :
  (outerIn outerOut down up sheet lower : ℚ) →
  ((outerIn + up) - (outerOut + down)) +
  ((down - up) - (sheet + lower))
  ≡ (outerIn - outerOut) - (sheet + lower)
internalWaveCancellation a b c d e f = Ring.solve-∀ a b c d e f
