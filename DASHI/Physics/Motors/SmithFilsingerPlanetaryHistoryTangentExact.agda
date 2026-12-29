{-# OPTIONS --safe #-}
module DASHI.Physics.Motors.SmithFilsingerPlanetaryHistoryTangentExact where

-- Rational scalar components of the midpoint and energy derivative.
-- The actual matrix resolvent and positive-support event supply their
-- own premises. No physical target or global differentiability assumed.
open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring

midpointTangentRearrange :
  (a h dm dx da m f : ℚ) →
  (dm - dx) - h * (a * dm + da * m + f)
  ≡ (dm - h * a * dm) - (dx + h * (da * m + f))
midpointTangentRearrange a h dm dx da m f = Ring.solve-∀ a h dm dx da m f

kineticDifferenceTangent :
  (x y dx dy : ℚ) →
  (y * dy - x * dx) + (y * dy - x * dx)
  ≡ (dy - dx) * (y + x) + (y - x) * (dy + dx)
kineticDifferenceTangent x y dx dy = Ring.solve-∀ x y dx dy
