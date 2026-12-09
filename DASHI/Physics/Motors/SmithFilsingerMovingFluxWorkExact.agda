{-# OPTIONS --safe #-}
module DASHI.Physics.Motors.SmithFilsingerMovingFluxWorkExact where

-- Exact rational scalar component of the symmetric discrete gradient.
-- Matrix diagonal and cross terms are sums of these bilinear identities.
-- No physical magnetic source or orbit is supplied by this algebra.

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring

-- Four times delta of lambda_a lambda_b weighted by the changing inverse
-- inductance. Polarized identity avoids any division or positivity axiom.
movingBilinearSplit :
  (a b x y u v : ℚ) →
  (b * y * v - a * x * u) + (b * y * v - a * x * u) + (b * y * v - a * x * u) + (b * y * v - a * x * u)
  ≡ (a + b) * ((y - x) * (u + v) + (y + x) * (v - u))
    + ((b - a) * (x * u + y * v) + (b - a) * (x * u + y * v))
movingBilinearSplit a b x y u v = Ring.solve-∀ a b x y u v
