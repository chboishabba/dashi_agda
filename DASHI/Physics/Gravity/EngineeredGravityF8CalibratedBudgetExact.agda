{-# OPTIONS --safe #-}
module DASHI.Physics.Gravity.EngineeredGravityF8CalibratedBudgetExact where

-- Rational identities for the calibrated W109 subsidiary energy.
-- Analytic coefficient bounds, integration and PDE regularity are separate.
open import Agda.Builtin.Equality using (_≡_)
open import Data.List.Base using ([]; _∷_)
import Data.Integer.Base as Int
open import Data.Rational.Base using (ℚ; _/_; _+_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)

half quarter threeQuarters two four : ℚ
half = Int.+ 1 / 2
quarter = Int.+ 1 / 4
threeQuarters = Int.+ 3 / 4
two = Int.+ 2 / 1
four = Int.+ 4 / 1

sharpCoercivity : ∀ E u g →
  E + u * g + g * g - threeQuarters * E
  ≡ quarter * (E - u * u) + (g + half * u) * (g + half * u)
sharpCoercivity E u g = solve (E ∷ u ∷ g ∷ [])

forcingWorkReserve : ∀ E u g →
  four * (E + u * g + g * g) - (u + two * g) * (u + two * g)
  ≡ four * E - u * u
forcingWorkReserve E u g = solve (E ∷ u ∷ g ∷ [])

youngWork : ∀ x y →
  quarter * x * x + y * y - x * y
  ≡ (half * x - y) * (half * x - y)
youngWork x y = solve (x ∷ y ∷ [])

-- Positive rational slack in the explicit Gronwall rate.
rateSlack :
  (Int.+ 47 / 1) - ((Int.+ 34 / 1) * (Int.+ 4 / 3) + (Int.+ 1 / 1))
  ≡ Int.+ 2 / 3
rateSlack = solve []

-- Reserve for the full Euclidean covariant derivative, not a Lorentz norm.
gradientSlack :
  (Int.+ 64 / 1) - two * ((Int.+ 1 / 1) + (Int.+ 3 / 1) * (Int.+ 25 / 4))
  ≡ Int.+ 49 / 2
gradientSlack = solve []
