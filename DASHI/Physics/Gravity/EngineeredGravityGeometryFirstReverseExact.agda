{-# OPTIONS --safe #-}
module DASHI.Physics.Gravity.EngineeredGravityGeometryFirstReverseExact where

open import Agda.Builtin.Equality using (_≡_)
open import Data.List.Base using ([]; _∷_)
import Data.Integer.Base as Int
open import Data.Rational.Base using (ℚ; _/_; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)

-- Dimensionless rational algebra; analytic curvature identification and
-- physical admission are separate, as in the original Kottler owner.
radial : ℚ → ℚ → ℚ
radial m l = - ((Int.+ 2 / 1) * m) - l

transverse : ℚ → ℚ → ℚ
transverse m l = m - l

massReverse : ∀ m l →
  transverse m l - radial m l ≡ (Int.+ 3 / 1) * m
massReverse m l = solve (m ∷ l ∷ [])

lambdaReverse : ∀ m l →
  - (radial m l + (Int.+ 2 / 1) * transverse m l)
  ≡ (Int.+ 3 / 1) * l
lambdaReverse m l = solve (m ∷ l ∷ [])

activeSum : ∀ e t c d →
  ((Int.+ 2 / 1) * c + d) + ((Int.+ 2 / 1) * t - d)
  + (Int.+ 2 / 1) * (e + t - c)
  ≡ (Int.+ 2 / 1) * (e + (Int.+ 2 / 1) * t)
activeSum e t c d = solve (e ∷ t ∷ c ∷ d ∷ [])

-- Shell flux cancellation, before dividing by the positive radius gap.
shellDipole : ∀ a b g →
  a * a * a * (b * b * b * g)
  + b * b * b * (- (a * a * a * g)) ≡ Int.+ 0 / 1
shellDipole a b g = solve (a ∷ b ∷ g ∷ [])

-- Original Hopf G3 central signed tidal eigenvalue ratio.
hopfTideRatio : ∀ q →
  (Int.+ 5 / 1) * ((Int.+ 208 / 1) * q)
  + (Int.+ 13 / 1) * (- ((Int.+ 80 / 1) * q))
  ≡ Int.+ 0 / 1
hopfTideRatio q = solve (q ∷ [])
