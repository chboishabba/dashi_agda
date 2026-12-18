{-# OPTIONS --safe #-}
module DASHI.Physics.Gravity.EngineeredGravityF8FlatStartExact where

-- W110: zero-sample endpoint correction, with the normalized correction
-- basis carrying derivative one at the initial time. Analytic spline
-- existence and the original zero-jet hypothesis are separate.
open import Agda.Builtin.Equality using (_≡_)
open import Data.List.Base using ([]; _∷_)
import Data.Integer.Base as Int
open import Data.Rational.Base using (ℚ; _/_; _+_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)

zero one third : ℚ
zero = Int.+ 0 / 1
one = Int.+ 1 / 1
third = Int.+ 1 / 3

samplePreservation : ∀ y d →
  y - d * zero ≡ y
samplePreservation y d = solve (y ∷ d ∷ [])

flatDerivative : ∀ d →
  d - d * one ≡ zero
flatDerivative d = solve (d ∷ [])

firstBernsteinControl : ∀ y h d →
  y + h * (d - d * one) * third ≡ y
firstBernsteinControl y h d = solve (y ∷ h ∷ d ∷ [])

-- Applying one linear correction to the original signed source lanes
-- commutes with taking their reduced-source difference.
signedSeam : ∀ q s d e r →
  (q - s) - (d - e) * r ≡ (q - d * r) - (s - e * r)
signedSeam q s d e r = solve (q ∷ s ∷ d ∷ e ∷ r ∷ [])
