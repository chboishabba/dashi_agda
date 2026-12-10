{-# OPTIONS --safe #-}
module DASHI.Physics.Gravity.EngineeredGravityF8ConformalWallExact where

open import Agda.Builtin.Equality using (_≡_)
open import Data.List.Base using ([]; _∷_)
import Data.Integer.Base as Int
open import Data.Rational.Base using (ℚ; _/_; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)

-- Exact rational coefficient algebra of the original F8 material/Israel
-- receiver, in P = t p and tau = log t. No continuum analytic hypothesis
-- is inhabited here. W104 proof states the analytic estimates separately.

one half third sixth : ℚ
one = Int.+ 1 / 1
half = Int.+ 1 / 2
third = Int.+ 1 / 3
sixth = Int.+ 1 / 6

clockPair : ℚ → ℚ
clockPair r =
  (- (half * r)) * (- ((Int.+ 10 / 1) * r))
  + (Int.+ 3 / 1) * ((- (half * r)) * (- ((Int.+ 2 / 1) * r)))
  - (Int.+ 6 / 1)

acousticPair : ℚ → ℚ
acousticPair r =
  r * (- ((Int.+ 6 / 1) * r))
  + (- half) * (- (Int.+ 6 / 1))
  + (Int.+ 3 / 1) * ((- sixth) * (- (Int.+ 2 / 1)))

clockPairExact : ∀ r →
  clockPair r ≡ (Int.+ 8 / 1) * r * r - (Int.+ 6 / 1)
clockPairExact r = solve (r ∷ [])

acousticPairExact : ∀ r →
  acousticPair r ≡ (Int.+ 4 / 1) - (Int.+ 6 / 1) * r * r
acousticPairExact r = solve (r ∷ [])

-- Keep both cross-channel observations, not merely the diagonal.
clockReadsAcoustic : ∀ r w →
  (- (half * r)) * (- ((Int.+ 6 / 1) * w))
  + (Int.+ 3 / 1) * ((- (half * r)) * (- ((Int.+ 2 / 1) * w)))
  - (Int.+ 6 / 1) * w * r ≡ Int.+ 0 / 1
clockReadsAcoustic r w = solve (r ∷ w ∷ [])

acousticReadsClock : ∀ r K →
  (- half) * (- ((Int.+ 10 / 1) * K * r))
  + (Int.+ 3 / 1) * ((- sixth) * (- ((Int.+ 2 / 1) * K * r)))
  - (Int.+ 6 / 1) * K * r ≡ Int.+ 0 / 1
acousticReadsClock r K = solve (r ∷ K ∷ [])

-- Real part of z (z^2 + s k^2), with z = g + i omega.
signedWork : ∀ g o k s →
  g * (g * g - o * o + s * k * k)
    - o * ((Int.+ 2 / 1) * g * o)
  ≡ g * (g * g - (Int.+ 3 / 1) * o * o + s * k * k)
signedWork g o k s = solve (g ∷ o ∷ k ∷ s ∷ [])

-- Exact margin decompositions: every residual on the right is
-- nonnegative under the corresponding stated real cone hypotheses.
-- These are ring equalities, not formal proofs of real analytic estimates.
clockPairMargin : ∀ r →
  clockPair r ≡ (Int.+ 4 / 3)
    + (Int.+ 8 / 1) * (r * r - (Int.+ 11 / 12))
clockPairMargin r = solve (r ∷ [])

acousticPairMargin : ∀ r →
  acousticPair r ≡ (Int.+ 3 / 2)
    + (Int.+ 6 / 1) * ((Int.+ 5 / 12) - r * r)
acousticPairMargin r = solve (r ∷ [])

clockWorkMargin : ∀ r g →
  - (g * g - (Int.+ 3 / 1) * r * r + one)
  ≡ (Int.+ 27 / 16)
    + (Int.+ 3 / 1) * (r * r - (Int.+ 11 / 12))
    + ((Int.+ 1 / 16) - g * g)
clockWorkMargin r g = solve (r ∷ g ∷ [])

acousticWorkMargin : ∀ r g →
  - (g * g - (Int.+ 3 / 1) * r * r + third)
  ≡ (Int.+ 17 / 48)
    + (Int.+ 3 / 1) * (r * r - (Int.+ 1 / 4))
    + ((Int.+ 1 / 16) - g * g)
acousticWorkMargin r g = solve (r ∷ g ∷ [])

-- Literal lower clock row after the conformal jet substitution.
-- U = u_tau, L = P00_tau, J = tr(Psp)_tau, c = t K_t/K.
clockLower : ∀ U u l j L J c →
  - ((Int.+ 3 / 1) + c) * U - (Int.+ 3 / 1) * u
    - half * (L - l + J - j)
    - ((Int.+ 3 / 1) + half * c) * l + U
  ≡ - (half * (L + J))
    - ((Int.+ 2 / 1) + c) * U - (Int.+ 3 / 1) * u
    + half * (l + j) - ((Int.+ 3 / 1) + half * c) * l
clockLower U u l j L J c = solve (U ∷ u ∷ l ∷ j ∷ L ∷ J ∷ c ∷ [])

-- Literal lower longitudinal row after the same conformal jet change.
fluidLower : ∀ X x V v →
  X - x + V - v + V
  ≡ X + (Int.+ 2 / 1) * V - v - x
fluidLower X x V v = solve (X ∷ x ∷ V ∷ v ∷ [])
