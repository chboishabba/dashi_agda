{-# OPTIONS --safe #-}
module DASHI.Physics.Gravity.F8SignedConformalWallExact where

-- Original F8 material-wall columns after tau = log t, P = t p.
-- Rational algebra only: the Fourier multiplier and causal graph theorems
-- are analytic obligations, not inhabited by these equalities.
open import Agda.Builtin.Equality using (_≡_)
open import Data.List.Base using ([]; _∷_)
import Data.Integer.Base as Int
open import Data.Rational.Base using (ℚ; _/_; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)

zero one two three four six eight : ℚ
zero = Int.+ 0 / 1
one = Int.+ 1 / 1
two = Int.+ 2 / 1
three = Int.+ 3 / 1
four = Int.+ 4 / 1
six = Int.+ 6 / 1
eight = Int.+ 8 / 1

half third sixth : ℚ
half = Int.+ 1 / 2
third = Int.+ 1 / 3
sixth = Int.+ 1 / 6

-- B and C are the original time and tangential stress columns.
-- D and E are the original time and tangential material receivers.
-- Entries are ordered 00,11,22,33,44,03; repeated transverse entries retained.
-- Contract the four exact rows, not their independently normalized magnitudes.
clockPair : ∀ r K →
  (- (half * r)) * (- ((Int.+ 10 / 1) * K * r))
  + (- (half * r)) * (- (two * K * r))
  + (- (half * r)) * (- (two * K * r))
  + (- (half * r)) * (- (two * K * r))
  + (- (six * K))
  ≡ K * (eight * r * r - six)
clockPair r K = solve (r ∷ K ∷ [])

acousticPair : ∀ r w →
  (- half) * (- (six * w))
  + (- sixth) * (- (two * w))
  + (- sixth) * (- (two * w))
  + (- sixth) * (- (two * w))
  + r * (- (six * w * r))
  ≡ w * (four - six * r * r)
acousticPair r w = solve (r ∷ w ∷ [])

clockAcousticCross : ∀ r w →
  (- (half * r)) * (- (six * w))
  + (- (half * r)) * (- (two * w))
  + (- (half * r)) * (- (two * w))
  + (- (half * r)) * (- (two * w))
  + (- (six * w * r))
  ≡ zero
clockAcousticCross r w = solve (r ∷ w ∷ [])

acousticClockCross : ∀ r K →
  (- half) * (- ((Int.+ 10 / 1) * K * r))
  + (- sixth) * (- (two * K * r))
  + (- sixth) * (- (two * K * r))
  + (- sixth) * (- (two * K * r))
  + r * (- (six * K))
  ≡ zero
acousticClockCross r K = solve (r ∷ K ∷ [])

-- Exact decompositions into a strict margin and the two signed cone gaps.
-- If the two gaps are nonnegative, these equalities give the negative
-- work margins used in the analytic weighted-time proof.
clockWorkMargin : ∀ g r →
  g * g - three * r * r + one
  ≡ - (Int.+ 27 / 16)
    - three * (r * r - (Int.+ 11 / 12))
    - ((Int.+ 1 / 16) - g * g)
clockWorkMargin g r = solve (g ∷ r ∷ [])

acousticWorkMargin : ∀ g r →
  g * g - three * r * r + third
  ≡ - (Int.+ 17 / 48)
    - three * (r * r - (Int.+ 1 / 4))
    - ((Int.+ 1 / 16) - g * g)
acousticWorkMargin g r = solve (g ∷ r ∷ [])

-- Positive pairing margins on the selected characteristic cones.
clockPairMargin : ∀ r →
  eight * r * r - six
  ≡ (Int.+ 4 / 3) + eight * (r * r - (Int.+ 11 / 12))
clockPairMargin r = solve (r ∷ [])

acousticPairMargin : ∀ r →
  four - six * r * r
  ≡ (Int.+ 3 / 2) + six * ((Int.+ 5 / 12) - r * r)
acousticPairMargin r = solve (r ∷ [])

-- Scalar coefficient cancels the physical wall-work weight. This
-- multiplication form does not assume any division or inverse at zero.
wallNormalization : ∀ J a h → J * a * h ≡ J * (a * h)
wallNormalization J a h = solve (J ∷ a ∷ h ∷ [])
