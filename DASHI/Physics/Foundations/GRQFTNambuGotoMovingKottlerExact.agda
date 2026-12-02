{-# OPTIONS --safe #-}
module DASHI.Physics.Foundations.GRQFTNambuGotoMovingKottlerExact where
open import Agda.Builtin.Equality using (_≡_)
open import Data.List.Base using ([]; _∷_)
import Data.Integer.Base as Int
open import Data.Rational.Base using (ℚ; _/_; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)
import DASHI.Physics.Foundations.GRQFTNambuGotoRepulsiveBubbleMaxCutExact as Bubble
import DASHI.Physics.Foundations.GRQFTNambuGotoSurfaceActionExact as Surface

-- Fix the original R=2 action, not its radius-scaled family.
a : ℚ
a = Surface.surfaceSigma8Pi Surface.fixtureSurfaceSource / (Int.+ 2 / 1)

betaPlusCleared : ℚ → ℚ
betaPlusCleared r =
  (Int.+ 144 / 1) *
    ((Int.+ 2 / 1) * Bubble.fixtureMass
     + ((Bubble.fixtureExteriorLambda - Bubble.fixtureInteriorLambda)
          / (Int.+ 3 / 1) - a * a) * r * r * r)

betaPlusClearedExact : ∀ r →
  betaPlusCleared r ≡ r * r * r + (Int.+ 64 / 1)
betaPlusClearedExact r = solve (r ∷ [])

exteriorLapseCleared : ℚ → ℚ
exteriorLapseCleared r =
  r - (Int.+ 2 / 1) * Bubble.fixtureMass
    - Bubble.fixtureExteriorLambda * r * r * r / (Int.+ 3 / 1)

-- 324 R^4 V = (1296 R³ (R f+) - (36 R² beta+)²)/4.
potentialNumerator : ℚ → ℚ
potentialNumerator r =
  ((Int.+ 1296 / 1) * r * r * r * exteriorLapseCleared r
    - betaPlusCleared r * betaPlusCleared r) / (Int.+ 4 / 1)

positiveFactor : ℚ → ℚ
positiveFactor r =
  (Int.+ 43 / 1) * r * r * r * r
  + (Int.+ 172 / 1) * r * r * r
  + (Int.+ 192 / 1) * r * r
  + (Int.+ 256 / 1) * r
  + (Int.+ 256 / 1)

potentialFactorization : ∀ r →
  potentialNumerator r ≡
  - ((r - Bubble.fixtureRadius) * (r - Bubble.fixtureRadius) * positiveFactor r)
potentialFactorization r = solve (r ∷ [])

equilibriumNumerator : potentialNumerator Bubble.fixtureRadius ≡ Int.+ 0 / 1
equilibriumNumerator = solve []

-- Calculus identification with N'' is proved separately in the analytic note.
numeratorSecondJet : ℚ → ℚ
numeratorSecondJet r =
  - ((Int.+ 1290 / 1) * r * r * r * r)
  + (Int.+ 3888 / 1) * r * r
  - (Int.+ 1056 / 1) * r

equilibriumSecondJet : numeratorSecondJet Bubble.fixtureRadius ≡ - (Int.+ 7200 / 1)
equilibriumSecondJet = solve []

israelDifferenceOfSquares : ∀ d w →
  (d + w * w) * (d + w * w) - (d - w * w) * (d - w * w)
  ≡ (Int.+ 4 / 1) * d * w * w
israelDifferenceOfSquares d w = solve (d ∷ w ∷ [])

-- Algebra only; no physical admission inferred.
