{-# OPTIONS --safe #-}
module DASHI.Physics.Gravity.EngineeredGravityF8SubsidiarySourceExact where

-- Entrywise signed source algebra for the W106 receiver.
-- The covariant Bianchi, Codazzi and causal PDE identities are in the
-- analytic proof; these rational equalities do not inhabit them.
open import Agda.Builtin.Equality using (_≡_)
open import Data.List.Base using ([]; _∷_)
import Data.Integer.Base as Int
open import Data.Rational.Base using (ℚ; _/_; _+_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)

two half : ℚ
two = Int.+ 2 / 1
half = Int.+ 1 / 2

-- raw, declared gradient, actual gradient, stored reduced source.
-- The stored reduced seam is not silently set to zero.
totalSourceResidual : ∀ raw declared actual reduced →
  raw - reduced - actual
  ≡ (declared - actual) - (reduced - raw + declared)
totalSourceResidual raw declared actual reduced =
  solve (raw ∷ declared ∷ actual ∷ reduced ∷ [])

-- One component of the same linear trace-reversed divergence receiver.
subsidiaryForcing : ∀ raw declared actual reduced →
  two * reduced + two * actual
  ≡ two * (raw + (actual - declared) + (reduced - raw + declared))
subsidiaryForcing raw declared actual reduced =
  solve (raw ∷ declared ∷ actual ∷ reduced ∷ [])

-- E-lowered skew is retained separately from the symmetric Israel update.
skewReopen : ∀ a b →
  half * (a + b) + half * (a - b) ≡ a
skewReopen a b = solve (a ∷ b ∷ [])

-- Wall Robin receiver. d and n are tangential and normal gauge derivatives,
-- k is the extrinsic connection term, not the Fourier wave number.
robinReopen : ∀ f reduced raw declared d n k →
  two * (f + reduced) + d + n - k
  ≡ two * (f + raw + (half * (d + n - k) - declared)
                    + (reduced - raw + declared))
robinReopen f reduced raw declared d n k =
  solve (f ∷ reduced ∷ raw ∷ declared ∷ d ∷ n ∷ k ∷ [])
