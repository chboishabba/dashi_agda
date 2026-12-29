{-# OPTIONS --safe #-}
module DASHI.Physics.Gravity.EngineeredGravityF8SourceContactExact where

-- Actual scalar contraction identities in W105. The interval tensor
-- receiver sums these identities over its original indexed carrier.
-- No analytic Bianchi theorem, TT admission or source capture is assumed.
open import Agda.Builtin.Equality using (_≡_)
open import Data.List.Base using ([]; _∷_)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)

-- Ordered polarization difference; never replace the original source
-- with the exactly projected witness.
polarizationDifference : ∀ h g h0 g0 →
  h * g - h0 * g0
  ≡ (h - h0) * g + h0 * (g - g0)
polarizationDifference h g h0 g0 = solve (h ∷ g ∷ h0 ∷ g0 ∷ [])

-- Difference between independent represented derivative and the
-- declared first/second jet derivative in a quadratic source entry.
contactDifference : ∀ h g ht gt hd gd →
  (ht * g + h * gt) - (hd * g + h * gd)
  ≡ (ht - hd) * g + h * (gt - gd)
contactDifference h g ht gt hd gd =
  solve (h ∷ g ∷ ht ∷ gt ∷ hd ∷ gd ∷ [])

-- Preserve the donor defect until the actual holonomic Bianchi identity
-- is paid. Each symbol is one signed component on the SAME carrier.
signedSourceTelescope : ∀ raw pairRaw pairTT hol off →
  off + (hol - off) + (pairTT - hol)
      + (pairRaw - pairTT) + (raw - pairRaw)
  ≡ raw
signedSourceTelescope raw pairRaw pairTT hol off =
  solve (raw ∷ pairRaw ∷ pairTT ∷ hol ∷ off ∷ [])

-- The declared gradient is part of the original reduced source; an
-- independent actual-gradient discrepancy does not authorize substitution.
reducedSourceDifference : ∀ raw declared actual →
  (raw - declared) - (raw - actual) ≡ actual - declared
reducedSourceDifference raw declared actual =
  solve (raw ∷ declared ∷ actual ∷ [])
