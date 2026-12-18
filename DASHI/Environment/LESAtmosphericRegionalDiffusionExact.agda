module DASHI.Environment.LESAtmosphericRegionalDiffusionExact where

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; ∣_∣)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; subst; trans; sym)
import DASHI.Environment.LESAtmosphericAdaptiveSupportExact as Adaptive
import DASHI.Analysis.WeightedCoarseFineOrthogonalExact as Coarse

mix : ℚ → ℚ → ℚ → ℚ
mix k a b = (1ℚ - k) * a + k * b

pair-sum : ∀ k a b → mix k a b + mix k b a ≡ a + b
pair-sum = solve-∀

pair-difference : ∀ k a b c d →
  mix k a b - mix k c d ≡ mix k (a - c) (b - d)
pair-difference = solve-∀

positive-product-abs : ∀ k a → 0ℚ ≤ k → ∣ k * a ∣ ≡ k * ∣ a ∣
positive-product-abs k a kNN =
  trans (Q.∣p*q∣≡∣p∣*∣q∣ k a)
    (cong (λ z → z * ∣ a ∣) (Q.0≤p⇒∣p∣≡p kNN))

mix-abs : ∀ k a b → 0ℚ ≤ k → 0ℚ ≤ (1ℚ - k) →
  ∣ mix k a b ∣ ≤ mix k ∣ a ∣ ∣ b ∣
mix-abs k a b kNN cNN =
  subst (λ u → ∣ mix k a b ∣ ≤ u)
    (cong₂ _+_ (positive-product-abs (1ℚ - k) a cNN)
      (positive-product-abs k b kNN))
    (Q.∣p+q∣≤∣p∣+∣q∣ ((1ℚ - k) * a) (k * b))

pair-nonexpansive : ∀ k a b → 0ℚ ≤ k → 0ℚ ≤ (1ℚ - k) →
  ∣ mix k a b ∣ + ∣ mix k b a ∣ ≤ ∣ a ∣ + ∣ b ∣
pair-nonexpansive k a b kNN cNN =
  subst (λ u → ∣ mix k a b ∣ + ∣ mix k b a ∣ ≤ u)
    (pair-sum k ∣ a ∣ ∣ b ∣)
    (Q.+-mono-≤ (mix-abs k a b kNN cNN) (mix-abs k b a kNN cNN))

pair-map-nonexpansive : ∀ k a b c d →
  0ℚ ≤ k → 0ℚ ≤ (1ℚ - k) →
  ∣ mix k a b - mix k c d ∣ + ∣ mix k b a - mix k d c ∣
  ≤ ∣ a - c ∣ + ∣ b - d ∣
pair-map-nonexpansive k a b c d kNN cNN =
  subst (λ z → z ≤ ∣ a - c ∣ + ∣ b - d ∣)
    (cong₂ _+_ (cong ∣_∣ (sym (pair-difference k a b c d)))
      (cong ∣_∣ (sym (pair-difference k b a d c))))
    (pair-nonexpansive k (a - c) (b - d) kNN cNN)

-- A deferred fine flux is not deleted population.
regional-internal-cancellation : ∀ a b h →
  (a - h) + (b + h) ≡ a + b
regional-internal-cancellation = solve-∀

-- Difference-of-storage numerator used to avoid subtracting large stores.
storage-difference-numerator : ∀ d m dd dm →
  (d + dd) * (d + dd) * m - d * d * (m + dm)
  ≡ m * ((d + d) * dd + dd * dd) - d * d * dm
storage-difference-numerator = solve-∀

open Adaptive using (storage-jensen; compact-correct) public
-- Global chronological schedule lifting, heat-margin certificate, clipping
-- modulus, and full nonlinear composition remain distinct formal gates.
