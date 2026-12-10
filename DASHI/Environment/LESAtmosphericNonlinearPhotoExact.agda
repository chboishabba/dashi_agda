module DASHI.Environment.LESAtmosphericNonlinearPhotoExact where

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; ∣_∣)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (subst; cong₂; trans)
import DASHI.Environment.LESAtmosphericAdaptiveSupportExact as Adaptive
import DASHI.Environment.LESAtmosphericRegionalDiffusionExact as Diffusion
import DASHI.Environment.LESAtmosphericReactivePlasmaExact as Plasma

-- On the traversed edge the heavy ion population sum is unchanged, so its
-- affine Hodge coefficient is unchanged even though adjacent edges revise.
transport-hodge : ∀ m k a b x →
  m + k * ((a - x) + (b + x)) ≡ m + k * (a + b)
transport-hodge = solve-∀

-- Constant-Hodge storage gives the strictly convex part of the transport
-- cost. Add Adaptive.storage-jensen on each other positive Hodge edge.
-- This division-cleared equality alone does not prove the root modulus.
quadratic-jensen : ∀ t d e →
  (1ℚ - t) * d * d + t * e * e
  - Adaptive.blend t d e * Adaptive.blend t d e
  ≡ t * (1ℚ - t) * (d - e) * (d - e)
quadratic-jensen = solve-∀

-- Literal local rate product, used before the donor/cap admission.
rate-difference : ∀ a b c d → a * b - c * d ≡ (a - c) * b + c * (b - d)
rate-difference = solve-∀

-- Photon absorption N -> p + e uses the original local species carrier.
photo-heavy : ∀ n p a x → (n - x) + (p + x) + a ≡ n + p + a
photo-heavy = solve-∀

photo-charge : ∀ p e a x → (p + x) - (e + x) - a ≡ p - e - a
photo-charge = solve-∀

-- Photon energy enters from a delayed packet, not from a fresh heat source.
photo-energy : ∀ heat uv vis chem revision →
  (heat + uv + vis - chem - revision) + chem + revision ≡ heat + uv + vis
photo-energy = solve-∀

emission-energy : ∀ heat emitted pending →
  (heat - emitted) + (pending + emitted) ≡ heat + pending
emission-energy = solve-∀

route-partition : ∀ source a b → source * a + source * b ≡ source * (a + b)
route-partition = solve-∀

-- One delay-bin accumulation: source energy error is counted at its
-- arrival, not repeatedly injected into subsequent material states.
delay-sum : ∀ pending arrived next → (pending + next - arrived) + arrived ≡ pending + next
delay-sum = solve-∀

-- Algebraic elimination of the chronological error feedback majorant.
feedback-rearrange : ∀ f a q → f - (a + q * f) ≡ (1ℚ - q) * f - a
feedback-rearrange = solve-∀

feedback-left : ∀ f q → f - q * f ≡ (1ℚ - q) * f
feedback-left = solve-∀

feedback-right : ∀ a q f → (a + q * f) - q * f ≡ a
feedback-right = solve-∀

-- Actual order-level elimination, before division by the positive margin.
feedback-bound : ∀ f a q → f ≤ a + q * f → (1ℚ - q) * f ≤ a
feedback-bound f a q h =
  subst (λ upper → (1ℚ - q) * f ≤ upper) (feedback-right a q f)
    (subst (λ lower → lower ≤ (a + q * f) - q * f) (feedback-left f q)
      (Q.+-mono-≤ h Q.≤-refl))

route-weighted-abs : ∀ a b source → 0ℚ ≤ a → 0ℚ ≤ b →
  ∣ a * source ∣ + ∣ b * source ∣ ≡ (a + b) * ∣ source ∣
route-weighted-abs a b source aNN bNN =
  trans (cong₂ _+_ (Diffusion.positive-product-abs a source aNN)
    (Diffusion.positive-product-abs b source bNN))
    (route-partition-right a b ∣ source ∣)
  where
  route-partition-right : ∀ x y z → x * z + y * z ≡ (x + y) * z
  route-partition-right = solve-∀

open Adaptive using (storage-jensen; compact-correct) public
open Diffusion using (pair-map-nonexpansive; regional-internal-cancellation) public
open Plasma using (transport-tail; transport-head; thermal-ledger) public
-- Finite event schedule inequality lifting, real norm, strict curvature,
-- variable Hodge contraction, photon delay bounds and numerical enclosure
-- still require kernel acceptance; no postulates or closed status here.
