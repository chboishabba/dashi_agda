{-# OPTIONS --safe #-}
module DASHI.Physics.YMCollectiveColumnWeld where

-- Johl Brown / DASHI, ChatGPT-assisted, 14 December 2026.
-- TG160, Docs/physics/YMClayP408CollectiveColumnWeld20261214.md.
-- Finite algebra for reopening a hybrid prefix. No conditional measure
-- or physical mass-gap theorem is claimed by this module.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; trans)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring

walk-diff : Nat → (Nat → ℚ) → ℚ
walk-diff zero f = 0ℚ
walk-diff (suc n) f =
  (f (suc zero) - f zero) + walk-diff n (λ j → f (suc j))

private
  zero-step : ∀ x → 0ℚ ≡ x - x
  zero-step x = Ring.solve-∀ x

  join-step : ∀ x y z → (y - x) + (z - y) ≡ z - x
  join-step x y z = Ring.solve-∀ x y z

walk-diff-telescope : ∀ n f → walk-diff n f ≡ f n - f zero
walk-diff-telescope zero f = zero-step (f zero)
walk-diff-telescope (suc n) f = trans
  (cong (λ x → (f (suc zero) - f zero) + x)
    (walk-diff-telescope n (λ j → f (suc j))))
  (join-step (f zero) (f (suc zero)) (f (suc n)))

-- Exact nonnegative square slack in the pointwise hybrid budget.
hybrid-square-slack : ∀ a b →
  ((a * a + b * b) + (a * a + b * b)) - ((a - b) * (a - b))
    ≡ (a + b) * (a + b)
hybrid-square-slack a b = Ring.solve-∀ a b

-- Do not discard either mixed sign in the original Gram.
signed-cross : ∀ a b c d →
  (a - b) * (c - d) ≡ a * c - a * d - b * c + b * d
signed-cross a b c d = Ring.solve-∀ a b c d

-- TG161 OS3: scalar power smoothing, finite geometric identity.
-- Conditional projections, spectral calculus and original Wilson collars
-- are the analytical owner YMClayP408OriginalColumnSweep20261214.md.
power : Nat → ℚ → ℚ
power zero x = 1ℚ
power (suc n) x = x * power n x

geometric : Nat → ℚ → ℚ
geometric zero x = 0ℚ
geometric (suc n) x = 1ℚ + x * geometric n x

private
  geometric-base : ∀ x → (1ℚ - x) * 0ℚ ≡ 1ℚ - 1ℚ
  geometric-base x = Ring.solve-∀ x

  geometric-step : ∀ x s →
    (1ℚ - x) * (1ℚ + x * s) ≡ (1ℚ - x) + x * ((1ℚ - x) * s)
  geometric-step x s = Ring.solve-∀ x s

  geometric-close : ∀ x p →
    (1ℚ - x) + x * (1ℚ - p) ≡ 1ℚ - x * p
  geometric-close x p = Ring.solve-∀ x p

geometric-telescope : ∀ n x →
  (1ℚ - x) * geometric n x ≡ 1ℚ - power n x
geometric-telescope zero x = geometric-base x
geometric-telescope (suc n) x = trans
  (geometric-step x (geometric n x))
  (trans (cong (λ y → (1ℚ - x) + x * y) (geometric-telescope n x))
    (geometric-close x (power n x)))

-- TG162, YMClayP408BridgeFilter20261214.md. Odd multiple-angle
-- recurrence after the Chebyshev method of arXiv:1509.06360.
private
  twice : ℚ → ℚ
  twice x = x + x

  rot-a rot-b : ℚ → ℚ → ℚ → ℚ
  rot-a x a b = (twice x - 1ℚ) * a + twice x * b
  rot-b x a b = (twice x - 1ℚ) * b - twice (1ℚ - x) * a

  weight : ℚ → ℚ → ℚ → ℚ
  weight x a b = (1ℚ - x) * (a * a) + x * (b * b)

odd-rotation : ∀ x a b →
  weight x (rot-a x a b) (rot-b x a b) ≡ weight x a b
odd-rotation x a b = Ring.solve-∀ x a b

-- TG164, YMClayP408WallFrequency20261214.md §2.
-- Doubled quotient identity after applying the two product rules.
wall-flux : ∀ (g gx gy gxy a b c : ℚ) →
  twice (g * (gxy - b * gx - a * gy + (a * b - c) * g)) ≡
  twice (g * gxy + a * b * (g * g)) -
  ((twice (g * gx * b) + g * g * c) + (twice (g * gy * a) + g * g * c))
wall-flux g gx gy gxy a b c = Ring.solve-∀ g gx gy gxy a b c

-- TG165 MC5: common partition score cancels in the signed ratio.
-- Analytic transfer and contact transport are separate.
modular-ratio-common : ∀ r d z e c →
  (e - z * (r * d)) - r * (c - z * d) ≡ e - r * c
modular-ratio-common r d z e c = Ring.solve-∀ r d z e c

-- Centered second moment of one weighted entry, summed in MC6.
modular-centered-square : ∀ w f r →
  w * ((f - r) * (f - r)) ≡
  w * (f * f) - (r + r) * (w * f) + w * (r * r)
modular-centered-square w f r = Ring.solve-∀ w f r

-- TG166 §5, Docs/physics/YMClayP408LocalPolarContact20261214.md.
-- x is the lower-to-higher transfer ratio and y its return-arc power.
thermal-increment-pair : ∀ (x y : ℚ) →
  (1ℚ + x * y) - x - y ≡ (1ℚ - x) * (1ℚ - y)
thermal-increment-pair x y = Ring.solve-∀ x y

-- TG166 §1. Scalar electric multiplier without division at degeneracy.
polar-contact : ∀ (e g s p : ℚ) →
  (g * s) * e * p ≡ e * g * (s * p)
polar-contact e g s p = Ring.solve-∀ e g s p

-- TG167 PI4: nonnegative square slack in the bounded-incidence sum.
-- The actual original midpoint state and its operator domain are analytical.
polar-incidence-slack : ∀ (a b : ℚ) →
  (a * a + b * b) - twice (a * b) ≡ (a - b) * (a - b)
polar-incidence-slack a b = Ring.solve-∀ a b

-- PI1 doubled scalar specialization (the full associative identity is Lean).
polar-increment-cancellation : ∀ (t u : ℚ) →
  ((t * t + u * u) - twice (u * t)) + (u - t) * (t - u) ≡
  t * u - u * t
polar-increment-cancellation t u = Ring.solve-∀ t u

-- TG168 CC3, Docs/physics/YMClayP408CollectiveContact20261214.md.
-- Signed smooth bulk reallocation on each actual spectral entry.
smooth-bulk-reallocation : ∀ (w m e d t p : ℚ) →
  (t - p) + (w * w) * (m * t + e * p) ≡
  (1ℚ - (w * w) * d) * (t - p) +
    (w * w) * ((m + d) * t + (e - d) * p)
smooth-bulk-reallocation w m e d t p = Ring.solve-∀ w m e d t p

-- CC14 central second contrast.
collective-contact-central : ∀ (a b : ℚ) →
  (a - b) * (a - b) ≡ (a * a + b * b) - twice (a * b)
collective-contact-central a b = Ring.solve-∀ a b

-- TG169 CS4, Docs/physics/YMClayP408ContrastSlot20261214.md.
-- Doubled crossing identity in the scalar specialization.
contrast-slot-crossing : ∀ (u v l r : ℚ) →
  twice (u * r - l * v) ≡
    (l * (u - v) + (u - v) * r) + ((u + v) * r - l * (u + v))
contrast-slot-crossing u v l r = Ring.solve-∀ u v l r

-- CS2: common scalar derivative cancels in the normalized ratio.
contrast-slot-scalar : ∀ (n c r d : ℚ) →
  (0ℚ - n * c * (r * d)) - r * (0ℚ - n * c * d) ≡ 0ℚ
contrast-slot-scalar n c r d = Ring.solve-∀ n c r d

-- TG170 GD6, Docs/physics/YMClayP408TerminalGaussianDeficit20261214.md.
-- Period-linear normalization cancels from the matched deficit.
terminal-reference-normalization : ∀ (g t r s : ℚ) →
  twice (t * g + r) - (twice t * g + s) ≡ twice r - s
terminal-reference-normalization g t r s = Ring.solve-∀ g t r s

-- Signed budget reallocation; the free-reference enclosure is analytical.
terminal-reference-correction : ∀ (g r s : ℚ) →
  g - (g + twice r - s) ≡ s - twice r
terminal-reference-correction g r s = Ring.solve-∀ g r s

-- TG171 FA2, Docs/physics/YMClayP408SharpFractionalAscent20261214.md.
-- Polynomial curvature factor divided by 12.
fractional-ascent-curvature : ∀ (k : ℚ) →
  ((twice k - 1ℚ) * (twice k - 1ℚ) + twice (k * (twice k - 1ℚ))) -
    (twice (k * (twice k - 1ℚ)) + k * (twice k - 1ℚ)) ≡
  (twice k - 1ℚ) * (k - 1ℚ)
fractional-ascent-curvature k = Ring.solve-∀ k

-- FA2 affine iteration: one exact recurrence weld.
fractional-ascent-recurrence : ∀ (k u c : ℚ) →
  (k - 1ℚ) * (k * u + c) ≡ k * ((k - 1ℚ) * u) + (k - 1ℚ) * c
fractional-ascent-recurrence k u c = Ring.solve-∀ k u c
