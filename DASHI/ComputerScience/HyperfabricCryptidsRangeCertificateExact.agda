module DASHI.ComputerScience.HyperfabricCryptidsRangeCertificateExact where

-- Classical ordered-product bound, DASHI integration; Paper 9 midpoint
-- and retained prefix geometry referenced in controlling roadmap.
-- This source proves the final pointwise exclusion from bounds; the
-- uniform block bound producer and interval enclosure kernel remain open.
open import DASHI.Core.Prelude
import DASHI.ComputerScience.HyperfabricCryptidsArithmeticExact as A

rhs : Nat → Nat → Nat
rhs n q = A.radixPower n (suc ((n ∸ 1) ∸ A.width q))

lhs : Nat → Nat → Nat
lhs n product = (n ∸ 1) * product

excludeFromBounds : (n q product lower upper : Nat) →
  lower ≤ lhs n product → rhs n q ≤ upper → upper ≤ lower →
  A.RHThreshold n q product → ⊥
excludeFromBounds n q product lower upper lo hi sep (_ , hit) =
  <⇒≱ hit (≤-trans hi (≤-trans sep lo))

excludeFromGuard : (n q product : Nat) →
  (A.width q ≤ n ∸ 1 → ⊥) → A.RHThreshold n q product → ⊥
excludeFromGuard n q product noWidth (w , _) = noWidth w

-- Cover an explicit interval with proof-producing pointwise bounds.
-- No endpoint-only or unbounded extrapolation.
record RangeCertificate (a b : Nat) (q product : Nat → Nat) : Set where
  field
    exclude : (n : Nat) → a ≤ n → n ≤ b →
      A.RHThreshold n (q n) (product n) → ⊥

boundsToRange : (a b : Nat) (q product : Nat → Nat) →
  ((n : Nat) → a ≤ n → n ≤ b →
    (A.width (q n) ≤ n ∸ 1 → ⊥) ⊎
    Σ Nat (λ lo → Σ Nat (λ hi →
      (lo ≤ lhs n (product n)) × (rhs n (q n) ≤ hi) × (hi ≤ lo)))) →
  RangeCertificate a b q product
boundsToRange a b q product bounds = record { exclude = at }
  where
  at : (n : Nat) → a ≤ n → n ≤ b →
    A.RHThreshold n (q n) (product n) → ⊥
  at n low high with bounds n low high
  ... | inj₁ guard = excludeFromGuard n (q n) (product n) guard
  ... | inj₂ (lo , hi , l , h , sep) =
    excludeFromBounds n (q n) (product n) lo hi l h sep
