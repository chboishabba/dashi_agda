module DASHI.Arithmetic.GoldbachPrimeSupportCapacityExact where

-- Actual positive-factor quotient certificate. Classical divisibility
-- and ordered product; DASHI application of prime multiplicity and PNP
-- selective support. No prime-distribution claim.
open import DASHI.Core.Prelude

data AlignedLE : List Nat → List Nat → Set where
  nil : AlignedLE [] []
  cons : ∀ {p q ps qs} → p ≤ q → AlignedLE ps qs →
    AlignedLE (p ∷ ps) (q ∷ qs)

product : List Nat → Nat
product [] = 1
product (p ∷ ps) = p * product ps

productMono : ∀ {ps qs} → AlignedLE ps qs → product ps ≤ product qs
productMono nil = ≤-refl
productMono (cons h r) = *-mono-≤ h (productMono r)

-- A positive quotient of the actual endpoint cannot fit a smaller cap.
positiveQuotientLower : (m q : Nat) → m ≤ m * suc q
positiveQuotientLower m q =
  subst (m ≤_) (sym (*-suc m q)) (m≤m+n m (m * q))

capacityContradiction : (m cap x q : Nat) →
  cap < m → x ≤ cap → x ≡ m * suc q → ⊥
capacityContradiction m cap x q lt upper eq =
  <⇒≱ lt (≤-trans
    (subst (m ≤_) (sym eq) (positiveQuotientLower m q)) upper)

-- A sorted minimum support product lower bound and a retained actual
-- divisor product witness exclude an entire high-order occurrence.
supportExcluded : ∀ {minimum actual} →
  AlignedLE minimum actual →
  (cap x q : Nat) → cap < product minimum →
  x ≤ cap → x ≡ product actual * suc q → ⊥
supportExcluded {minimum} {actual} align cap x q lt upper eq =
  <⇒≱ lt (≤-trans (productMono align)
    (≤-trans
      (subst (product actual ≤_) (sym eq)
        (positiveQuotientLower (product actual) q)) upper))
