module DASHI.Foundations.Paper9SPVNTTCRTExact where

-- Classical convolution / Chinese remainder theorem. Reuse the
-- coprimeProductDivides owner, not a cardinality-only residue chart.
-- This is the integer reconstruction boundary of the NTT backend.
-- Transform correctness and physical SPIR-V acceptance remain separate.

open import DASHI.Core.Prelude
open import Data.Nat.DivMod using (_%_; ≡[o]%⇒≲%[o])
open import Data.Nat.Divisibility using (_∣_; divides)
open import Data.Nat.Coprimality using (Coprime; gcd≡1⇒coprime)
import DASHI.Arithmetic.CoprimeLayer as CP

p0 p1 : Nat
p0 = 998244353
p1 = 1004535809

primeLaneCoprime : Coprime p0 p1
primeLaneCoprime = gcd≡1⇒coprime refl

boundedMultipleZero : ∀ m x → x < m → m ∣ x → x ≡ zero
boundedMultipleZero m x below (divides zero eq) = eq
boundedMultipleZero m x below (divides (suc k) eq) =
  ⊥-elim (<-irrefl refl (≤-<-trans
    (subst (m ≤_) (sym eq) (m≤m+n m (k * m))) below))

-- Exact common positive difference, not an assumption of residue
-- independence. Divisibility by the product is the existing CRT weld.
orderedUnique : ∀ p q x y → Coprime (suc p) (suc q) →
  x ≤ y → y < suc p * suc q →
  x % suc p ≡ y % suc p → x % suc q ≡ y % suc q → x ≡ y
orderedUnique p q x y cop xy below e₀ e₁
  with ≡[o]%⇒≲%[o] {o = suc p} e₀ xy
     | ≡[o]%⇒≲%[o] {o = suc q} e₁ xy
... | k , eq₀ | l , eq₁ =
  sym (trans eq₀ (trans (cong (x +_) gapZero) (+-identityʳ x)))
  where
  gap : Nat
  gap = k * suc p

  gapEq : gap ≡ l * suc q
  gapEq = +-cancelˡ-≡ x (trans (sym eq₀) eq₁)

  gapBelow : gap < suc p * suc q
  gapBelow = ≤-<-trans
    (subst (gap ≤_) (trans (+-comm gap x) (sym eq₀))
      (m≤m+n gap x)) below

  gapZero : gap ≡ zero
  gapZero = boundedMultipleZero (suc p * suc q) gap gapBelow
    (CP.coprimeProductDivides (suc p) (suc q) gap cop
      (divides k refl) (divides l gapEq))

crtUnique : ∀ p q x y → Coprime (suc p) (suc q) →
  x < suc p * suc q → y < suc p * suc q →
  x % suc p ≡ y % suc p → x % suc q ≡ y % suc q → x ≡ y
crtUnique p q x y cop bx by e₀ e₁ with ≤-total x y
... | inj₁ le = orderedUnique p q x y cop le by e₀ e₁
... | inj₂ le = sym (orderedUnique p q y x cop le bx (sym e₀) (sym e₁))

coefficientUnique : ∀ x y → x < p0 * p1 → y < p0 * p1 →
  x % p0 ≡ y % p0 → x % p1 ≡ y % p1 → x ≡ y
coefficientUnique x y = crtUnique 998244352 1004535808 x y primeLaneCoprime

-- Product coefficient counts are literal selected pairs, not a
-- transform-based estimate. A caller supplies the actual overlap bound.
data BoundedPairs (d : Nat) : List (Nat × Nat) → Set where
  none : BoundedPairs d []
  cons : ∀ {a b xs} → a ≤ d → b ≤ d → BoundedPairs d xs →
    BoundedPairs d ((a , b) ∷ xs)

count : ∀ {A : Set} → List A → Nat
count [] = zero
count (_ ∷ xs) = suc (count xs)

coefficient : List (Nat × Nat) → Nat
coefficient [] = zero
coefficient ((a , b) ∷ xs) = a * b + coefficient xs

coefficientBound : ∀ {d xs} → BoundedPairs d xs →
  coefficient xs ≤ count xs * (d * d)
coefficientBound none = z≤n
coefficientBound (cons a b rest) =
  +-mono-≤ (*-mono-≤ a b) (coefficientBound rest)

overlapBound : ∀ {d xs n} → BoundedPairs d xs → count xs ≤ n →
  coefficient xs ≤ n * (d * d)
overlapBound {d} proof overlap =
  ≤-trans (coefficientBound proof) (*-monoˡ-≤ (d * d) overlap)

-- Exact bounded reconstruction once the actual transform residues
-- and concrete coefficient overlap witnesses have been paid.
reconstructExact : ∀ {xs n} (digits : BoundedPairs 65535 xs) →
  count xs ≤ n → n * (65535 * 65535) < p0 * p1 →
  (candidate : Nat) → candidate < p0 * p1 →
  candidate % p0 ≡ coefficient xs % p0 →
  candidate % p1 ≡ coefficient xs % p1 → candidate ≡ coefficient xs
reconstructExact digits overlap limit candidate bound e₀ e₁ =
  coefficientUnique candidate (coefficient _)
    bound (≤-<-trans (overlapBound digits overlap) limit) e₀ e₁
