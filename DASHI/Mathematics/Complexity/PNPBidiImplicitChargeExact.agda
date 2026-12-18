{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBidiImplicitChargeExact where

open import DASHI.Core.Prelude using
  (List; []; _∷_; _⊎_; inj₁; inj₂; ⊥; ⊥-elim; _≡_; refl; trans)

-- The algebra is abstract: instantiate by the additive group Z/(2^k)
-- or by an additive row-charge chart. The finite original cover gives
-- the total-charge equality; there is no assertion of its acquisition.
record AdditiveZero (Q : Set) : Set where
  field
    zero : Q
    add : Q → Q → Q
    zeroLeft : (q : Q) → add zero q ≡ q
    decideZero : (q : Q) → (q ≡ zero) ⊎ (q ≡ zero → ⊥)

open AdditiveZero

replaceLeft : ∀ {Q : Set} (a : AdditiveZero Q) {p q : Q} →
  p ≡ zero a → add a p q ≡ q
replaceLeft a {q = q} refl = zeroLeft a q

sumCharge : ∀ {Col Q : Set} → AdditiveZero Q →
  (Col → Q) → List Col → Q
sumCharge a w [] = zero a
sumCharge a w (j ∷ js) = add a (w j) (sumCharge a w js)

data Some {Col : Set} (P : Col → Set) : List Col → Set where
  here : ∀ {j js} → P j → Some P (j ∷ js)
  there : ∀ {j js} → Some P js → Some P (j ∷ js)

nonzeroMember : ∀ {Col Q : Set} (a : AdditiveZero Q)
  (w : Col → Q) (js : List Col) →
  (sumCharge a w js ≡ zero a → ⊥) →
  Some (λ j → w j ≡ zero a → ⊥) js
nonzeroMember a w [] nz = ⊥-elim (nz refl)
nonzeroMember a w (j ∷ js) nz with decideZero a (w j)
... | inj₂ nonzero = here nonzero
... | inj₁ eq0 = there (nonzeroMember a w js
  (λ eq → nz (trans (replaceLeft a eq0) eq)))

-- Any complete original cover with nonzero total charge pays at least
-- one nonzero original column. A restricted bank on which all charges
-- vanish therefore cannot contain that cover.
chargeDemand : ∀ {Col Q : Set} (a : AdditiveZero Q)
  (w : Col → Q) (js : List Col) (target : Q) →
  target ≡ sumCharge a w js →
  (target ≡ zero a → ⊥) →
  Some (λ j → w j ≡ zero a → ⊥) js
chargeDemand a w js target balance nz =
  nonzeroMember a w js (λ eq → nz (trans balance eq))

allZero : ∀ {Col Q : Set} (a : AdditiveZero Q)
  (w : Col → Q) (js : List Col) →
  ((j : Col) → w j ≡ zero a) → sumCharge a w js ≡ zero a
allZero a w [] z = refl
allZero a w (j ∷ js) z =
  trans (replaceLeft a (z j)) (allZero a w js z)
