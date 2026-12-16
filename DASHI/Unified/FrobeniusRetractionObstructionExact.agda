{-# OPTIONS --safe #-}
module DASHI.Unified.FrobeniusRetractionObstructionExact where

-- Classical Frobenius on ramified cyclotomic reductions.
-- See Portfolio89: A_m = F3[t]/(t^e), i(t)=t'^3.
-- This proof consumes a witness of a fine Frobenius root and absence
-- of a coarse Frobenius root. It does not construct those rings.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Empty using (⊥)

private
  cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
  cong f refl = refl

  sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

-- The no-retraction conclusion needs only actual pointwise witnesses.
noEquivariantRetraction :
  {A B : Set} (i : A → B) (FA : A → A) (FB : B → B) →
  (a : A) (b : B) →
  FB b ≡ i a →
  ((x : A) → FA x ≡ a → ⊥) →
  (r : B → A) →
  ((x : A) → r (i x) ≡ x) →
  ((y : B) → r (FB y) ≡ FA (r y)) →
  ⊥
noEquivariantRetraction i FA FB a b root missing r retract commute =
  missing (r b)
    (trans (sym (commute b))
      (trans (cong r root) (retract a)))
