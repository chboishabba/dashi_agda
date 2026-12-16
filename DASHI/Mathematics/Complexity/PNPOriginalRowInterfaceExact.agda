{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPOriginalRowInterfaceExact where

open import DASHI.Core.Prelude using
  (Bool; true; false; _⊎_; inj₁; inj₂; _≡_; refl; sym; subst)

-- DASHI / Johl Brown, ChatGPT-assisted. Exact original row payment
-- interface. Classical frontier dynamic programming; no uniform width
-- theorem. Columns are assigned to their earliest original row by the
-- executable owner. Boolean payments are admitted only after original
-- disjointness has been checked inside each region.

data One : Bool → Bool → Set where
  paidLeft : One true false
  paidRight : One false true

Payment : Set → Set
Payment R = R → Bool

-- Original rows partition into the retired region P and the future Q.
-- Exact-one is a pointwise original integer row equation for internally
-- disjoint histories: exactly one side pays, never neither or both.
Cover : {P Q : Set} → Payment (P ⊎ Q) → Payment (P ⊎ Q) → Set
Cover {P} {Q} a b = (r : P ⊎ Q) → One (a r) (b r)

sameInterface : {P Q : Set}
  (old new suffix : Payment (P ⊎ Q)) →
  ((r : P) → new (inj₁ r) ≡ true) →
  ((r : P) → old (inj₁ r) ≡ true) →
  ((r : Q) → old (inj₂ r) ≡ new (inj₂ r)) →
  Cover old suffix → Cover new suffix
sameInterface old new suffix newPast oldPast equal cover (inj₁ r) =
  subst (λ b → One b (suffix (inj₁ r)))
    (sym (newPast r))
    (subst (λ b → One b (suffix (inj₁ r))) (oldPast r) (cover (inj₁ r)))
sameInterface old new suffix newPast oldPast equal cover (inj₂ r) =
  subst (λ b → One b (suffix (inj₂ r))) (equal r) (cover (inj₂ r))

-- Direct constructive meet: a backward region supplies the complement
-- of the same future payment mask and has no payment in the past.
meet : {P Q : Set} (forward backward : Payment (P ⊎ Q)) →
  ((r : P) → forward (inj₁ r) ≡ true) →
  ((r : P) → backward (inj₁ r) ≡ false) →
  ((r : Q) → One (forward (inj₂ r)) (backward (inj₂ r))) →
  Cover forward backward
meet forward backward fp bp agree (inj₁ r)
  rewrite fp r | bp r = paidLeft
meet forward backward fp bp agree (inj₂ r) = agree r

-- One local transition of the exact receiver. If a row is already paid,
-- the current group selects no further payer; otherwise exactly one
-- additional payer is necessary. No third state is admitted.
step : {a b : Bool} → One a b → (b ≡ false) ⊎ (b ≡ true)
step paidLeft = inj₁ refl
step paidRight = inj₂ refl
