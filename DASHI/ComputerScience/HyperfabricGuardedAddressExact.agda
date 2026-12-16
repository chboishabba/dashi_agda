{-# OPTIONS --safe #-}
module DASHI.ComputerScience.HyperfabricGuardedAddressExact where

-- Classical threshold selection and atomic guarded update.
-- Local proof for the existing typed CFG/FRACTRAN compiler; the actual
-- emitted stage/control table and prime-atlas correspondence remain separate.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Relation.Nullary using (yes; no)

-- Descending threshold scan with unconditional zero fallback.
select : Nat → Nat → Nat
select zero i = zero
select (suc n) i with suc n ≤? i
... | yes p = suc n
... | no p = select n i

selectExact : (n i : Nat) → i ≤ n → select n i ≡ i
selectExact zero zero z≤n = refl
selectExact (suc n) i bound with suc n ≤? i
... | yes p = ≤-antisym p bound
... | no p = selectExact n i (≤-pred (≰⇒> p))

dispatch : Nat → Nat → Maybe Nat
dispatch zero i = nothing
dispatch (suc n) i with suc n ≤? i
... | yes p = nothing
... | no p = just (select n i)

inBounds : (n i : Nat) → i < n → dispatch n i ≡ just i
inBounds zero i ()
inBounds (suc n) i bound with suc n ≤? i
... | yes p = ⊥-elim (<⇒≱ bound p)
... | no p = cong just (selectExact n i (≤-pred bound))

outOfBounds : (n i : Nat) → n ≤ i → dispatch n i ≡ nothing
outOfBounds zero i bound = refl
outOfBounds (suc n) i bound with suc n ≤? i
... | yes p = refl
... | no p = ⊥-elim (p bound)

-- A tested threshold consumes a valuation and restores it at the next
-- fresh control. The arithmetic equality is independent of the control tag.
restoreGuard : (threshold residual : Nat) →
  residual + threshold ≡ threshold + residual
restoreGuard threshold residual = +-comm residual threshold

module Atomic (S F : Set) where
  data Result : Set where
    success : S → Result
    fault : F → S → Result

  checked : (n limit : Nat) → F → S → (Nat → S → S) → Result
  checked n limit reason s update with limit ≤? n
  ... | yes p = fault reason s
  ... | no p = success (update n s)

  successExact : (n limit : Nat) (reason : F) (s : S)
    (update : Nat → S → S) → n < limit →
    checked n limit reason s update ≡ success (update n s)
  successExact n limit reason s update bound with limit ≤? n
  ... | yes p = ⊥-elim (<⇒≱ bound p)
  ... | no p = refl

  faultExact : (n limit : Nat) (reason : F) (s : S)
    (update : Nat → S → S) → limit ≤ n →
    checked n limit reason s update ≡ fault reason s
  faultExact n limit reason s update bound with limit ≤? n
  ... | yes p = refl
  ... | no p = ⊥-elim (p bound)

  indexed : (extent index : Nat) → F → S → (Nat → S → S) → Result
  indexed extent index reason s update with dispatch extent index
  ... | nothing = fault reason s
  ... | just i = success (update i s)

  indexedSuccess : (extent index : Nat) (reason : F) (s : S)
    (update : Nat → S → S) → index < extent →
    indexed extent index reason s update ≡ success (update index s)
  indexedSuccess extent index reason s update bound
    rewrite inBounds extent index bound = refl

  indexedFault : (extent index : Nat) (reason : F) (s : S)
    (update : Nat → S → S) → extent ≤ index →
    indexed extent index reason s update ≡ fault reason s
  indexedFault extent index reason s update bound
    rewrite outOfBounds extent index bound = refl


-- The emitter's guard fibre retains original (possibly nonconsecutive)
-- ordinals. Body rules between arms do not affect the source fibre.
-- The native GuardArm validator checks the exact sequence and effects.
module EmittedThresholds where
  Arm : Set
  Arm = Nat × Nat -- original ordinal, consumed threshold

  thresholds : List Arm → List Nat
  thresholds [] = []
  thresholds ((ordinal , n) ∷ rest) = n ∷ thresholds rest

  choose : List Arm → Nat → Maybe Arm
  choose [] i = nothing
  choose ((ordinal , n) ∷ rest) i with n ≤? i
  ... | yes _ = just (ordinal , n)
  ... | no _ = choose rest i

  descending : Nat → List Nat
  descending zero = zero ∷ []
  descending (suc n) = suc n ∷ descending n

  selectedThreshold : Maybe Arm → Maybe Nat
  selectedThreshold nothing = nothing
  selectedThreshold (just (ordinal , n)) = just n

  headEq : ∀ {a b : Nat} {xs ys : List Nat} →
    a ∷ xs ≡ b ∷ ys → a ≡ b
  headEq refl = refl

  tailEq : ∀ {a b : Nat} {xs ys : List Nat} →
    a ∷ xs ≡ b ∷ ys → xs ≡ ys
  tailEq refl = refl

  chooseExact : (n i : Nat) (arms : List Arm) →
    thresholds arms ≡ descending n →
    selectedThreshold (choose arms i) ≡ just (select n i)
  chooseExact zero i [] ()
  chooseExact (suc n) i [] ()
  chooseExact zero i ((ordinal , t) ∷ rest) eq
    rewrite headEq eq = refl
  chooseExact (suc n) i ((ordinal , t) ∷ rest) eq
    rewrite headEq eq with suc n ≤? i
  ... | yes _ = refl
  ... | no _ = chooseExact n i rest (tailEq eq)

  indexedExact : (n i : Nat) (arms : List Arm) →
    thresholds arms ≡ descending n → i ≤ n →
    selectedThreshold (choose arms i) ≡ just i
  indexedExact n i arms eq bound =
    trans (chooseExact n i arms eq) (cong just (selectExact n i bound))

  -- First fraction consumes n; the distinct intermediate rule restores
  -- it before any selected source action sees the index.
  restored : (n residual : Nat) →
    ((n + residual) ∸ n) + n ≡ n + residual
  restored n residual =
    m∸n+n≡m (m≤m+n n residual)
