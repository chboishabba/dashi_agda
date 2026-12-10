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
