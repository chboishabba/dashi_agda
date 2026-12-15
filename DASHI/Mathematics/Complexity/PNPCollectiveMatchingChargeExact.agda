{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPCollectiveMatchingChargeExact where

open import DASHI.Core.Prelude using
  (Bool; true; false; Nat; _+_; _≤_; z≤n; s≤s; _≡_; refl)

-- Original matched conflict blocks have capacity one. The executable
-- owner supplies actual incidence conflicts and complete branch coverage.
-- This module proves the local Boolean capacity and overlap correction,
-- not discovery of a matching, a global polynomial bound or Shtuka identity.

both : Bool → Bool → Bool
both false b = false
both true b = b

either : Bool → Bool → Bool
either false b = b
either true b = true

notB : Bool → Bool
notB false = true
notB true = false

bit : Bool → Nat
bit false = 0
bit true = 1

loss : Bool → Bool → Bool
loss = both

joint : Bool → Bool → Bool → Bool → Bool
joint a b c d = both (either a c) (either b d)

shared : Bool → Bool → Bool → Bool → Bool
shared a b c d = both (loss a b) (loss c d)

newly : Bool → Bool → Bool → Bool → Bool
newly a b c d =
  both (joint a b c d) (both (notB (loss a b)) (notB (loss c d)))

-- Joint loss + duplicate charge = separate losses + new collective loss.
-- All entries are the same two original endpoints under two admissions.
pairBalance : (a b c d : Bool) →
  bit (joint a b c d) + bit (shared a b c d) ≡
  (bit (loss a b) + bit (loss c d)) + bit (newly a b c d)
pairBalance false false false false = refl
pairBalance false false false true = refl
pairBalance false false true false = refl
pairBalance false false true true = refl
pairBalance false true false false = refl
pairBalance false true false true = refl
pairBalance false true true false = refl
pairBalance false true true true = refl
pairBalance true false false false = refl
pairBalance true false false true = refl
pairBalance true false true false = refl
pairBalance true false true true = refl
pairBalance true true false false = refl
pairBalance true true false true = refl
pairBalance true true true false = refl
pairBalance true true true true = refl

-- A certified conflict pair can select zero or one surviving endpoint.
-- True means blocked by the common exterior payment.
data AvailablePair : Bool → Bool → Nat → Set where
  none : ∀ {a b} → AvailablePair a b 0
  first : ∀ {b} → AvailablePair false b 1
  second : ∀ {a} → AvailablePair a false 1

pairCapacity : ∀ {a b n} → AvailablePair a b n →
  n ≤ bit (notB (both a b))
pairCapacity none = z≤n
pairCapacity first = s≤s z≤n
pairCapacity (second {a = false}) = s≤s z≤n
pairCapacity (second {a = true}) = s≤s z≤n
