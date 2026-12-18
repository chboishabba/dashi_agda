module DASHI.Mathematics.SudokuSpectralBoxReceiver where

open import DASHI.Core.Prelude

-- Translate each signed scalar coefficient a into a nonnegative width |a|
-- and a Boolean choice of its upper endpoint. A negative coefficient
-- reverses the orientation. The sum of lower endpoints is kept separately.
-- This is an exact receiver, not a convergence assumption.

data Term : Set where
  lower upper : Nat → Term

width : Term → Nat
width (lower n) = n
width (upper n) = n

offset : Term → Nat
offset (lower n) = 0
offset (upper n) = n

totalWidth : List Term → Nat
totalWidth [] = 0
totalWidth (t ∷ ts) = width t + totalWidth ts

totalOffset : List Term → Nat
totalOffset [] = 0
totalOffset (t ∷ ts) = offset t + totalOffset ts

termBound : (t : Term) → offset t ≤ width t
termBound (lower n) = z≤n
termBound (upper n) = ≤-refl

offsetBound : (ts : List Term) → totalOffset ts ≤ totalWidth ts
offsetBound [] = z≤n
offsetBound (t ∷ ts) = +-mono-≤ (termBound t) (offsetBound ts)

-- If the normalized target exceeds the width, no assignment is possible.
outsideUpper : (ts : List Term) (target : Nat) →
  totalWidth ts < target → totalOffset ts ≡ target → ⊥
outsideUpper ts target tooLarge equality =
  <⇒≱ tooLarge (subst (λ x → x ≤ totalWidth ts) equality (offsetBound ts))

-- Fix the selected coordinate at the lower or upper endpoint and test
-- the opposite endpoint independently. A target outside either translated
-- interval is incompatible with that endpoint.
upperEndpointExcluded : (n : Nat) (ts : List Term) (target : Nat) →
  n + totalWidth ts < target →
  totalOffset (upper n ∷ ts) ≡ target → ⊥
upperEndpointExcluded n ts target = outsideUpper (upper n ∷ ts) target

lowerEndpointExcluded : (n : Nat) (ts : List Term) (target : Nat) →
  totalWidth ts < target →
  totalOffset (lower n ∷ ts) ≡ target → ⊥
lowerEndpointExcluded n ts target tooLarge equality =
  outsideUpper ts target tooLarge equality

-- The concrete signed-integer weld must also transport the lower endpoint
-- (including negative normalized targets), original row weights and mask
-- incidence. No Agda kernel or native simulation acceptance is implied.
