module DASHI.Mathematics.Complexity.PNPSelectiveSupportIntervalExact where

open import Agda.Builtin.Nat using (Nat; zero; _+_)
open import Agda.Builtin.Equality using (_≡_)
open import Data.Nat.Base using (_≤_; z≤n)
open import Data.Nat.Properties using (+-mono-≤)
open import Relation.Binary.PropositionalEquality using (subst)

record Interval (mass : Nat) : Set where
  constructor interval
  field
    lower upper : Nat
    lower-sound : lower ≤ mass
    upper-sound : mass ≤ upper
open Interval public

unresolved : ∀ {mass capacity} → mass ≤ capacity → Interval mass
unresolved {capacity = capacity} p = interval zero capacity z≤n p

exact : (mass : Nat) → mass ≤ mass → Interval mass
exact mass p = interval mass mass p p

-- Disjoint original incidences remain additive even for a shared target.
merge : ∀ {a b} → Interval a → Interval b → Interval (a + b)
merge x y = interval (lower x + lower y) (upper x + upper y)
  (+-mono-≤ (lower-sound x) (lower-sound y))
  (+-mono-≤ (upper-sound x) (upper-sound y))

transport : ∀ {a b} → a ≡ b → Interval a → Interval b
transport p = subst Interval p

record SignedInterval (positive negative : Nat) : Set where
  constructor signed
  field
    positive-bound : Interval positive
    negative-bound : Interval negative
open SignedInterval public

mergeSigned : ∀ {a b c d} → SignedInterval a b → SignedInterval c d →
  SignedInterval (a + c) (b + d)
mergeSigned x y = signed (merge (positive-bound x) (positive-bound y))
  (merge (negative-bound x) (negative-bound y))
