module DASHI.Mathematics.Complexity.PNPOptimalOwnerVerifiedChoiceExact where

-- Local cut uncrossing and verified candidate choice on the original
-- indexed SAT source. These are finite receivers, not a universal
-- time-to-width theorem or a physical universal-machine simulation.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_≤_; z≤n)
open import Data.Nat.Properties using (≤-refl)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Product using (Σ; _,_)
import DASHI.Mathematics.Complexity.BooleanFormulaSATSelfReductionExact as SAT

andB : Bool → Bool → Bool
andB false y = false
andB true y = y

orB : Bool → Bool → Bool
orB false y = y
orB true y = true

edgeCut : Bool → Bool → Nat
edgeCut false false = 0
edgeCut true true = 0
edgeCut false true = 1
edgeCut true false = 1

-- Intersection and union never increase the sum of two cut costs.
edgeUncross : ∀ a b c d →
  edgeCut (andB a c) (andB b d) +
  edgeCut (orB a c) (orB b d) ≤ edgeCut a b + edgeCut c d
edgeUncross false false false false = ≤-refl
edgeUncross false false false true = ≤-refl
edgeUncross false false true false = ≤-refl
edgeUncross false false true true = ≤-refl
edgeUncross false true false false = ≤-refl
edgeUncross false true false true = ≤-refl
edgeUncross false true true false = z≤n
edgeUncross false true true true = ≤-refl
edgeUncross true false false false = ≤-refl
edgeUncross true false false true = z≤n
edgeUncross true false true false = ≤-refl
edgeUncross true false true true = ≤-refl
edgeUncross true true false false = ≤-refl
edgeUncross true true false true = ≤-refl
edgeUncross true true true false = ≤-refl
edgeUncross true true true true = ≤-refl

select : ∀ {n} → SAT.BooleanFormula n →
  List (Maybe (SAT.Assignment n)) → Maybe (SAT.Assignment n)
select f [] = nothing
select f (nothing ∷ xs) = select f xs
select f (just x ∷ xs) with SAT.evaluate f x
... | true = just x
... | false = select f xs

data VerifiedIn {n : Nat} (f : SAT.BooleanFormula n) :
  List (Maybe (SAT.Assignment n)) → Set where
  first : ∀ {x xs} → SAT.evaluate f x ≡ true →
    VerifiedIn f (just x ∷ xs)
  later : ∀ {r xs} → VerifiedIn f xs → VerifiedIn f (r ∷ xs)

-- If a bounded candidate has a verified witness, the selected prefix
-- has some witness. No completeness of the candidate list is assumed.
covers : ∀ {n} (f : SAT.BooleanFormula n) {xs} →
  VerifiedIn f xs → Σ (SAT.Assignment n) (λ x → select f xs ≡ just x)
covers f (first {x = x} h) rewrite h = x , refl
covers f (later {r = nothing} h) = covers f h
covers f (later {r = just x} h) with SAT.evaluate f x
... | true = x , refl
... | false = covers f h
