{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.YMClayThinHolonomyCharacterPairingExact where

-- Finite combinatorial owner of the uniform SU2 character estimate:
-- adjacent eigenphases are paired, leaving at most one phase.
-- The analytic trigonometric and Haar/Peter-Weyl bounds are not
-- asserted by this module; see the native thin-holonomy proof note.

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong)

record Paired (A : Set) : Set where
  constructor paired
  field
    pairs : List (Σ A (λ _ → A))
    leftover : Maybe A

open Paired public

pairAdjacent : ∀ {A : Set} → List A → Paired A
pairAdjacent [] = paired [] nothing
pairAdjacent (a ∷ []) = paired [] (just a)
pairAdjacent (a ∷ b ∷ xs) with pairAdjacent xs
... | paired ps rem = paired ((a , b) ∷ ps) rem

flattenPairs :
  ∀ {A : Set} → List (Σ A (λ _ → A)) → Maybe A → List A
flattenPairs [] nothing = []
flattenPairs [] (just a) = a ∷ []
flattenPairs ((a , b) ∷ ps) rem = a ∷ b ∷ flattenPairs ps rem

reconstruct : ∀ {A : Set} → Paired A → List A
reconstruct (paired ps rem) = flattenPairs ps rem

pairAdjacentRoundtrip :
  ∀ {A : Set} (xs : List A) → reconstruct (pairAdjacent xs) ≡ xs
pairAdjacentRoundtrip [] = refl
pairAdjacentRoundtrip (a ∷ []) = refl
pairAdjacentRoundtrip (a ∷ b ∷ xs)
  with pairAdjacent xs | pairAdjacentRoundtrip xs
... | paired ps rem | eq = cong (λ zs → a ∷ b ∷ zs) eq
