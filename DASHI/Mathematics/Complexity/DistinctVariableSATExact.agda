module DASHI.Mathematics.Complexity.DistinctVariableSATExact where

-- Reuse the original Cook occurrence evaluator and finite observation
-- search; contract duplicate labels before branching.
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product using (Σ; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (trans)
import Data.Nat.Properties as N
import DASHI.Mathematics.Complexity.CookLevinCircuitGCTBoundary as C
open import DASHI.Mathematics.Complexity.Karp21CookFiniteOccurrenceWitnessExact as O
  using (_∈_; here; there)
import DASHI.Mathematics.Complexity.FiniteUniqueGamesSATExact as U

member : (x : Nat) (xs : List Nat) → Dec (x ∈ xs)
member x [] = no (λ ())
member x (y ∷ ys) with N._≟_ x y
... | yes refl = yes here
... | no neq with member x ys
...   | yes p = yes (there p)
...   | no absent = no λ { here → neq refl ; (there p) → absent p }

insert : Nat → List Nat → List Nat
insert x xs with member x xs
... | yes p = xs
... | no p = x ∷ xs

insertOwn : ∀ x xs → x ∈ insert x xs
insertOwn x xs with member x xs
... | yes p = p
... | no p = here

insertRetains : ∀ x y xs → y ∈ xs → y ∈ insert x xs
insertRetains x y xs p with member x xs
... | yes q = p
... | no q = there p

distinct : List Nat → List Nat
distinct [] = []
distinct (x ∷ xs) = insert x (distinct xs)

retains : ∀ xs x → x ∈ xs → x ∈ distinct xs
retains [] x ()
retains (x ∷ xs) .x here = insertOwn x (distinct xs)
retains (y ∷ xs) x (there p) =
  insertRetains y x (distinct xs) (retains xs x p)

data NoDuplicate : List Nat → Set where
  empty : NoDuplicate []
  extend : ∀ {x xs} → (x ∈ xs → ⊥) →
    NoDuplicate xs → NoDuplicate (x ∷ xs)

insertUnique : ∀ x xs → NoDuplicate xs → NoDuplicate (insert x xs)
insertUnique x xs p with member x xs
... | yes q = p
... | no q = extend q p

distinctUnique : ∀ xs → NoDuplicate (distinct xs)
distinctUnique [] = empty
distinctUnique (x ∷ xs) = insertUnique x (distinct xs) (distinctUnique xs)

support : C.BooleanFormula → List Nat
support f = distinct (O.formulaVariables f)

variableCount : C.BooleanFormula → Nat
variableCount f = length (support f)

projectedAgreement : ∀ f a →
  C.evaluate f (O.recoverAssignment (O.projectObservations (support f) a))
  ≡ C.evaluate f a
projectedAgreement f a =
  O.evaluateAgreesOnOccurrences f
    (O.recoverAssignment (O.projectObservations (support f) a)) a
    (λ i appears → O.firstLabelOfProjectedMember (support f) a i
      (retains (O.formulaVariables f) i (O.appearsInVariableList appears)))

decide : C.BooleanFormula → Bool
decide f = U.searchOccurrences (support f)
  (λ xs → C.evaluate f (O.recoverAssignment xs))

decideSound : ∀ f → decide f ≡ true → C.Satisfiable f
decideSound f p with U.occurrenceSound (support f)
  (λ xs → C.evaluate f (O.recoverAssignment xs)) p
... | xs , q = C.satisfyingAssignment (O.recoverAssignment xs) q

decideComplete : ∀ f → C.Satisfiable f → decide f ≡ true
decideComplete f (C.satisfyingAssignment a p) =
  U.projectedComplete (support f)
    (λ xs → C.evaluate f (O.recoverAssignment xs)) a
    (trans (projectedAgreement f a) p)

-- This is an exact distinct-label support and a finite search, not ETH.
-- In particular the full tree leaf count is not an actual machine clock.


-- Converse support membership: contraction never invents an address.
insertOrigin : ∀ x y xs → y ∈ insert x xs → (y ≡ x) ⊎ (y ∈ xs)
insertOrigin x y xs p with member x xs
... | yes q = inj₂ p
... | no q with p
...   | here = inj₁ refl
...   | there r = inj₂ r

origin : ∀ xs x → x ∈ distinct xs → x ∈ xs
origin [] x ()
origin (y ∷ ys) x p with insertOrigin y x (distinct ys) p
... | inj₁ refl = here
... | inj₂ q = there (origin ys x q)
