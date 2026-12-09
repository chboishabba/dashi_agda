module DASHI.Governance.AgnotologyFiniteLanguageStrictWitnessExact where

open import DASHI.Core.Prelude
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
import DASHI.Core.TypedDependencyCore as T
import DASHI.Core.FutureObservationLanguageQuotientExact as Future
import DASHI.Governance.AgnotologyFiniteFutureSubsetExact as Subset
import DASHI.Governance.AgnotologyFaceSuccessorMatchingExact as Matching

-- Standard finite branching/trace distinction, synthetic DASHI regression.
-- Reuse the concurrent native finite receiver, rather than duplicate its
-- list membership, determinization or trace proofs.

data State : Set where x y p q r t : State
data Action : Set where a b c : Action

stateEq : (u v : State) → Dec (u ≡ v)
stateEq x x = yes refl
stateEq x y = no (λ ())
stateEq x p = no (λ ())
stateEq x q = no (λ ())
stateEq x r = no (λ ())
stateEq x t = no (λ ())
stateEq y x = no (λ ())
stateEq y y = yes refl
stateEq y p = no (λ ())
stateEq y q = no (λ ())
stateEq y r = no (λ ())
stateEq y t = no (λ ())
stateEq p x = no (λ ())
stateEq p y = no (λ ())
stateEq p p = yes refl
stateEq p q = no (λ ())
stateEq p r = no (λ ())
stateEq p t = no (λ ())
stateEq q x = no (λ ())
stateEq q y = no (λ ())
stateEq q p = no (λ ())
stateEq q q = yes refl
stateEq q r = no (λ ())
stateEq q t = no (λ ())
stateEq r x = no (λ ())
stateEq r y = no (λ ())
stateEq r p = no (λ ())
stateEq r q = no (λ ())
stateEq r r = yes refl
stateEq r t = no (λ ())
stateEq t x = no (λ ())
stateEq t y = no (λ ())
stateEq t p = no (λ ())
stateEq t q = no (λ ())
stateEq t r = no (λ ())
stateEq t t = yes refl

in? : (v : State) (xs : List State) → Dec (v ∈ xs)
in? v [] = no (λ ())
in? v (u ∷ us) with stateEq v u
... | yes eq = yes (here eq)
... | no neq with in? v us
...   | yes m = yes (there m)
...   | no absent = no λ { (here eq) → neq eq ; (there m) → absent m }

universe : List State
universe = x ∷ y ∷ p ∷ q ∷ r ∷ t ∷ []

covers : (s : State) → s ∈ universe
covers x = here refl
covers y = there (here refl)
covers p = there (there (here refl))
covers q = there (there (there (here refl)))
covers r = there (there (there (there (here refl))))
covers t = there (there (there (there (there (here refl)))))

rows : State → Action → List State
rows x a = p ∷ q ∷ []
rows y a = r ∷ []
rows p b = t ∷ []
rows q c = t ∷ []
rows r b = t ∷ []
rows r c = t ∷ []
rows _ _ = []

label : Action → String
label a = "a"
label b = "b"
label c = "c"

system : T.DependentActionSystem State Action
system = record
  { Precondition = λ _ _ → ⊤
  ; Postcondition = λ before act after → after ∈ rows before act
  ; actionLabel = label
  }

move : (u : State) (act : Action) (v : State) →
  v ∈ rows u act → T.AdmissibleAction system u act
move u act v m = record
  { precondition = tt ; after = v ; postcondition = m
  ; dependencyReceipt = "exact synthetic finite row" }

edge? : (u : State) (act : Action) (v : State) →
  Dec (Σ (T.AdmissibleAction system u act) (λ receipt → T.after receipt ≡ v))
edge? u act v with in? v (rows u act)
... | yes m = yes (move u act v m , refl)
... | no absent = no λ { (receipt , eq) →
  absent (subst (λ s → s ∈ rows u act) eq (T.postcondition receipt)) }

query : State → ⊤
query _ = tt

module R = Subset.Finite system query universe covers edge?

data Related : List State → List State → Set where
  diagonal : (xs : List State) → Related xs xs
  roots : Related (x ∷ []) (y ∷ [])
  branches : Related (p ∷ q ∷ []) (r ∷ [])

sameOut : ∀ {l r} → Related l r → (value : ⊤) →
  Future.LogicalIff (R.Output l value) (R.Output r value)
sameOut (diagonal xs) value = Future.logicalIff (λ w → w) (λ w → w)
sameOut roots tt = Future.logicalIff
  (λ _ → y , (here refl , refl)) (λ _ → x , (here refl , refl))
sameOut branches tt = Future.logicalIff
  (λ _ → r , (here refl , refl)) (λ _ → p , (here refl , refl))

closed : ∀ {l r} → Related l r → (act : Action) →
  Related (R.advance l act) (R.advance r act)
closed (diagonal xs) act = diagonal (R.advance xs act)
closed roots a = branches
closed roots b = diagonal []
closed roots c = diagonal []
closed branches a = diagonal []
closed branches b = diagonal (t ∷ [])
closed branches c = diagonal (t ∷ [])

module Certified = R.Closed Related sameOut closed

sameFuture : Future.FutureObservationEquivalent system query x y
sameFuture = Certified.certificate roots

singletonIn : ∀ {v w : State} → v ∈ (w ∷ []) → v ≡ w
singletonIn (here eq) = eq
singletonIn (there ())

-- Yet every observation-code successor-matching contract must separate
-- x and y. Match x-a-p against y-a-r; then r-c-t has no matching p-c move.
notSuccessorMatching : ∀ {Code : Set} (code : State → Code) →
  Matching.Matching.StepMatching system query code →
  code x ≡ code y → ⊥
notSuccessorMatching code matching same
  with matching same (move x a p (here refl))
... | other , nextSame
  with matching (sym (trans nextSame (cong code (singletonIn (T.postcondition other)))))
    (move r c t (here refl))
... | impossible , _ with T.postcondition impossible
... | ()
