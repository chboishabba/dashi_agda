module DASHI.Governance.AgnotologyFiniteFutureSubsetExact where

open import DASHI.Core.Prelude
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
import DASHI.Core.TypedDependencyCore as T
import DASHI.Core.AdmissibleReachability as Reach
import DASHI.Core.FutureObservationLanguageQuotientExact as F

-- Standard powerset determinisation (classical automata-theoretic prior art).
-- DASHI weld: exact list receiver over the existing proof-bearing admitted
-- transition and terminal-observation language. No asserted empirical gate.
-- The finite receiver MUST enumerate the actual admitted relation, not merely
-- a candidate successor list or an independently feasible local trace.

select : {W : Set} {P : W → Set} →
  ((w : W) → Dec (P w)) → List W → List W
select dec [] = []
select dec (w ∷ ws) with dec w
... | yes _ = w ∷ select dec ws
... | no _ = select dec ws

selectSound : {W : Set} {P : W → Set}
  (dec : (w : W) → Dec (P w)) (ws : List W) {w : W} →
  w ∈ select dec ws → P w
selectSound dec [] ()
selectSound dec (x ∷ xs) m with dec x
... | no _ = selectSound dec xs m
... | yes p with m
...   | here refl = p
...   | there n = selectSound dec xs n

selectComplete : {W : Set} {P : W → Set}
  (dec : (w : W) → Dec (P w)) (ws : List W) {w : W} →
  w ∈ ws → P w → w ∈ select dec ws
selectComplete dec [] ()
selectComplete dec (x ∷ xs) (here refl) p with dec x
... | yes _ = here refl
... | no refute = ⊥-elim (refute p)
selectComplete dec (x ∷ xs) (there m) p with dec x
... | yes _ = there (selectComplete dec xs m p)
... | no _ = selectComplete dec xs m p

module Finite {W Action Q : Set}
  (system : T.DependentActionSystem W Action)
  (query : W → Q)
  (universe : List W)
  (covers : (w : W) → w ∈ universe)
  (edge? : (s : W) (a : Action) (t : W) →
    Dec (Σ (T.AdmissibleAction system s a) (λ m → T.after m ≡ t)))
  where

  Edge : W → Action → W → Set
  Edge s a t = Σ (T.AdmissibleAction system s a) (λ m → T.after m ≡ t)

  HasPred : List W → Action → W → Set
  HasPred xs a t = Σ W (λ s → (s ∈ xs) × Edge s a t)

  pred? : (xs : List W) (a : Action) (t : W) → Dec (HasPred xs a t)
  pred? [] a t = no λ { (s , (() , e)) }
  pred? (x ∷ xs) a t with edge? x a t
  ... | yes e = yes (x , (here refl , e))
  ... | no refute with pred? xs a t
  ...   | yes (s , (m , e)) = yes (s , (there m , e))
  ...   | no none = no λ
    { (s , (here refl , e)) → refute e
    ; (s , (there m , e)) → none (s , (m , e)) }

  advance : List W → Action → List W
  advance xs a = select (pred? xs a) universe

  advanceSound : (xs : List W) (a : Action) {t : W} →
    t ∈ advance xs a → HasPred xs a t
  advanceSound xs a = selectSound (pred? xs a) universe

  advanceComplete : (xs : List W) (a : Action) {t : W} →
    HasPred xs a t → t ∈ advance xs a
  advanceComplete xs a {t} p =
    selectComplete (pred? xs a) universe (covers t) p

  run : List W → List Action → List W
  run xs [] = xs
  run xs (a ∷ as) = run (advance xs a) as

  runSound : (xs : List W) (as : List Action) {t : W} →
    t ∈ run xs as →
    Σ W (λ s → (s ∈ xs) × Reach.Executes system as s t)
  runSound xs [] {t} m = t , (m , Reach.executesNil)
  runSound xs (a ∷ as) {t} m
    with runSound (advance xs a) as m
  ... | u , (um , tail) with advanceSound xs a um
  ...   | s , (sm , (move , eq)) =
    s , (sm , Reach.executesCons move
      (subst (λ v → Reach.Executes system as v t) (sym eq) tail))

  runComplete : (xs : List W) {s t : W} {as : List Action} →
    s ∈ xs → Reach.Executes system as s t → t ∈ run xs as
  runComplete xs m Reach.executesNil = m
  runComplete xs {s = s} m (Reach.executesCons {action = a} move tail) =
    runComplete (advance xs a)
      (advanceComplete xs a (s , (m , (move , refl)))) tail

  Output : List W → Q → Set
  Output xs value = Σ W (λ t → (t ∈ xs) × (query t ≡ value))

  listLanguage : List W → List Action → Q → Set
  listLanguage xs as value = Output (run xs as) value

  toList : {s : W} {as : List Action} {value : Q} →
    F.FutureObservation system query s as value →
    listLanguage (s ∷ []) as value
  toList (F.futureObservation t execution observed) =
    t , (runComplete (_ ∷ []) (here refl) execution , observed)

  fromList : {s : W} {as : List Action} {value : Q} →
    listLanguage (s ∷ []) as value →
    F.FutureObservation system query s as value
  fromList {s} {as} (t , (m , observed))
    with runSound (s ∷ []) as m
  ... | u , (here refl , execution) = F.futureObservation t execution observed
  ... | u , (there () , execution)

  -- Independent positive certificate: a reachable relation of subset pairs,
  -- all of whose outputs agree and which is closed under EVERY action.
  -- This is on determinised subsets, not bisimulation of fine states.
  module Closed (Rel : List W → List W → Set)
    (out : {l r : List W} → Rel l r →
      (q : Q) → F.LogicalIff (Output l q) (Output r q))
    (step : {l r : List W} → Rel l r →
      (a : Action) → Rel (advance l a) (advance r a)) where

    traceOutputs : {l r : List W} → Rel l r →
      (as : List Action) (q : Q) →
      F.LogicalIff (listLanguage l as q) (listLanguage r as q)
    traceOutputs related [] q = out related q
    traceOutputs related (a ∷ as) q =
      traceOutputs (step related a) as q

    certificate : {s t : W} → Rel (s ∷ []) (t ∷ []) →
      F.FutureObservationEquivalent system query s t
    certificate related = F.futureObservationEquivalent λ as q →
      let exact = traceOutputs related as q in
      F.logicalIff
        (λ witness → fromList (F.forward exact (toList witness)))
        (λ witness → fromList (F.backward exact (toList witness)))
