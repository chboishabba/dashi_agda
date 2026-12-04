module DASHI.Topology.TetrationalContextFutureLanguageExact where

-- Source: original finite TransformContextCode / TetrationalGateField.
-- A level is an indexed ternary field over the preceding context
-- address space, not a depth-n word. Query only the requested address;
-- no enumeration of the tower and no function extensionality.
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import Ontology.DNA.FixedPointTernaryAndTetration as T
import DASHI.Algebra.Trit as Trit
import DASHI.Topology.TetrationalGateField as Gate
import DASHI.Core.TypedDependencyCore as D
import DASHI.Core.AdmissibleReachability as R
import DASHI.Core.FutureObservationLanguageQuotientExact as F

Address : Nat → Set
Address h = T.TransformContextCode 3 h

Field : Nat → Set
Field h = Address h → Trit.Trit

record CursorState (h : Nat) : Set where
  constructor cursor
  field
    table : Field h
    address : Address h
open CursorState

read : ∀ {h} → CursorState h → Trit.Trit
read s = table s (address s)

select : ∀ {h} → CursorState h → Address h → CursorState h
select (cursor t a) b = cursor t b

system : (h : Nat) → D.DependentActionSystem (CursorState h) (Address h)
system h = record
  { Precondition = λ _ _ → ⊤
  ; Postcondition = λ s a t → select s a ≡ t
  ; actionLabel = λ _ → "read original tetration-context address"
  }

admit : ∀ {h} (s : CursorState h) (a : Address h) →
  D.AdmissibleAction (system h) s a
admit s a = record
  { precondition = tt ; after = select s a ; postcondition = refl
  ; dependencyReceipt = "same field, selected original address" }

run : ∀ {h} → List (Address h) → CursorState h → CursorState h
run [] s = s
run (a ∷ xs) s = run xs (select s a)

runProof : ∀ {h} (xs : List (Address h)) (s : CursorState h) →
  R.Executes (system h) xs s (run xs s)
runProof [] s = R.executesNil
runProof (a ∷ xs) s = R.executesCons (admit s a) (runProof xs (select s a))

runUnique : ∀ {h} {xs : List (Address h)} {s t : CursorState h} →
  R.Executes (system h) xs s t → run xs s ≡ t
runUnique R.executesNil = refl
runUnique (R.executesCons {actions = xs} a rest) =
  trans (cong (run xs) (D.postcondition a)) (runUnique rest)

Pointwise : ∀ {h} → CursorState h → CursorState h → Set
Pointwise {h} s t = (a : Address h) → table s a ≡ table t a

runSame : ∀ {h} (xs : List (Address h)) (s t : CursorState h) →
  read s ≡ read t → Pointwise s t → read (run xs s) ≡ read (run xs t)
runSame [] s t now same = now
runSame (a ∷ xs) s t now same = runSame xs (select s a) (select t a) (same a) same

futureFromPointwise : ∀ {h} (s t : CursorState h) →
  read s ≡ read t → Pointwise s t →
  F.FutureObservationEquivalent (system h) read s t
futureFromPointwise s t now same = F.futureObservationEquivalent λ xs answer →
  F.logicalIff
    (λ { (F.futureObservation u exec obs) →
      F.futureObservation (run xs t) (runProof xs t)
        (trans (sym (runSame xs s t now same))
          (trans (cong read (runUnique exec)) obs)) })
    (λ { (F.futureObservation u exec obs) →
      F.futureObservation (run xs s) (runProof xs s)
        (trans (runSame xs s t now same)
          (trans (cong read (runUnique exec)) obs)) })

-- Reverse: query each original address directly. Future equivalence
-- cannot discard ANY field value that the read language can distinguish.
futureDeterminesField : ∀ {h} (s t : CursorState h) →
  F.FutureObservationEquivalent (system h) read s t → Pointwise s t
futureDeterminesField s t eq a with
  F.forward (F.sameFutureLanguage eq (a ∷ []) (table s a))
    (F.futureObservation (select s a) (runProof (a ∷ []) s) refl)
... | F.futureObservation u exec obs =
  sym (trans (cong read (runUnique exec)) obs)

futureDeterminesPresent : ∀ {h} (s t : CursorState h) →
  F.FutureObservationEquivalent (system h) read s t → read s ≡ read t
futureDeterminesPresent s t eq with
  F.forward (F.sameFutureLanguage eq [] (read s))
    (F.futureObservation s R.executesNil refl)
... | F.futureObservation u exec obs = sym (trans (cong read (runUnique exec)) obs)
