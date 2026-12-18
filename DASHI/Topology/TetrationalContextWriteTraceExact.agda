module DASHI.Topology.TetrationalContextWriteTraceExact where

-- Actual existing context-address carrier and read/cursor implementation.
-- Selected reversible write language; no enumeration of a tower level.
-- Reopening is pointwise, so no function extensionality axiom is needed.
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
import DASHI.Algebra.Trit as T
import DASHI.Topology.TetrationalContextFutureLanguageExact as Q
import DASHI.Core.TypedDependencyCore as D
import DASHI.Core.AdmissibleReachability as R
import DASHI.Core.FutureObservationLanguageQuotientExact as F

put : ∀ {h} → Q.Field h → Q.Address h → T.Trit → Q.Field h
put f a v b with a ≟ b
... | yes _ = v
... | no _ = f b

putAt : ∀ {h} (f : Q.Field h) (a : Q.Address h) (v : T.Trit) → put f a v a ≡ v
putAt f a v with a ≟ a
... | yes _ = refl
... | no neq with neq refl
...   | ()

-- Update and inverse agree at every address, without comparing functions
-- intensionally or having to enumerate the enormous context space.
undoPut : ∀ {h} (f : Q.Field h) (a : Q.Address h) (v : T.Trit)
  (b : Q.Address h) → put (put f a v) a (f a) b ≡ f b
undoPut f a v b with a ≟ b
... | yes eq = cong f eq
... | no _ = refl

data Action (h : Nat) : Set where
  query : Q.Address h → Action h
  write : Q.Address h → T.Trit → Action h

step : ∀ {h} → Q.CursorState h → Action h → Q.CursorState h
step s (query a) = Q.select s a
step (Q.cursor f p) (write a v) = Q.cursor (put f a v) a

record Receipt (h : Nat) : Set where
  constructor receipt
  field
    previousCursor : Q.Address h
    editedAddress : Q.Address h
    oldValue : T.Trit
open Receipt

save : ∀ {h} → Q.CursorState h → Action h → Receipt h
save s (query a) = receipt (Q.address s) a (Q.table s a)
save s (write a v) = receipt (Q.address s) a (Q.table s a)

reopen : ∀ {h} → Q.CursorState h → Receipt h → Q.CursorState h
reopen s r = Q.cursor (put (Q.table s) (editedAddress r) (oldValue r)) (previousCursor r)

reopenCursor : ∀ {h} (s : Q.CursorState h) (a : Action h) →
  Q.address (reopen (step s a) (save s a)) ≡ Q.address s
reopenCursor s (query a) = refl
reopenCursor (Q.cursor f p) (write a v) = refl

putSame : ∀ {h} (f : Q.Field h) (a b : Q.Address h) → put f a (f a) b ≡ f b
putSame f a b with a ≟ b
... | yes eq = cong f eq
... | no _ = refl

reopenField : ∀ {h} (s : Q.CursorState h) (a : Action h) →
  Q.Pointwise (reopen (step s a) (save s a)) s
reopenField (Q.cursor f p) (query a) b = putSame f a b
reopenField (Q.cursor f p) (write a v) b = undoPut f a v b

system : (h : Nat) → D.DependentActionSystem (Q.CursorState h) (Action h)
system h = record
  { Precondition = λ _ _ → ⊤
  ; Postcondition = λ s a t → step s a ≡ t
  ; actionLabel = λ _ → "selected context read or reversible write"
  }

admit : ∀ {h} (s : Q.CursorState h) (a : Action h) → D.AdmissibleAction (system h) s a
admit s a = record
  { precondition = tt ; after = step s a ; postcondition = refl
  ; dependencyReceipt = "same original tetrational address space" }

run : ∀ {h} → List (Action h) → Q.CursorState h → Q.CursorState h
run [] s = s
run (a ∷ as) s = run as (step s a)

runProof : ∀ {h} (as : List (Action h)) (s : Q.CursorState h) →
  R.Executes (system h) as s (run as s)
runProof [] s = R.executesNil
runProof (a ∷ as) s = R.executesCons (admit s a) (runProof as (step s a))

runUnique : ∀ {h} {as : List (Action h)} {s t : Q.CursorState h} →
  R.Executes (system h) as s t → run as s ≡ t
runUnique R.executesNil = refl
runUnique (R.executesCons {actions = as} a tail) =
  trans (cong (run as) (D.postcondition a)) (runUnique tail)

-- All histories keep a reversible journal (old cursor and overwritten trit).
journal : ∀ {h} → List (Action h) → Q.CursorState h → List (Receipt h)
journal [] s = []
journal (a ∷ as) s = save s a ∷ journal as (step s a)

rewind : ∀ {h} → List (Receipt h) → Q.CursorState h → Q.CursorState h
rewind [] s = s
rewind (r ∷ rs) s = reopen (rewind rs s) r

-- Congruence for update in the existing pointwise equality.
putCong : ∀ {h} {f g : Q.Field h} → ((a : Q.Address h) → f a ≡ g a) →
  (a : Q.Address h) (v : T.Trit) (b : Q.Address h) → put f a v b ≡ put g a v b
putCong same a v b with a ≟ b
... | yes _ = refl
... | no _ = same b

rewindField : ∀ {h} (as : List (Action h)) (s : Q.CursorState h) →
  Q.Pointwise (rewind (journal as s) (run as s)) s
rewindField [] s b = refl
rewindField (a ∷ as) s b =
  trans
    (putCong (rewindField as (step s a)) (editedAddress (save s a)) (oldValue (save s a)) b)
    (reopenField s a b)

rewindCursor : ∀ {h} (as : List (Action h)) (s : Q.CursorState h) →
  Q.address (rewind (journal as s) (run as s)) ≡ Q.address s
rewindCursor [] s = refl
rewindCursor (a ∷ as) s = reflCursor s a
  where
  reflCursor : ∀ {h} (s : Q.CursorState h) (a : Action h) →
    previousCursor (save s a) ≡ Q.address s
  reflCursor s (query a) = refl
  reflCursor s (write a v) = refl

stepSameField : ∀ {h} (s t : Q.CursorState h) (a : Action h) →
  Q.Pointwise s t → Q.Pointwise (step s a) (step t a)
stepSameField s t (query a) same = same
stepSameField (Q.cursor f p) (Q.cursor g q) (write a v) same = putCong same a v

stepSameRead : ∀ {h} (s t : Q.CursorState h) (a : Action h) →
  Q.Pointwise s t → Q.read (step s a) ≡ Q.read (step t a)
stepSameRead s t (query a) same = same a
stepSameRead (Q.cursor f p) (Q.cursor g q) (write a v) same = putCong same a v a

runSame : ∀ {h} (as : List (Action h)) (s t : Q.CursorState h) →
  Q.read s ≡ Q.read t → Q.Pointwise s t → Q.read (run as s) ≡ Q.read (run as t)
runSame [] s t now same = now
runSame (a ∷ as) s t now same =
  runSame as (step s a) (step t a) (stepSameRead s t a same) (stepSameField s t a same)

futureFromPointwise : ∀ {h} (s t : Q.CursorState h) →
  Q.read s ≡ Q.read t → Q.Pointwise s t →
  F.FutureObservationEquivalent (system h) Q.read s t
futureFromPointwise s t now same = F.futureObservationEquivalent λ as answer →
  F.logicalIff
    (λ { (F.futureObservation u exec obs) →
      F.futureObservation (run as t) (runProof as t)
        (trans (sym (runSame as s t now same)) (trans (cong Q.read (runUnique exec)) obs)) })
    (λ { (F.futureObservation u exec obs) →
      F.futureObservation (run as s) (runProof as s)
        (trans (runSame as s t now same) (trans (cong Q.read (runUnique exec)) obs)) })

futureDeterminesField : ∀ {h} (s t : Q.CursorState h) →
  F.FutureObservationEquivalent (system h) Q.read s t → Q.Pointwise s t
futureDeterminesField s t eq a with
  F.forward (F.sameFutureLanguage eq (query a ∷ []) (Q.table s a))
    (F.futureObservation (step s (query a)) (runProof (query a ∷ []) s) refl)
... | F.futureObservation u exec obs = sym (trans (cong Q.read (runUnique exec)) obs)

futureDeterminesPresent : ∀ {h} (s t : Q.CursorState h) →
  F.FutureObservationEquivalent (system h) Q.read s t → Q.read s ≡ Q.read t
futureDeterminesPresent s t eq with
  F.forward (F.sameFutureLanguage eq [] (Q.read s))
    (F.futureObservation s R.executesNil refl)
... | F.futureObservation u exec obs = sym (trans (cong Q.read (runUnique exec)) obs)
