module DASHI.ComputerScience.HyperfabricMacroPeelingExact where

-- Classical path summarization and bounded policy replay. Reuse original
-- reachability, robust peeling and the existing finite stabilization owner.
-- DASHI integration under Johl Brown's Chomsky/Kuroda direction; JMD source
-- attribution remains separate. No universal policy acquisition theorem.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Relation.Nullary using (Dec; yes; no)
open import DASHI.Biology.SpectralReachabilityComplexityExact using
  (ReachIn; reachZero; reachStep)
open import DASHI.Core.FutureObservationLanguageQuotientExact using
  (LogicalIff; logicalIff)
import DASHI.ComputerScience.HyperfabricBoundedMidpointReachabilityExact as B
import DASHI.ComputerScience.HyperfabricObservationPeelingExact as P
import DASHI.ComputerScience.HyperfabricContinuationDecisionExact as C

module Macro (S K : Set) (E F : S → S → Set)
  (G : S → Set) (key : S → K)
  (expand : ∀ {x y} → F x y → Σ Nat λ d → ReachIn E d x y) where

  module L = P.Peel S K F G key
  module T = C.Terminal S E G

  expandPath : ∀ {i x y} → ReachIn F i x y →
    Σ Nat λ d → ReachIn E d x y
  expandPath reachZero = zero , reachZero
  expandPath (reachStep e rest) with expand e | expandPath rest
  ... | d , p | j , r = (d + j) , B.appendReach p r

  positiveSound : (n : Nat) (x : S) → L.Layer n (key x) → T.Reaches x
  positiveSound n x l with L.layerSound n x l
  ... | i , (y , (r , g)) with expandPath r
  ...   | d , p = d , (y , (p , g))

  -- Negative region is checked on EVERY literal original edge, not merely
  -- the policy edges that happened to be explored by the macro producer.
  record Admission (n : Nat) : Set where
    field
      mark : K → Bool
      reflects : (k : K) → LogicalIff (mark k ≡ true) (L.Layer n k)
      goals : ∀ {x} → G x → mark (key x) ≡ true
      closed : ∀ {x y} →
        mark (key x) ≡ false → E x y → mark (key y) ≡ false
  open Admission public

  negativePath : ∀ {n i x y} (a : Admission n) →
    mark a (key x) ≡ false → ReachIn E i x y →
    mark a (key y) ≡ false
  negativePath a p reachZero = p
  negativePath a p (reachStep e r) = negativePath a (closed a p e) r

  accepts : ∀ {n} (a : Admission n) (x : S) →
    mark a (key x) ≡ true → T.Reaches x
  accepts {n = n} a x p =
    positiveSound n x (LogicalIff.forward (reflects a (key x)) p)

  rejects : ∀ {n x} (a : Admission n) →
    mark a (key x) ≡ false → T.Reaches x → ⊥
  rejects a p (d , (y , (r , g))) =
    T.falseNotTrue (trans (sym (negativePath a p r)) (goals a g))

  complete : ∀ {n} (a : Admission n) (x : S) →
    T.Reaches x → mark a (key x) ≡ true
  complete a x p with mark a (key x) in eq
  ... | true = refl
  ... | false = ⊥-elim (rejects a eq p)

  exact : ∀ {n} (a : Admission n) (x : S) →
    LogicalIff (mark a (key x) ≡ true) (T.Reaches x)
  exact a x = logicalIff (accepts a x) (complete a x)

-- A policy is a partial deterministic choice of a LITERAL original edge.
-- No assertion that the selected policy is complete for nondeterminism.
module Replay (S : Set) (E : S → S → Set)
  (next : S → Maybe S)
  (local : ∀ {x y} → next x ≡ just y → E x y) where

  data Hit (P : S → Set) (x : S) : Set where
    witness : ∀ {d y} → ReachIn E d x y → P y → Hit P x

  -- Bounded path search along one policy. A failure is Maybe.nothing,
  -- not a proof of original nonreachability. Proof terms can store path;
  -- runtime may erase them and replay on demand.
  run : (P : S → Set) → ((x : S) → Dec (P x)) →
    Nat → (x : S) → Maybe (Hit P x)
  run P test zero x with test x
  ... | yes p = just (witness reachZero p)
  ... | no np = nothing
  run P test (suc fuel) x with test x
  ... | yes p = just (witness reachZero p)
  ... | no np with next x in eq
  ...   | nothing = nothing
  ...   | just y with run P test fuel y
  ...     | nothing = nothing
  ...     | just (witness r p) = just (witness (reachStep (local eq) r) p)

-- On a finite graph N, a chosen deterministic policy has hit its target
-- within N-1 edges if it ever hits: cycle-removal/finite iteration proof
-- still to be wired into the original finite configuration owner.
-- Any accepted macro path is already sound without that completeness.
