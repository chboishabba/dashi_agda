module DASHI.ComputerScience.HyperfabricIndexedPriorityExact where

-- Stable original ordinals in a control-fibre projection.
-- Classical ordered guarded machines / Conway FRACTRAN are prior art.
-- DASHI typed CFG weld; not yet a proof of the generated C++ rule table.

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

module Indexed (S R : Set) (apply : R → S → Maybe S)
  (sameControl : S → R → Bool)
  (miss : (s : S) (r : R) → sameControl s r ≡ false → apply r s ≡ nothing) where

  Entry : Set
  Entry = Nat × R

  Event : Set
  Event = Nat × S

  enumerate : Nat → List R → List Entry
  enumerate n [] = []
  enumerate n (r ∷ rs) = (n , r) ∷ enumerate (suc n) rs

  scan : List Entry → S → Maybe Event
  scan [] s = nothing
  scan ((n , r) ∷ rs) s with apply r s
  ... | nothing = scan rs s
  ... | just t = just (n , t)

  fibre : S → List Entry → List Entry
  fibre s [] = []
  fibre s ((n , r) ∷ rs) with sameControl s r
  ... | false = fibre s rs
  ... | true = (n , r) ∷ fibre s rs

  -- Stable filtering is essential. Sorting the fibre by guards or effects
  -- would not preserve first-applicable priority. Equality retains BOTH
  -- the chosen original ordinal and its endpoint (or no-rule result).
  scanFibre : (s : S) (rs : List Entry) →
    scan (fibre s rs) s ≡ scan rs s
  scanFibre s [] = refl
  scanFibre s ((n , r) ∷ rs) with sameControl s r in ctrl
  ... | false rewrite miss s r ctrl = scanFibre s rs
  ... | true with apply r s
  ...   | nothing = scanFibre s rs
  ...   | just t = refl

  global : List R → S → Maybe Event
  global rs s = scan (enumerate zero rs) s

  indexed : List R → S → Maybe Event
  indexed rs s = scan (fibre s (enumerate zero rs)) s

  priorityExact : (rs : List R) (s : S) → indexed rs s ≡ global rs s
  priorityExact rs s = scanFibre s (enumerate zero rs)

  -- A concrete native index must equal the stable fibre, with original
  -- ordinals. A cache hit or matching endpoint alone is insufficient.
  materializedExact : (rs : List R) (s : S) (stored : List Entry) →
    stored ≡ fibre s (enumerate zero rs) →
    scan stored s ≡ global rs s
  materializedExact rs s stored eq = trans (cong (λ es → scan es s) eq)
    (priorityExact rs s)

  -- Independent replay can recover the original selection from any
  -- admitted indexed event, including terminal refusal.
  reopen : (rs : List R) (s : S) (ev : Maybe Event) →
    indexed rs s ≡ ev → global rs s ≡ ev
  reopen rs s ev eq = trans (sym (priorityExact rs s)) eq


  -- Ambient gluing is an equality of the complete control fibre, not
  -- of one selected endpoint. The local entries carry GLOBAL ordinals.
  -- For a generated drain the native gate checks [i,i+2], [i+1], [i+3];
  -- for a threshold block it checks every arm's exact ordinal/effects.
  -- The done port is not included in the local block's active fibres.
  localInAmbient : (rs : List R) (local : List Entry) (s : S) →
    fibre s (enumerate zero rs) ≡ fibre s local →
    global rs s ≡ scan local s
  localInAmbient rs local s eq =
    trans (sym (priorityExact rs s))
      (trans (cong (λ es → scan es s) eq) (scanFibre s local))

  -- Finite block clock concatenation remains owned by
  -- HyperfabricVariableClockSimulationExact.Compose.runJoin.


-- Transport a local rule list into a different state/rule carrier while
-- preserving original ordinals. The concrete emitter supplies the
-- per-rule effect equation (including refusal and untouched lanes).
-- Stable full-fibre equality is a separate, necessary premise.
module Mapped (S R V Q : Set)
  (localApply : R → S → Maybe S) (localControl : S → R → Bool)
  (localMiss : (s : S) (r : R) → localControl s r ≡ false → localApply r s ≡ nothing)
  (ambientApply : Q → V → Maybe V) (ambientControl : V → Q → Bool)
  (ambientMiss : (v : V) (q : Q) → ambientControl v q ≡ false → ambientApply q v ≡ nothing)
  (embed : S → V) (lower : R → Q) where

  module L = Indexed S R localApply localControl localMiss
  module G = Indexed V Q ambientApply ambientControl ambientMiss

  mapState : Maybe S → Maybe V
  mapState nothing = nothing
  mapState (just s) = just (embed s)

  mapEvent : Maybe L.Event → Maybe G.Event
  mapEvent nothing = nothing
  mapEvent (just (i , s)) = just (i , embed s)

  entries : List L.Entry → List G.Entry
  entries [] = []
  entries ((i , r) ∷ rs) = (i , lower r) ∷ entries rs

  module Effects
    (effect : (r : R) (s : S) →
      ambientApply (lower r) (embed s) ≡ mapState (localApply r s)) where

    scanMapped : (rs : List L.Entry) (s : S) →
      G.scan (entries rs) (embed s) ≡ mapEvent (L.scan rs s)
    scanMapped [] s = refl
    scanMapped ((i , r) ∷ rs) s rewrite effect r s with localApply r s
    ... | nothing = scanMapped rs s
    ... | just t = refl

    ambientExact : (rules : List Q) (rs : List L.Entry) (s : S) →
      G.fibre (embed s) (G.enumerate zero rules) ≡ G.fibre (embed s) (entries rs) →
      G.global rules (embed s) ≡ mapEvent (L.scan rs s)
    ambientExact rules rs s fibre =
      trans (G.localInAmbient rules (entries rs) (embed s) fibre) (scanMapped rs s)

    ambientSelected : (rules : List Q) (rs : List L.Entry) (s t : S) (i : Nat) →
      G.fibre (embed s) (G.enumerate zero rules) ≡ G.fibre (embed s) (entries rs) →
      L.scan rs s ≡ just (i , t) →
      G.global rules (embed s) ≡ just (i , embed t)
    ambientSelected rules rs s t i fibre chosen =
      trans (ambientExact rules rs s fibre) (cong mapEvent chosen)
