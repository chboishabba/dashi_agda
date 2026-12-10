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
