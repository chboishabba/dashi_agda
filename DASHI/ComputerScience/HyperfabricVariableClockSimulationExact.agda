module DASHI.ComputerScience.HyperfabricVariableClockSimulationExact where

-- Lift the existing fixed-two-step CM2 history proof to variable-cost
-- typed macros. Reuse WideAffineRadixExact.run. Local concrete table
-- refinement is an explicit premise, not supplied by native experiments.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.ComputerScience.HyperfabricWideAffineRadixExact as A

data Status : Set where
  live halted trapped : Status

module Compose (S V : Set) (step : S → S) (scan : V → Maybe V)
  (status : S → Status) (Rel : S → V → Set) where

  data Trace : Nat → S → S → Set where
    done : (s : S) → Trace zero s s
    more : ∀ {n s t} → status s ≡ live → Trace n (step s) t →
      Trace (suc n) s t

  noJust : ∀ {x : V} → nothing ≡ just x → ⊥
  noJust ()

  runJoin : (n m : Nat) (s t u : V) →
    A.run n scan s ≡ just t → A.run m scan t ≡ just u →
    A.run (n + m) scan s ≡ just u
  runJoin zero m s .s u refl q = q
  runJoin (suc n) m s t u p q with scan s
  ... | nothing = ⊥-elim (noJust p)
  ... | just x = runJoin n m x t u p q

  record Macro (s : S) (v : V) : Set where
    constructor macro
    field
      clock : Nat
      endpoint : V
      exact : A.run clock scan v ≡ just endpoint
      related : Rel (step s) endpoint
  open Macro public

  record History (s t : S) (v : V) : Set where
    constructor history
    field
      elapsed : Nat
      target : V
      replay : A.run elapsed scan v ≡ just target
      agrees : Rel t target
  open History public

  -- This is the exact remaining generated-table interface: a local
  -- source boundary plus the actual first-applicable scan must produce
  -- an original-clock witness and the full related successor.
  module WithLocal (pay : (s : S) (v : V) →
    status s ≡ live → Rel s v → Macro s v) where

    lift : ∀ {n s t v} → Trace n s t → Rel s v → History s t v
    lift {v = v} (done s) relation = history zero v refl relation
    lift {s = s} {v = v} (more gate rest) relation =
      let m = pay s v gate relation
          h = lift rest (related m)
      in history (clock m + elapsed h) (target h)
         (runJoin (clock m) (elapsed h) v (endpoint m) (target h)
           (exact m) (replay h))
