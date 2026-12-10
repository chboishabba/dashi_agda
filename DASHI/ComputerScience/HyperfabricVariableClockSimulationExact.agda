module DASHI.ComputerScience.HyperfabricVariableClockSimulationExact where

-- Lift the existing fixed-two-step CM2 history proof to variable-cost
-- typed macros. Reuse WideAffineRadixExact.run. Local concrete table
-- refinement is an explicit premise, not supplied by native experiments.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.ComputerScience.HyperfabricWideAffineRadixExact as A
import DASHI.ComputerScience.HyperfabricIndexedPriorityExact as I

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


-- Concrete emitted-table seam: each local step retains its original
-- global ordinal and the complete control fibre. This instantiates the
-- existing priority owner and A.run; no alternative execution semantics.
-- Classical ordered counter-machine/FRACTRAN simulation is prior art.
-- The finite ordinal list is a logical witness, not a demand to expand
-- a compressed native segment. Producer/table instantiation remains open.
module Emitted (V R : Set) (apply : R → V → Maybe V)
  (sameControl : V → R → Bool)
  (miss : (v : V) (r : R) → sameControl v r ≡ false → apply r v ≡ nothing)
  (rules : List R) (boundary : V → Bool) where

  module P = I.Indexed V R apply sameControl miss

  eraseEvent : Maybe P.Event → Maybe V
  eraseEvent nothing = nothing
  eraseEvent (just (ordinal , v)) = just v

  scan : V → Maybe V
  scan v = eraseEvent (P.global rules v)

  originalEvent : (v w : V) (local : List P.Entry) (ordinal : Nat) →
    P.fibre v (P.enumerate zero rules) ≡ P.fibre v local →
    P.scan local v ≡ just (ordinal , w) →
    P.global rules v ≡ just (ordinal , w)
  originalEvent v w local ordinal fibre chosen =
    trans (P.localInAmbient rules local v fibre) chosen

  -- The tail may stop ONLY at a declared boundary, and every interior
  -- pre-state is non-boundary. Hence a positive macro cannot silently
  -- cross an earlier original source/trap boundary.
  data Tail : V → Nat → List Nat → V → Set where
    finish : ∀ {v} → boundary v ≡ true → Tail v zero [] v
    advance : ∀ {v w t n ordinal ordinals} {local : List P.Entry} →
      boundary v ≡ false →
      P.fibre v (P.enumerate zero rules) ≡ P.fibre v local →
      P.scan local v ≡ just (ordinal , w) →
      Tail w n ordinals t →
      Tail v (suc n) (ordinal ∷ ordinals) t

  runTail : ∀ {v n ordinals t} → Tail v n ordinals t →
    A.run n scan v ≡ just t
  runTail (finish gate) = refl
  runTail (advance {v = v} {w = w} {ordinal = ordinal} {local = local}
    interior fibre chosen rest)
    rewrite originalEvent v w local ordinal fibre chosen = runTail rest

  data LocalMacro : V → Nat → List Nat → V → Set where
    zeroBoundary : ∀ {v} → boundary v ≡ true →
      P.global rules v ≡ nothing → LocalMacro v zero [] v
    enter : ∀ {v w t n ordinal ordinals} {local : List P.Entry} →
      boundary v ≡ true →
      P.fibre v (P.enumerate zero rules) ≡ P.fibre v local →
      P.scan local v ≡ just (ordinal , w) →
      Tail w n ordinals t →
      LocalMacro v (suc n) (ordinal ∷ ordinals) t

  runMacro : ∀ {v n ordinals t} → LocalMacro v n ordinals t →
    A.run n scan v ≡ just t
  runMacro (zeroBoundary gate stopped) = refl
  runMacro (enter {v = v} {w = w} {ordinal = ordinal} {local = local}
    gate fibre chosen rest)
    rewrite originalEvent v w local ordinal fibre chosen = runTail rest

  -- The actual source decoder/authority must supply the entire successor
  -- relation, including status, effects, owned frames and generation.
  -- In particular zeroBoundary alone does not establish source halt.
  module Source (S : Set) (step : S → S) (status : S → Status)
    (Rel : S → V → Set) where
    module C = Compose S V step scan status Rel

    asMacro : (s : S) → ∀ {v n ordinals t} →
      LocalMacro v n ordinals t → Rel (step s) t → C.Macro s v
    asMacro s {n = n} {t = t} witness related =
      C.macro n t (runMacro witness) related
