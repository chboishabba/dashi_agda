module DASHI.ComputerScience.HyperfabricVariableClockSimulationExact where

-- Lift the existing fixed-two-step CM2 history proof to variable-cost
-- typed macros. Reuse WideAffineRadixExact.run. Local concrete table
-- refinement is an explicit premise, not supplied by native experiments.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.ComputerScience.HyperfabricWideAffineRadixExact as A
import DASHI.ComputerScience.HyperfabricIndexedPriorityExact as I
open import Data.List.Base using (_++_; length)
open import Data.Vec.Base using (Vec)
import Data.Fin.Base as F
import DASHI.ComputerScience.HyperfabricActivationAddressExact as Address
import DASHI.ComputerScience.HyperfabricGuardedAddressExact as Guard
open import Relation.Nullary using (yes; no)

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

  -- A generated block has private interior controls but its exit may
  -- be another private stage. Unlike Tail, this path may be concatenated
  -- before the final boundary is known. Each transition is already an
  -- original ambient event, not an unverified local endpoint.
  data Interior : V → Nat → List Nat → V → Set where
    end : (v : V) → Interior v zero [] v
    tick : ∀ {v w t n ordinal ordinals} →
      boundary v ≡ false →
      P.global rules v ≡ just (ordinal , w) →
      Interior w n ordinals t →
      Interior v (suc n) (ordinal ∷ ordinals) t

  joinInterior : ∀ {v w t n m os ps} →
    Interior v n os w → Interior w m ps t →
    Interior v (n + m) (os ++ ps) t
  joinInterior (end v) rest = rest
  joinInterior (tick inside chosen path) rest =
    tick inside chosen (joinInterior path rest)

  finishInterior : ∀ {v t n os} → Interior v n os t →
    boundary t ≡ true → Tail v n os t
  finishInterior (end v) gate = finish gate
  finishInterior (tick inside chosen path) gate =
    advance {local = P.enumerate zero rules} inside refl chosen
      (finishInterior path gate)

  enterInterior : ∀ {v w t n ordinal os} →
    boundary v ≡ true → P.global rules v ≡ just (ordinal , w) →
    Interior w n os t → boundary t ≡ true →
    LocalMacro v (suc n) (ordinal ∷ os) t
  enterInterior gate chosen path last =
    enter {local = P.enumerate zero rules} gate refl chosen
      (finishInterior path last)

  -- A concrete two-fraction guard/pair becomes a composable stage.
  -- The caller supplies the two actual ambient choices, including the
  -- restoring effect, and proves the source/mid ports are private.
  interiorPair : (v w t : V) (i j : Nat) →
    boundary v ≡ false → boundary w ≡ false →
    P.global rules v ≡ just (i , w) →
    P.global rules w ≡ just (j , t) →
    Interior v 2 (i ∷ j ∷ []) t
  interiorPair v w t i j a b first second =
    tick a first (tick b second (end t))

  -- The guard owner already selects a threshold while retaining its
  -- original ordinal. Derive the ambient event from that selection,
  -- even when intervening action bodies make the ordinals nonconsecutive.
  module ThresholdFibre (read : V → Nat) (atDispatch : V → Set)
    (lower : Guard.EmittedThresholds.Arm → R)
    (after : Guard.EmittedThresholds.Arm → V → V) where

    module T = Guard.EmittedThresholds

    entries : List T.Arm → List P.Entry
    entries [] = []
    entries ((i , k) ∷ rest) = (i , lower (i , k)) ∷ entries rest

    tryArm : T.Arm → V → Maybe V
    tryArm a v with proj₂ a ≤? read v
    ... | yes _ = just (after a v)
    ... | no _ = nothing

    event : Maybe T.Arm → V → Maybe P.Event
    event nothing v = nothing
    event (just a) v = just (proj₁ a , after a v)

    module WithEffects
      (effect : (a : T.Arm) (v : V) → atDispatch v → apply (lower a) v ≡ tryArm a v) where

      scanChoose : (arms : List T.Arm) (v : V) → atDispatch v →
        P.scan (entries arms) v ≡ event (T.choose arms (read v)) v
      scanChoose [] v gate = refl
      scanChoose ((i , k) ∷ rest) v gate rewrite effect (i , k) v gate
        with k ≤? read v
      ... | yes _ = refl
      ... | no _ = scanChoose rest v gate

      ambientChoose : (arms : List T.Arm) (v : V) → atDispatch v →
        P.fibre v (P.enumerate zero rules) ≡ P.fibre v (entries arms) →
        P.global rules v ≡ event (T.choose arms (read v)) v
      ambientChoose arms v gate fibre =
        trans (P.localInAmbient rules (entries arms) v fibre) (scanChoose arms v gate)

      ambientFirst : (arms : List T.Arm) (v : V) (a : T.Arm) → atDispatch v →
        P.fibre v (P.enumerate zero rules) ≡ P.fibre v (entries arms) →
        T.choose arms (read v) ≡ just a →
        P.global rules v ≡ just (proj₁ a , after a v)
      ambientFirst arms v a gate fibre chosen =
        trans (ambientChoose arms v gate fibre) (cong (λ z → event z v) chosen)

      -- Restore/dispatch is the actual next original rule at the unique
      -- private intermediate port. Its complete effect, not only the
      -- restored tested scalar, is supplied by the emitter.
      guardPair : (arms : List T.Arm) (v t : V) (a : T.Arm) → atDispatch v →
        boundary v ≡ false → boundary (after a v) ≡ false →
        P.fibre v (P.enumerate zero rules) ≡ P.fibre v (entries arms) →
        T.choose arms (read v) ≡ just a →
        P.global rules (after a v) ≡ just (suc (proj₁ a) , t) →
        Interior v 2 (proj₁ a ∷ suc (proj₁ a) ∷ []) t
      guardPair arms v t a gate inside mid fibre chosen restore =
        interiorPair v (after a v) t (proj₁ a) (suc (proj₁ a))
          inside mid (ambientFirst arms v a gate fibre chosen) restore

  -- Instantiate the actual four-rule GeneratedDrain ordinal proofs at
  -- an arbitrary global offset. The local-to-ambient embedding must
  -- retain untouched lanes and supply the actual table fibre transport;
  -- the proof below derives all repetitions and the residue fallback.
  module Drain (k b c u v offset : Nat) where
    module D = A.GeneratedDrain k b c u v

    ordinals : Nat → List Nat
    ordinals zero = suc (suc offset) ∷ suc (suc (suc offset)) ∷ []
    ordinals (suc n) = offset ∷ suc offset ∷ ordinals n

    -- The selected-event premise is now derived, not independently
    -- assumed, from local rule effects and the complete ambient fibre.
    -- The fibre is required at productive states only: a done port can
    -- have a successor stage in the actual global rule table.
    module FromFibre (embed : D.State → V) (lower : D.Rule → R) where
      module M = I.Mapped D.State D.Rule V R D.apply D.sameControl D.miss
        apply sameControl miss embed lower

      module WithEffects
        (effect : (r : D.Rule) (s : D.State) →
          apply (lower r) (embed s) ≡ M.mapState (D.apply r s))
        (activeFibre : (s t : D.State) (i : Nat) →
          D.eventAt offset s ≡ just (i , t) →
          P.fibre (embed s) (P.enumerate zero rules) ≡
            P.fibre (embed s) (M.entries (D.Ordered.enumerate offset D.rows))) where

        module Proof = M.Effects effect

        selected : (s t : D.State) (i : Nat) →
          D.eventAt offset s ≡ just (i , t) →
          P.global rules (embed s) ≡ just (i , embed t)
        selected s t i chosen =
          Proof.ambientSelected rules (D.Ordered.enumerate offset D.rows)
            s t i (activeFibre s t i chosen) chosen

    module Wired (embed : D.State → V)
      (selected : (s t : D.State) (i : Nat) →
        D.eventAt offset s ≡ just (i , t) →
        P.global rules (embed s) ≡ just (i , embed t))
      (loopPrivate : (x y z : Nat) → boundary (embed (D.state D.loop x y z)) ≡ false)
      (takenPrivate : (x y z : Nat) → boundary (embed (D.state D.taken x y z)) ≡ false)
      (leavingPrivate : (x y z : Nat) → boundary (embed (D.state D.leaving x y z)) ≡ false) where

      swapAccum : (a b c : Nat) → (a + b) + c ≡ b + (a + c)
      swapAccum a b c = trans (cong (_+ c) (+-comm a b)) (+-assoc b a c)

      -- General starting accumulators preserve all carried lane values.
      drain : (n r y z : Nat) → r < D.amount →
        Interior (embed (D.state D.loop (n * D.amount + r) y z))
          (A.double (suc n)) (ordinals n)
          (embed (D.state D.done r (n * b + y) (n * c + z)))
      drain zero r y z small =
        tick (loopPrivate r y z)
          (selected (D.state D.loop r y z) (D.state D.leaving r y z)
            (suc (suc offset)) (D.fallbackAt offset r y z small))
          (tick (leavingPrivate r y z)
            (selected (D.state D.leaving r y z) (D.state D.done r y z)
              (suc (suc (suc offset))) (D.leaveAt offset r y z))
            (end _))
      drain (suc n) r y z small
        rewrite +-assoc D.amount (n * D.amount) r
          | swapAccum b (n * b) y | swapAccum c (n * c) z =
        tick (loopPrivate (D.amount + (n * D.amount + r)) y z)
          (selected (D.state D.loop (D.amount + (n * D.amount + r)) y z)
            (D.state D.taken (n * D.amount + r) (b + y) (c + z))
            offset (D.takeAt offset (n * D.amount + r) y z))
          (tick (takenPrivate (n * D.amount + r) (b + y) (c + z))
            (selected (D.state D.taken (n * D.amount + r) (b + y) (c + z))
              (D.state D.loop (n * D.amount + r) (b + y) (c + z))
              (suc offset) (D.returnAt offset (n * D.amount + r) (b + y) (c + z)))
            (drain n r (b + y) (c + z) small))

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


-- Fully instantiate the isolated concrete emitted drain table. Unlike
-- Wired, this witness has no ambient transport or private-port premise:
-- all are definitional for the actual four ordered rules. Its done
-- port is a BLOCK boundary, not necessarily an original CFG boundary.
module ConcreteDrain (k b c u v : Nat) where
  module D = A.GeneratedDrain k b c u v

  isDone : D.State → Bool
  isDone (D.state D.done x y z) = true
  isDone _ = false

  module E = Emitted D.State D.Rule D.apply D.sameControl D.miss D.rows isDone
  module B = E.Drain k b c u v zero

  selectExact : (s t : D.State) (i : Nat) →
    D.eventAt zero s ≡ just (i , t) →
    E.P.global D.rows s ≡ just (i , t)
  selectExact s t i eq = eq

  module W = B.Wired (λ x → x) selectExact
    (λ x y z → refl) (λ x y z → refl) (λ x y z → refl)

  exactTail : (n r y z : Nat) → r < D.amount →
    E.Tail (D.state D.loop (n * D.amount + r) y z)
      (A.double (suc n)) (B.ordinals n)
      (D.state D.done r (n * b + y) (n * c + z))
  exactTail n r y z small =
    E.finishInterior (W.drain n r y z small) refl

  exactRun : (n r y z : Nat) → r < D.amount →
    A.run (A.double (suc n)) E.scan
      (D.state D.loop (n * D.amount + r) y z) ≡
    just (D.state D.done r (n * b + y) (n * c + z))
  exactRun n r y z small = E.runTail (exactTail n r y z small)


-- Actual drain delta shape on the finite valuation-lane chart.
-- The consumed and two product coordinates can occur anywhere in the
-- ambient vector. The control tags here are the four named local ports;
-- transporting them to actual numeric global controls is a separate
-- table construction obligation. Zero gains are no-op updates and may
-- be omitted by the native emitter. No full native extraction claim.
module FiniteDrainLanes (n k b c u v : Nat)
  (src outA outB : F.Fin n)
  (sa : src ≡ outA → ⊥) (sb : src ≡ outB → ⊥)
  (ab : outA ≡ outB → ⊥) (background : Vec Nat n) where

  module D = A.GeneratedDrain k b c u v
  module L = Address.Lens Nat
  module C = L.Three src outA outB sa sb ab

  State : Set
  State = D.Control × Vec Nat n

  embed : D.State → State
  embed (D.state q x y z) = q , C.embed background x y z

  sameControl : State → D.Rule → Bool
  sameControl (q , xs) r = D.controlsEqual q (D.from r)

  delta : D.Rule → State → Maybe State
  delta D.take (q , xs) with D.consume D.amount (L.get src xs)
  ... | nothing = nothing
  ... | just x = just (D.taken ,
    L.put outB (c + L.get outB xs)
      (L.put outA (b + L.get outA xs) (L.put src x xs)))
  delta D.returnEdge (q , xs) = just (D.loop , xs)
  delta D.fallback (q , xs) = just (D.leaving , xs)
  delta D.leave (q , xs) = just (D.done , xs)

  apply : D.Rule → State → Maybe State
  apply r s with sameControl s r
  ... | false = nothing
  ... | true = delta r s

  miss : (s : State) (r : D.Rule) → sameControl s r ≡ false →
    apply r s ≡ nothing
  miss s r eq rewrite eq = refl

  module M = I.Mapped D.State D.Rule State D.Rule
    D.apply D.sameControl D.miss apply sameControl miss embed (λ r → r)

  deltaExact : (r : D.Rule) (s : D.State) →
    delta r (embed s) ≡ M.mapState (D.effect r s)
  deltaExact D.take (D.state q x y z)
    rewrite C.sourceExact background x y z
          | C.firstExact background x y z
          | C.secondExact background x y z
    with D.consume D.amount x
  ... | nothing = refl
  ... | just t = cong (λ xs → just (D.taken , xs))
    (C.updateAll background x y z t (b + y) (c + z))
  deltaExact D.returnEdge (D.state q x y z) = refl
  deltaExact D.fallback (D.state q x y z) = refl
  deltaExact D.leave (D.state q x y z) = refl

  effectExact : (r : D.Rule) (s : D.State) →
    apply r (embed s) ≡ M.mapState (D.apply r s)
  effectExact r (D.state q x y z) with D.controlsEqual q (D.from r)
  ... | false = refl
  ... | true = deltaExact r (D.state q x y z)

  module Proof = M.Effects effectExact

  -- Concrete nontrivial finite-lane selection with arbitrary global
  -- ordinal offset. The remaining full-table fibre premise excludes
  -- every competing row at the active ports.
  selectAt : (rules : List D.Rule) (offset : Nat) (s t : D.State) (i : Nat) →
    M.G.fibre (embed s) (M.G.enumerate zero rules) ≡
      M.G.fibre (embed s) (M.entries (D.Ordered.enumerate offset D.rows)) →
    D.eventAt offset s ≡ just (i , t) →
    M.G.global rules (embed s) ≡ just (i , embed t)
  selectAt rules offset s t i fibre chosen =
    Proof.ambientSelected rules (D.Ordered.enumerate offset D.rows)
      s t i fibre chosen
