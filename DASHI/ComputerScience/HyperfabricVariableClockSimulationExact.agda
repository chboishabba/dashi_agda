module DASHI.ComputerScience.HyperfabricVariableClockSimulationExact where

-- Lift the existing fixed-two-step CM2 history proof to variable-cost
-- typed macros. Reuse WideAffineRadixExact.run. Local concrete table
-- refinement is an explicit premise, not supplied by native experiments.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.ComputerScience.HyperfabricWideAffineRadixExact as A
import DASHI.ComputerScience.HyperfabricIndexedPriorityExact as I
open import Data.List.Base using (_++_; length)
open import Data.Vec.Base using (Vec) renaming ([] to v[]; _∷_ to _v∷_)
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

  -- Every literal ordinal in a completed tail is counted once, and
  -- every strictly earlier reachable prefix is not a completion port.
  tailLength : ∀ {v n os t} → Tail v n os t → length os ≡ n
  tailLength (finish gate) = refl
  tailLength (advance inside fibre chosen rest) = cong suc (tailLength rest)

  prefixNotComplete : ∀ {v t n os} → Tail v n os t →
    (k : Nat) → k < n → Σ V (λ w → A.run k scan v ≡ just w × boundary w ≡ false)
  prefixNotComplete (finish gate) k ()
  prefixNotComplete (advance {v = v} inside fibre chosen rest) zero small =
    v , (refl , inside)
  prefixNotComplete (advance {v = v} {w = w} {ordinal = i} {local = local}
    inside fibre chosen rest) (suc k) (s≤s small)
    rewrite originalEvent v w local i fibre chosen =
      prefixNotComplete rest k small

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


-- Numeric control carrier and sparse finite valuation deltas, matching
-- graph_fractran.hpp: source/target plus consumed and produced lanes.
-- Partitioning deltas into the two stable lists matches G::apply's two
-- passes. No factor-list expansion and no machine-word clock narrowing.
module NumericTable (n : Nat) where
  module L = Address.Lens Nat
  module K = A.GeneratedDrain zero zero zero zero zero

  State : Set
  State = Nat × Vec Nat n

  Change : Set
  Change = F.Fin n × Nat

  record Rule : Set where
    constructor row
    field
      source target : Nat
      consumed produced : List Change
  open Rule public

  same : Nat → Nat → Bool
  same q t with q ≟ t
  ... | yes _ = true
  ... | no _ = false

  sameSelf : (q : Nat) → same q q ≡ true
  sameSelf q with q ≟ q
  ... | yes _ = refl
  ... | no neq = ⊥-elim (neq refl)

  sameApart : ∀ {q t} → (q ≡ t → ⊥) → same q t ≡ false
  sameApart {q} {t} neq with q ≟ t
  ... | yes eq = ⊥-elim (neq eq)
  ... | no _ = refl

  consumeAll : List Change → Vec Nat n → Maybe (Vec Nat n)
  consumeAll [] xs = just xs
  consumeAll ((l , k) ∷ ds) xs with K.consume k (L.get l xs)
  ... | nothing = nothing
  ... | just x = consumeAll ds (L.put l x xs)

  produceAll : List Change → Vec Nat n → Vec Nat n
  produceAll [] xs = xs
  produceAll ((l , k) ∷ ds) xs =
    produceAll ds (L.put l (k + L.get l xs) xs)

  gain : F.Fin n → Nat → List Change
  gain l zero = []
  gain l (suc k) = (l , suc k) ∷ []

  -- Native rows omit zero deltas; the effect equals the lens update.
  produceGain : (l : F.Fin n) (k : Nat) (ds : List Change)
    (xs : Vec Nat n) →
    produceAll (gain l k ++ ds) xs ≡
      produceAll ds (L.put l (k + L.get l xs) xs)
  produceGain l zero ds xs =
    sym (cong (produceAll ds) (L.putGet l xs))
  produceGain l (suc k) ds xs = refl

  sameControl : State → Rule → Bool
  sameControl (q , xs) r = same q (source r)

  delta : Rule → State → Maybe State
  delta r (q , xs) with consumeAll (consumed r) xs
  ... | nothing = nothing
  ... | just ys = just (target r , produceAll (produced r) ys)

  apply : Rule → State → Maybe State
  apply r s with sameControl s r
  ... | false = nothing
  ... | true = delta r s

  miss : (s : State) (r : Rule) → sameControl s r ≡ false →
    apply r s ≡ nothing
  miss s r eq rewrite eq = refl

  module P = I.Indexed State Rule apply sameControl miss

-- Specialization to the emitter's four-row drain, in the same numeric
-- control/lane representation as all other generated rows.
module NumericDrain (n k b c u v : Nat)
  (src outA outB : F.Fin n)
  (sa : src ≡ outA → ⊥) (sb : src ≡ outB → ⊥)
  (ab : outA ≡ outB → ⊥) (background : Vec Nat n) where

  module D = A.GeneratedDrain k b c u v
  module N = NumericTable n
  module C = N.L.Three src outA outB sa sb ab

  module Ports (tag : D.Control → Nat)
    (injective : (q t : D.Control) → tag q ≡ tag t → q ≡ t) where

    apart-loop-taken : D.loop ≡ D.taken → ⊥
    apart-loop-taken ()

    apart-loop-leaving : D.loop ≡ D.leaving → ⊥
    apart-loop-leaving ()

    apart-loop-done : D.loop ≡ D.done → ⊥
    apart-loop-done ()

    apart-taken-loop : D.taken ≡ D.loop → ⊥
    apart-taken-loop ()

    apart-taken-leaving : D.taken ≡ D.leaving → ⊥
    apart-taken-leaving ()

    apart-taken-done : D.taken ≡ D.done → ⊥
    apart-taken-done ()

    apart-leaving-loop : D.leaving ≡ D.loop → ⊥
    apart-leaving-loop ()

    apart-leaving-taken : D.leaving ≡ D.taken → ⊥
    apart-leaving-taken ()

    apart-leaving-done : D.leaving ≡ D.done → ⊥
    apart-leaving-done ()

    apart-done-loop : D.done ≡ D.loop → ⊥
    apart-done-loop ()

    apart-done-taken : D.done ≡ D.taken → ⊥
    apart-done-taken ()

    apart-done-leaving : D.done ≡ D.leaving → ⊥
    apart-done-leaving ()

    tagExact : (q t : D.Control) →
      N.same (tag q) (tag t) ≡ D.controlsEqual q t
    tagExact D.loop D.loop = N.sameSelf (tag D.loop)
    tagExact D.loop D.taken = N.sameApart (λ eq → apart-loop-taken (injective D.loop D.taken eq))
    tagExact D.loop D.leaving = N.sameApart (λ eq → apart-loop-leaving (injective D.loop D.leaving eq))
    tagExact D.loop D.done = N.sameApart (λ eq → apart-loop-done (injective D.loop D.done eq))
    tagExact D.taken D.loop = N.sameApart (λ eq → apart-taken-loop (injective D.taken D.loop eq))
    tagExact D.taken D.taken = N.sameSelf (tag D.taken)
    tagExact D.taken D.leaving = N.sameApart (λ eq → apart-taken-leaving (injective D.taken D.leaving eq))
    tagExact D.taken D.done = N.sameApart (λ eq → apart-taken-done (injective D.taken D.done eq))
    tagExact D.leaving D.loop = N.sameApart (λ eq → apart-leaving-loop (injective D.leaving D.loop eq))
    tagExact D.leaving D.taken = N.sameApart (λ eq → apart-leaving-taken (injective D.leaving D.taken eq))
    tagExact D.leaving D.leaving = N.sameSelf (tag D.leaving)
    tagExact D.leaving D.done = N.sameApart (λ eq → apart-leaving-done (injective D.leaving D.done eq))
    tagExact D.done D.loop = N.sameApart (λ eq → apart-done-loop (injective D.done D.loop eq))
    tagExact D.done D.taken = N.sameApart (λ eq → apart-done-taken (injective D.done D.taken eq))
    tagExact D.done D.leaving = N.sameApart (λ eq → apart-done-leaving (injective D.done D.leaving eq))
    tagExact D.done D.done = N.sameSelf (tag D.done)

    embed : D.State → N.State
    embed (D.state q x y z) = tag q , C.embed background x y z

    lower : D.Rule → N.Rule
    lower D.take = N.row (tag D.loop) (tag D.taken)
      ((src , D.amount) ∷ []) (N.gain outA b ++ N.gain outB c)
    lower D.returnEdge = N.row (tag D.taken) (tag D.loop) [] []
    lower D.fallback = N.row (tag D.loop) (tag D.leaving) [] []
    lower D.leave = N.row (tag D.leaving) (tag D.done) [] []

    module M = I.Mapped D.State D.Rule N.State N.Rule
      D.apply D.sameControl D.miss N.apply N.sameControl N.miss embed lower

    controlExact : (r : D.Rule) (s : D.State) →
      N.sameControl (embed s) (lower r) ≡ D.sameControl s r
    controlExact D.take (D.state q x y z) = tagExact q D.loop
    controlExact D.returnEdge (D.state q x y z) = tagExact q D.taken
    controlExact D.fallback (D.state q x y z) = tagExact q D.loop
    controlExact D.leave (D.state q x y z) = tagExact q D.leaving

    productsExact : (x y z t : Nat) →
      N.produceAll (N.gain outA b ++ N.gain outB c)
        (N.L.put src t (C.embed background x y z)) ≡
      C.embed background t (b + y) (c + z)
    productsExact x y z t
      rewrite C.updateSource background x y z t
            | N.produceGain outA b (N.gain outB c) (C.embed background t y z)
            | C.firstExact background t y z
            | C.updateFirst background t y z (b + y)
            | N.produceGain outB c [] (C.embed background t (b + y) z)
            | C.secondExact background t (b + y) z =
      C.updateSecond background t (b + y) z (c + z)

    deltaExact : (r : D.Rule) (s : D.State) →
      N.delta (lower r) (embed s) ≡ M.mapState (D.effect r s)
    deltaExact D.take (D.state q x y z)
      rewrite C.sourceExact background x y z with D.consume D.amount x
    ... | nothing = refl
    ... | just t = cong (λ xs → just (tag D.taken , xs)) (productsExact x y z t)
    deltaExact D.returnEdge (D.state q x y z) = refl
    deltaExact D.fallback (D.state q x y z) = refl
    deltaExact D.leave (D.state q x y z) = refl

    effectExact : (r : D.Rule) (s : D.State) →
      N.apply (lower r) (embed s) ≡ M.mapState (D.apply r s)
    effectExact r s rewrite controlExact r s with D.sameControl s r
    ... | false = refl
    ... | true = deltaExact r s

    module Proof = M.Effects effectExact

    block : List N.Rule
    block = lower D.take ∷ lower D.returnEdge ∷ lower D.fallback ∷ lower D.leave ∷ []

    entriesExact : (i : Nat) →
      M.entries (D.Ordered.enumerate i D.rows) ≡ N.P.enumerate i block
    entriesExact i = refl

    -- Construct the actual table by splicing the four numeric rows at
    -- their original offset. Only surrounding active-port exclusion and
    -- source-boundary classification remain to be proved by the emitter.
    module Splice (pre post : List N.Rule) (boundary : N.State → Bool) where
      rules : List N.Rule
      rules = pre ++ (block ++ post)

      offset : Nat
      offset = length pre

      module E = Emitted N.State N.Rule N.apply N.sameControl N.miss rules boundary
      module B = E.Drain k b c u v offset

      module Active
        (before : (s t : D.State) (i : Nat) → D.eventAt offset s ≡ just (i , t) →
          N.P.fibre (embed s) (N.P.enumerate zero pre) ≡ [])
        (after : (s t : D.State) (i : Nat) → D.eventAt offset s ≡ just (i , t) →
          N.P.fibre (embed s) (N.P.enumerate (length block + (length pre + zero)) post) ≡ [])
        (loopPrivate : (x y z : Nat) → boundary (embed (D.state D.loop x y z)) ≡ false)
        (takenPrivate : (x y z : Nat) → boundary (embed (D.state D.taken x y z)) ≡ false)
        (leavingPrivate : (x y z : Nat) → boundary (embed (D.state D.leaving x y z)) ≡ false) where

        selected : (s t : D.State) (i : Nat) →
          D.eventAt offset s ≡ just (i , t) →
          N.P.global rules (embed s) ≡ just (i , embed t)
        selected s t i chosen =
          Proof.ambientSelected rules (D.Ordered.enumerate offset D.rows) s t i
            (trans (N.P.spliceFibre (embed s) pre block post
              (before s t i chosen) (after s t i chosen))
              (cong (N.P.fibre (embed s)) (sym (entriesExact offset)))) chosen

        module W = B.Wired embed selected loopPrivate takenPrivate leavingPrivate

        exactStage : (m r y z : Nat) → r < D.amount →
          E.Interior (embed (D.state D.loop (m * D.amount + r) y z))
            (A.double (suc m)) (B.ordinals m)
            (embed (D.state D.done r (m * b + y) (m * c + z)))
        exactStage = W.drain


-- Exact numeric table for G::compile([input 0, constant 7, add 0 1],1)
-- used by native/check_literal_table.cpp. The four source rows of the
-- restore drain are at original ordinals 4..7; the other 16 rows
-- surround it. This is a source-inspected instance, not extraction.
module GraphRestoreFixture (background : Vec Nat 7) where
  lane0 lane1 lane2 lane5 lane6 : F.Fin 7
  lane0 = F.zero
  lane1 = F.suc F.zero
  lane2 = F.suc (F.suc F.zero)
  lane5 = F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))
  lane6 = F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))

  module X = NumericDrain 7 0 1 0 0 0 lane6 lane0 lane2
    (λ ()) (λ ()) (λ ()) background
  module D = X.D
  module N = X.N

  tag : D.Control → Nat
  tag D.loop = 1
  tag D.taken = 8
  tag D.leaving = 9
  tag D.done = 2

  tagInjective : (q t : D.Control) → tag q ≡ tag t → q ≡ t
  tagInjective D.loop D.loop eq = refl
  tagInjective D.loop D.taken ()
  tagInjective D.loop D.leaving ()
  tagInjective D.loop D.done ()
  tagInjective D.taken D.loop ()
  tagInjective D.taken D.taken eq = refl
  tagInjective D.taken D.leaving ()
  tagInjective D.taken D.done ()
  tagInjective D.leaving D.loop ()
  tagInjective D.leaving D.taken ()
  tagInjective D.leaving D.leaving eq = refl
  tagInjective D.leaving D.done ()
  tagInjective D.done D.loop ()
  tagInjective D.done D.taken ()
  tagInjective D.done D.leaving ()
  tagInjective D.done D.done eq = refl

  module R = X.Ports tag tagInjective

  plain : Nat → Nat → N.Rule
  plain q t = N.row q t [] []

  pre : List N.Rule
  pre = N.row 0 6 ((lane0 , 1) ∷ []) ((lane6 , 1) ∷ (lane2 , 1) ∷ []) ∷
    plain 6 0 ∷ plain 0 7 ∷ plain 7 1 ∷ []

  post : List N.Rule
  post = N.row 2 10 ((lane1 , 1) ∷ []) ((lane6 , 1) ∷ (lane2 , 1) ∷ []) ∷
    plain 10 2 ∷ plain 2 11 ∷ plain 11 3 ∷
    N.row 3 12 ((lane6 , 1) ∷ []) ((lane1 , 1) ∷ []) ∷
    plain 12 3 ∷ plain 3 13 ∷ plain 13 4 ∷
    N.row 4 14 ((lane2 , 256) ∷ []) ((lane5 , 1) ∷ []) ∷
    plain 14 5 ∷ plain 4 15 ∷ plain 15 5 ∷ []

  boundary : N.State → Bool
  -- Completion gate for this one source event, not an admission test.
  -- Control 0 is revisited by the first drain, including with scratch
  -- nonzero; stopping there would publish an incomplete source event.
  boundary (5 , xs) = true
  boundary _ = false

  module S = R.Splice pre post boundary

  before : (s t : D.State) (i : Nat) → D.eventAt 4 s ≡ just (i , t) →
    N.P.fibre (R.embed s) (N.P.enumerate zero pre) ≡ []
  before (D.state D.loop x y z) t i chosen = refl
  before (D.state D.taken x y z) t i chosen = refl
  before (D.state D.leaving x y z) t i chosen = refl
  before (D.state D.done x y z) t i ()

  after : (s t : D.State) (i : Nat) → D.eventAt 4 s ≡ just (i , t) →
    N.P.fibre (R.embed s) (N.P.enumerate 8 post) ≡ []
  after (D.state D.loop x y z) t i chosen = refl
  after (D.state D.taken x y z) t i chosen = refl
  after (D.state D.leaving x y z) t i chosen = refl
  after (D.state D.done x y z) t i ()

  module Actual = S.Active before after
    (λ x y z → refl) (λ x y z → refl) (λ x y z → refl)

  -- The entire nonzero-offset restoration stage is now inhabited
  -- without assumed selection or fibre equality. The output port
  -- is numeric 2, a PRIVATE port of the encompassing graph add.
  restoreStage : (m y z : Nat) →
    S.E.Interior (R.embed (D.state D.loop m y z))
      (A.double (suc m)) (S.B.ordinals m)
      (R.embed (D.state D.done zero (m + y) z))
  restoreStage m y z =
    subst (λ x → S.E.Interior (R.embed (D.state D.loop m y z))
      (A.double (suc m)) (S.B.ordinals m) x)
      (cong₂ (λ p q → R.embed (D.state D.done zero p q))
        (cong (_+ y) (*-identityʳ m))
        (cong (_+ z) (*-zeroʳ m)))
      (subst (λ x → S.E.Interior (R.embed (D.state D.loop x y z))
        (A.double (suc m)) (S.B.ordinals m)
        (R.embed (D.state D.done zero (m * 1 + y) (m * 0 + z))))
        (trans (+-identityʳ (m * 1)) (*-identityʳ m))
        (Actual.exactStage m zero y z (s≤s z≤n)))


  -- The same actual table has the non-restoring wrap guard at original
  -- ordinals 16/18 and their distinct intermediate return rules.
  -- Retain the entire chart (including unrelated lane6), not just sum.
  module G = N.L.Three lane2 lane5 lane6 (λ ()) (λ ()) (λ ())

  guardState : Nat → Nat → Nat → Nat → N.State
  guardState q x y z = q , G.embed background x y z

  highFirst : (r w z : Nat) →
    N.P.global S.rules (guardState 4 (256 + r) w z) ≡
    just (16 , guardState 14 r (1 + w) z)
  highFirst r w z
    rewrite G.sourceExact background (256 + r) w z
          | N.K.consumePlus 256 r
          | G.updateSource background (256 + r) w z r
          | G.firstExact background r w z
          | G.updateFirst background r w z (1 + w) = refl

  highSecond : (r w z : Nat) →
    N.P.global S.rules (guardState 14 r w z) ≡
    just (17 , guardState 5 r w z)
  highSecond r w z = refl

  lowFirst : (r w z : Nat) → r < 256 →
    N.P.global S.rules (guardState 4 r w z) ≡
    just (18 , guardState 15 r w z)
  lowFirst r w z small
    rewrite G.sourceExact background r w z
          | N.K.consumeBelow 256 r small = refl

  lowSecond : (r w z : Nat) →
    N.P.global S.rules (guardState 15 r w z) ≡
    just (19 , guardState 5 r w z)
  lowSecond r w z = refl

  highGuard : (r w z : Nat) →
    S.E.Interior (guardState 4 (256 + r) w z) 2 (16 ∷ 17 ∷ [])
      (guardState 5 r (1 + w) z)
  highGuard r w z =
    S.E.interiorPair (guardState 4 (256 + r) w z)
      (guardState 14 r (1 + w) z) (guardState 5 r (1 + w) z)
      16 17 refl refl (highFirst r w z) (highSecond r (1 + w) z)

  lowGuard : (r w z : Nat) → r < 256 →
    S.E.Interior (guardState 4 r w z) 2 (18 ∷ 19 ∷ [])
      (guardState 5 r w z)
  lowGuard r w z small =
    S.E.interiorPair (guardState 4 r w z) (guardState 15 r w z)
      (guardState 5 r w z) 18 19 refl refl
      (lowFirst r w z small) (lowSecond r w z)

  highTail : (r w z : Nat) →
    S.E.Tail (guardState 4 (256 + r) w z) 2 (16 ∷ 17 ∷ [])
      (guardState 5 r (1 + w) z)
  highTail r w z = S.E.finishInterior (highGuard r w z) refl

  lowTail : (r w z : Nat) → r < 256 →
    S.E.Tail (guardState 4 r w z) 2 (18 ∷ 19 ∷ [])
      (guardState 5 r w z)
  lowTail r w z small = S.E.finishInterior (lowGuard r w z small) refl


-- Compose all stages of the source-inspected one-add graph fixture.
-- The start control is also a productive loop port: use the completion
-- Tail, not LocalMacro.enter's distinct source-admission premise.
-- No change to the original 20-row table or original rule clock.
module WholeGraphAdd (p q : Nat) where
  lanes : Nat → Nat → Nat → Nat → Nat → Vec Nat 7
  lanes a b c w z = a v∷ b v∷ c v∷ p v∷ q v∷ w v∷ z v∷ v[]

  module Fxt = GraphRestoreFixture (lanes zero zero zero zero zero)
  module E = Fxt.S.E
  module N = Fxt.N

  st : Nat → Nat → Nat → Nat → Nat → Nat → N.State
  st pc a b c w z = pc , lanes a b c w z

  ords : Nat → Nat → List Nat
  ords i zero = suc (suc i) ∷ suc (suc (suc i)) ∷ []
  ords i (suc n) = i ∷ suc i ∷ ords i n

  -- Direct literal selected-event equations for the actual table.
  -- Natural-valued operands and accumulators remain arbitrary.

  captureA : (n b c w z : Nat) →
    E.Interior (st 0 n b c w z)
      (A.double (suc n)) (ords 0 n) (st 1 zero b (n + c) w (n + z))
  captureA zero b c w z =
    E.tick refl refl (E.tick refl refl (E.end _))
  captureA (suc n) b c w z =
    E.tick refl refl (E.tick refl refl
      (subst (λ t → E.Interior (st 0 n b (suc c) w (suc z))
        (A.double (suc n)) (ords 0 n) t)
        (cong₂ (λ x y → (st 1 zero b x w y)) (+-suc n c) (+-suc n z)) (captureA n b (suc c) w (suc z))))

  restoreA : (n a b c w : Nat) →
    E.Interior (st 1 a b c w n)
      (A.double (suc n)) (ords 4 n) (st 2 (n + a) b c w zero)
  restoreA zero a b c w =
    E.tick refl refl (E.tick refl refl (E.end _))
  restoreA (suc n) a b c w =
    E.tick refl refl (E.tick refl refl
      (subst (λ t → E.Interior (st 1 (suc a) b c w n)
        (A.double (suc n)) (ords 4 n) t)
        (cong (λ x → (st 2 x b c w zero)) (+-suc n a)) (restoreA n (suc a) b c w)))

  captureB : (n a c w z : Nat) →
    E.Interior (st 2 a n c w z)
      (A.double (suc n)) (ords 8 n) (st 3 a zero (n + c) w (n + z))
  captureB zero a c w z =
    E.tick refl refl (E.tick refl refl (E.end _))
  captureB (suc n) a c w z =
    E.tick refl refl (E.tick refl refl
      (subst (λ t → E.Interior (st 2 a n (suc c) w (suc z))
        (A.double (suc n)) (ords 8 n) t)
        (cong₂ (λ x y → (st 3 a zero x w y)) (+-suc n c) (+-suc n z)) (captureB n a (suc c) w (suc z))))

  restoreB : (n a b c w : Nat) →
    E.Interior (st 3 a b c w n)
      (A.double (suc n)) (ords 12 n) (st 4 a (n + b) c w zero)
  restoreB zero a b c w =
    E.tick refl refl (E.tick refl refl (E.end _))
  restoreB (suc n) a b c w =
    E.tick refl refl (E.tick refl refl
      (subst (λ t → E.Interior (st 3 a (suc b) c w n)
        (A.double (suc n)) (ords 12 n) t)
        (cong (λ x → (st 4 a x c w zero)) (+-suc n b)) (restoreB n a (suc b) c w)))

  -- Compose the actual first four drains, preserving both operands,
  -- unrelated lanes p/q, and the full sum until the final guard.
  preGuardClock : Nat → Nat → Nat
  preGuardClock a b =
    A.double (suc a) + (A.double (suc a) +
      (A.double (suc b) + A.double (suc b)))

  preGuardWord : Nat → Nat → List Nat
  preGuardWord a b = ords 0 a ++ (ords 4 a ++ (ords 8 b ++ ords 12 b))

  preGuard : (a b : Nat) →
    E.Interior (st 0 a b zero zero zero) (preGuardClock a b)
      (preGuardWord a b) (st 4 a b (b + a) zero zero)
  preGuard a b =
    E.joinInterior
      (subst (λ t → E.Interior (st 0 a b zero zero zero)
        (A.double (suc a)) (ords 0 a) t)
        (cong₂ (λ c z → st 1 zero b c zero z)
          (+-identityʳ a) (+-identityʳ a))
        (captureA a b zero zero zero))
      (E.joinInterior
        (subst (λ t → E.Interior (st 1 zero b a zero a)
          (A.double (suc a)) (ords 4 a) t)
          (cong (λ x → st 2 x b a zero zero) (+-identityʳ a))
          (restoreA a zero b a zero))
        (E.joinInterior
          (subst (λ t → E.Interior (st 2 a b a zero zero)
            (A.double (suc b)) (ords 8 b) t)
            (cong (λ z → st 3 a zero (b + a) zero z) (+-identityʳ b))
            (captureB b a a zero zero))
          (subst (λ t → E.Interior (st 3 a zero (b + a) zero b)
            (A.double (suc b)) (ords 12 b) t)
            (cong (λ y → st 4 a y (b + a) zero zero) (+-identityʳ b))
            (restoreB b a zero (b + a) zero))))

  -- Use the prior exact guard on a chart with the two preserved operands.
  module Operands (a b : Nat) (aByte : a < 256) (bByte : b < 256) where
    module G = GraphRestoreFixture (lanes a b zero zero zero)

    low : b + a < 256 →
      E.Tail (st 0 a b zero zero zero) (preGuardClock a b + 2)
        (preGuardWord a b ++ (18 ∷ 19 ∷ []))
        (st 5 a b (b + a) zero zero)
    low small = E.finishInterior
      (E.joinInterior (preGuard a b) (G.lowGuard (b + a) zero zero small)) refl

    high : (r : Nat) → b + a ≡ 256 + r →
      E.Tail (st 0 a b zero zero zero) (preGuardClock a b + 2)
        (preGuardWord a b ++ (16 ∷ 17 ∷ []))
        (st 5 a b r 1 zero)
    high r eq = E.finishInterior
      (E.joinInterior (preGuard a b)
        (subst (λ x → E.Interior (st 4 a b x zero zero) 2
          (16 ∷ 17 ∷ []) (st 5 a b r 1 zero))
          (sym eq) (G.highGuard r zero zero))) refl

    -- Source-level relation on the full one-add graph chart. Source
    -- state retains both operands and exact result and wrap. The two
    -- unrelated lanes p/q are part of the enclosing relation.
    data Source : Set where
      pending : Source
      complete : Nat → Nat → Source

    status : Source → Status
    status pending = live
    status (complete c w) = halted

    step : Source → Source
    step pending with 256 ≤? b + a
    ... | yes _ = complete ((b + a) ∸ 256) 1
    ... | no _ = complete (b + a) zero
    step (complete c w) = complete c w

    Rel : Source → N.State → Set
    Rel pending v = v ≡ st 0 a b zero zero zero
    Rel (complete c w) v = v ≡ st 5 a b c w zero

    module C = Compose Source N.State step E.scan status Rel

    -- Result source relation paid by the actual composed execution.
    -- This is the one-add graph source model, not the full typed CFG.
    pay : (s : Source) (v : N.State) →
      status s ≡ live → Rel s v → C.Macro s v
    pay (complete c w) v () related
    pay pending .(st 0 a b zero zero zero) gate refl with 256 ≤? b + a
    ... | no small = C.macro (preGuardClock a b + 2)
      (st 5 a b (b + a) zero zero) (E.runTail (low (≰⇒> small))) refl
    ... | yes bound = C.macro (preGuardClock a b + 2)
      (st 5 a b ((b + a) ∸ 256) 1 zero)
      (E.runTail (high ((b + a) ∸ 256)
        (sym (trans (+-comm 256 ((b + a) ∸ 256)) (m∸n+n≡m bound))))) refl

    module History = C.WithLocal pay


-- The wide indexed-address and return-site dispatch use a restoring
-- threshold pair. Specialize the actual sparse numeric delta semantics:
-- consume the threshold at the source port, restore it at the private
-- mid port. The selected first arm still requires the full ordered fibre.
module NumericRestoringGuard (n : Nat) (lane : F.Fin n)
  (source mid target : Nat) where
  module N = NumericTable n
  module L = N.L

  first : Nat → N.Rule
  first k = N.row source mid (N.gain lane k) []

  second : Nat → N.Rule
  second k = N.row mid target [] (N.gain lane k)

  firstExact : (k r : Nat) (xs : Vec Nat n) →
    N.apply (first k) (source , L.put lane (k + r) xs) ≡
    just (mid , L.put lane r xs)
  firstExact zero r xs rewrite N.sameSelf source = refl
  firstExact (suc k) r xs
    rewrite N.sameSelf source | L.getPut lane (suc k + r) xs
          | N.K.consumePlus (suc k) r
          | L.putPut lane (suc k + r) r xs = refl

  firstRefuse : (k r : Nat) (xs : Vec Nat n) → r < k →
    N.apply (first k) (source , L.put lane r xs) ≡ nothing
  firstRefuse zero r xs ()
  firstRefuse (suc k) r xs small
    rewrite N.sameSelf source | L.getPut lane r xs
          | N.K.consumeBelow (suc k) r small = refl

  secondExact : (k r : Nat) (xs : Vec Nat n) →
    N.apply (second k) (mid , L.put lane r xs) ≡
    just (target , L.put lane (k + r) xs)
  secondExact k r xs
    rewrite N.sameSelf mid | N.produceGain lane k [] (L.put lane r xs)
          | L.getPut lane r xs | L.putPut lane r (k + r) xs = refl

  -- The private intermediate's singleton fibre discharges the second
  -- ambient event without assuming an independently selected restore.
  module Ambient (rules : List N.Rule) (boundary : N.State → Bool) where
    module E = Emitted N.State N.Rule N.apply N.sameControl N.miss rules boundary

    restoredPair : (i k r : Nat) (xs : Vec Nat n) →
      boundary (source , L.put lane (k + r) xs) ≡ false →
      boundary (mid , L.put lane r xs) ≡ false →
      N.P.global rules (source , L.put lane (k + r) xs) ≡
        just (i , (mid , L.put lane r xs)) →
      N.P.fibre (mid , L.put lane r xs) (N.P.enumerate zero rules) ≡
        N.P.fibre (mid , L.put lane r xs) ((suc i , second k) ∷ []) →
      E.Interior (source , L.put lane (k + r) xs) 2 (i ∷ suc i ∷ [])
        (target , L.put lane (k + r) xs)
    restoredPair i k r xs inside midInside selected fibre =
      E.interiorPair (source , L.put lane (k + r) xs)
        (mid , L.put lane r xs) (target , L.put lane (k + r) xs)
        i (suc i) inside midInside selected
        (E.originalEvent (mid , L.put lane r xs)
          (target , L.put lane (k + r) xs) ((suc i , second k) ∷ [])
          (suc i) fibre chosen)
      where
      chosen : N.P.scan ((suc i , second k) ∷ []) (mid , L.put lane r xs) ≡
        just (suc i , (target , L.put lane (k + r) xs))
      chosen rewrite secondExact k r xs = refl
