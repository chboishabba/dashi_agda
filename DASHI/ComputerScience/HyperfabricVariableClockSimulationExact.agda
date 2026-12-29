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
import Data.Fin.Properties as FP
import DASHI.ComputerScience.HyperfabricActivationAddressExact as Address
import DASHI.ComputerScience.HyperfabricGuardedAddressExact as Guard
open import Relation.Nullary using (Dec; yes; no)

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

  -- Decidable equality on the actual sparse row representation.
  -- The list comparison preserves order, multiplicity and ordinal.
  listEq : ∀ {X : Set} → ((x y : X) → Dec (x ≡ y)) →
    (xs ys : List X) → Dec (xs ≡ ys)
  listEq eq [] [] = yes refl
  listEq eq [] (y ∷ ys) = no (λ ())
  listEq eq (x ∷ xs) [] = no (λ ())
  listEq eq (x ∷ xs) (y ∷ ys) with eq x y
  ... | no apart = no (λ { refl → apart refl })
  ... | yes refl with listEq eq xs ys
  ...   | no apart = no (λ { refl → apart refl })
  ...   | yes refl = yes refl

  changeEq : (x y : Change) → Dec (x ≡ y)
  changeEq (l , k) (j , m) = changePair l k j m
    where
    changePair : (l : F.Fin n) (k : Nat) (j : F.Fin n) (m : Nat) →
      Dec ((l , k) ≡ (j , m))
    changePair l k j m with l FP.≟ j
    ... | no apart = no (λ e → apart (cong proj₁ e))
    ... | yes refl with k ≟ m
    ...   | no apart = no (λ e → apart (cong proj₂ e))
    ...   | yes refl = yes refl

  rowEq : (x y : Rule) → Dec (x ≡ y)
  rowEq (row q t cs ps) (row q' t' cs' ps') with q ≟ q'
  ... | no apart = no (λ e → apart (cong source e))
  ... | yes refl with t ≟ t'
  ...   | no apart = no (λ e → apart (cong target e))
  ...   | yes refl with listEq changeEq cs cs'
  ...     | no apart = no (λ e → apart (cong consumed e))
  ...     | yes refl with listEq changeEq ps ps'
  ...       | no apart = no (λ e → apart (cong produced e))
  ...       | yes refl = yes refl

  entryEq : (x y : P.Entry) → Dec (x ≡ y)
  entryEq (i , r) (j , s) with i ≟ j
  ... | no apart = no (λ e → apart (cong proj₁ e))
  ... | yes refl with rowEq r s
  ...   | no apart = no (λ e → apart (cong proj₂ e))
  ...   | yes refl = yes refl

  accepted : ∀ {X : Set} → Dec X → Bool
  accepted (yes _) = true
  accepted (no _) = false

  recover : ∀ {X : Set} → (d : Dec X) → accepted d ≡ true → X
  recover (yes x) ok = x
  recover (no absent) ()

  falseEq : (b : Bool) → Dec (b ≡ false)
  falseEq false = yes refl
  falseEq true = no (λ ())

  -- The complete original fibre is independent of the valuation.
  -- Validate it once per active control, not once per numerical state.
  fibreAt : (q : Nat) (xs ys : Vec Nat n) (es : List P.Entry) →
    P.fibre (q , xs) es ≡ P.fibre (q , ys) es
  fibreAt q xs ys [] = refl
  fibreAt q xs ys ((i , r) ∷ es) with same q (source r)
  ... | false = fibreAt q xs ys es
  ... | true = cong ((i , r) ∷_) (fibreAt q xs ys es)

  -- Every product coordinate must be distinct from the consumed lane.
  -- No fabricated second or third coordinate is needed for clear/move.
  data Away (src : F.Fin n) : List Change → Set where
    none : Away src []
    more : ∀ {dst k ds} → (src ≡ dst → ⊥) → Away src ds →
      Away src ((dst , k) ∷ ds)

  away? : (src : F.Fin n) (ds : List Change) → Dec (Away src ds)
  away? src [] = yes none
  away? src ((dst , k) ∷ ds) with src FP.≟ dst
  ... | yes eq = no (λ { (more apart rest) → apart eq })
  ... | no apart with away? src ds
  ...   | no absent = no (λ { (more disjoint rest) → absent rest })
  ...   | yes rest = yes (more apart rest)

  producePut : (src : F.Fin n) (ds : List Change) → Away src ds →
    (x : Nat) (xs : Vec Nat n) →
    produceAll ds (L.put src x xs) ≡ L.put src x (produceAll ds xs)
  producePut src [] none x xs = refl
  producePut src ((dst , k) ∷ ds) (more apart rest) x xs
    rewrite L.getOther src dst apart x xs
          | L.putCommute src dst apart x (k + L.get dst xs) xs =
    producePut src ds rest x (L.put dst (k + L.get dst xs) xs)

  -- Componentwise exact affine gain. Repeated product coordinates
  -- are supported here, although the native drain gate excludes them.
  gainAt : F.Fin n → List Change → Nat
  gainAt l [] = zero
  gainAt l ((dst , k) ∷ ds) with dst FP.≟ l
  ... | yes _ = k + gainAt l ds
  ... | no _ = gainAt l ds

  produceRead : (l : F.Fin n) (ds : List Change) (xs : Vec Nat n) →
    L.get l (produceAll ds xs) ≡ gainAt l ds + L.get l xs
  produceRead l [] xs = refl
  produceRead l ((dst , k) ∷ ds) xs with dst FP.≟ l
  ... | yes refl
    rewrite produceRead l ds (L.put l (k + L.get l xs) xs)
          | L.getPut l (k + L.get l xs) xs =
    trans (sym (+-assoc (gainAt l ds) k (L.get l xs)))
      (cong (_+ L.get l xs) (+-comm (gainAt l ds) k))
  ... | no apart
    rewrite produceRead l ds (L.put dst (k + L.get dst xs) xs)
          | L.getOther dst l apart (k + L.get dst xs) xs = refl

  iterateGain : List Change → Nat → Vec Nat n → Vec Nat n
  iterateGain ds zero xs = xs
  iterateGain ds (suc m) xs = iterateGain ds m (produceAll ds xs)

  iterateRead : (l : F.Fin n) (ds : List Change) (m : Nat) (xs : Vec Nat n) →
    L.get l (iterateGain ds m xs) ≡ m * gainAt l ds + L.get l xs
  iterateRead l ds zero xs = refl
  iterateRead l ds (suc m) xs
    rewrite iterateRead l ds m (produceAll ds xs) | produceRead l ds xs =
    trans (sym (+-assoc (m * gainAt l ds) (gainAt l ds) (L.get l xs)))
      (cong (_+ L.get l xs) (+-comm (m * gainAt l ds) (gainAt l ds)))

  awayZero : (src : F.Fin n) (ds : List Change) → Away src ds →
    gainAt src ds ≡ zero
  awayZero src [] none = refl
  awayZero src ((dst , k) ∷ ds) (more apart rest) with dst FP.≟ src
  ... | yes eq = ⊥-elim (apart (sym eq))
  ... | no _ = awayZero src ds rest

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


-- Exact source-inspected wide Builder fixture: one register, no memory,
-- checkedAdd r0,r0 -> r0, edge to halt, no phi, dense and epochs off.
-- Include the actual unused shared return rows and skeleton auxiliary
-- jump; ordinals are not renumbered to the local checked-add block.
module WideAliasedCheckedAdd (wrap effect : Nat) where
  module N = NumericTable 10

  rules : List N.Rule
  rules =
    N.row 2 4 ([]) ([]) ∷
    N.row 4 3 ([]) ([]) ∷
    N.row 3 5 ([]) ([]) ∷
    N.row 5 1 ([]) ([]) ∷
    N.row 6 8 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 256) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) ∷
    N.row 8 6 ([]) ([]) ∷
    N.row 6 9 ([]) ([]) ∷
    N.row 9 7 ([]) ([]) ∷
    N.row 7 11 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 1) ∷ []) ((F.zero , 1) ∷ []) ∷
    N.row 11 7 ([]) ([]) ∷
    N.row 7 12 ([]) ([]) ∷
    N.row 12 10 ([]) ([]) ∷
    N.row 10 14 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 1) ∷ []) ∷
    N.row 14 10 ([]) ([]) ∷
    N.row 10 15 ([]) ([]) ∷
    N.row 15 13 ([]) ([]) ∷
    N.row 13 17 ([]) ([]) ∷
    N.row 17 16 ([]) ([]) ∷
    N.row 0 19 ([]) ([]) ∷
    N.row 19 18 ([]) ([]) ∷
    N.row 18 21 ((F.zero , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ ((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))) , 1) ∷ []) ∷
    N.row 21 18 ([]) ([]) ∷
    N.row 18 22 ([]) ([]) ∷
    N.row 22 20 ([]) ([]) ∷
    N.row 20 24 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) ((F.zero , 1) ∷ []) ∷
    N.row 24 20 ([]) ([]) ∷
    N.row 20 25 ([]) ([]) ∷
    N.row 25 23 ([]) ([]) ∷
    N.row 23 27 ((F.zero , 1) ∷ []) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ ((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))) , 1) ∷ []) ∷
    N.row 27 23 ([]) ([]) ∷
    N.row 23 28 ([]) ([]) ∷
    N.row 28 26 ([]) ([]) ∷
    N.row 26 30 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) ((F.zero , 1) ∷ []) ∷
    N.row 30 26 ([]) ([]) ∷
    N.row 26 31 ([]) ([]) ∷
    N.row 31 29 ([]) ([]) ∷
    N.row 29 35 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))) , 256) ∷ []) ([]) ∷
    N.row 35 32 ([]) ([]) ∷
    N.row 29 36 ([]) ([]) ∷
    N.row 36 33 ([]) ([]) ∷
    N.row 32 38 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))) , 1) ∷ []) ([]) ∷
    N.row 38 32 ([]) ([]) ∷
    N.row 32 39 ([]) ([]) ∷
    N.row 39 37 ([]) ([]) ∷
    N.row 37 40 ([]) ([]) ∷
    N.row 40 34 ([]) ([]) ∷
    N.row 33 42 ((F.zero , 1) ∷ []) ([]) ∷
    N.row 42 33 ([]) ([]) ∷
    N.row 33 43 ([]) ([]) ∷
    N.row 43 41 ([]) ([]) ∷
    N.row 41 45 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))) , 1) ∷ []) ((F.zero , 1) ∷ []) ∷
    N.row 45 41 ([]) ([]) ∷
    N.row 41 46 ([]) ([]) ∷
    N.row 46 44 ([]) ([]) ∷
    N.row 44 47 ([]) ([]) ∷
    N.row 47 2 ([]) ([]) ∷
    N.row 1 49 (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 3) ∷ []) ([]) ∷
    N.row 49 48 ([]) (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 3) ∷ []) ∷
    []

  boundary : N.State → Bool
  boundary (0 , xs) = true
  boundary (1 , xs) = true
  boundary (34 , xs) = true
  boundary (48 , xs) = true
  boundary _ = false

  module E = Emitted N.State N.Rule N.apply N.sameControl N.miss rules boundary

  st : Nat → Nat → Nat → Nat → N.State
  st pc x w a = pc , (x v∷ wrap v∷ effect v∷ zero v∷ zero v∷ zero v∷
    1 v∷ w v∷ a v∷ zero v∷ v[])

  ords : Nat → Nat → List Nat
  ords i zero = suc (suc i) ∷ suc (suc (suc i)) ∷ []
  ords i (suc n) = i ∷ suc i ∷ ords i n

  capture1 : (n w a : Nat) →
    E.Interior (st 18 n w a)
      (A.double (suc n)) (ords 20 n) (st 20 zero (n + w) (n + a))
  capture1 zero w a = E.tick refl refl (E.tick refl refl (E.end _))
  capture1 (suc n) w a =
    E.tick refl refl (E.tick refl refl
      (subst (λ t → E.Interior (st 18 n (suc w) (suc a))
        (A.double (suc n)) (ords 20 n) t)
        (cong₂ (λ u v → (st 20 zero u v)) (+-suc n w) (+-suc n a))
        (capture1 n (suc w) (suc a))))

  restore1 : (n x a : Nat) →
    E.Interior (st 20 x n a)
      (A.double (suc n)) (ords 24 n) (st 23 (n + x) zero a)
  restore1 zero x a = E.tick refl refl (E.tick refl refl (E.end _))
  restore1 (suc n) x a =
    E.tick refl refl (E.tick refl refl
      (subst (λ t → E.Interior (st 20 (suc x) n a)
        (A.double (suc n)) (ords 24 n) t)
        (cong (λ u → (st 23 u zero a)) (+-suc n x))
        (restore1 n (suc x) a)))

  capture2 : (n w a : Nat) →
    E.Interior (st 23 n w a)
      (A.double (suc n)) (ords 28 n) (st 26 zero (n + w) (n + a))
  capture2 zero w a = E.tick refl refl (E.tick refl refl (E.end _))
  capture2 (suc n) w a =
    E.tick refl refl (E.tick refl refl
      (subst (λ t → E.Interior (st 23 n (suc w) (suc a))
        (A.double (suc n)) (ords 28 n) t)
        (cong₂ (λ u v → (st 26 zero u v)) (+-suc n w) (+-suc n a))
        (capture2 n (suc w) (suc a))))

  restore2 : (n x a : Nat) →
    E.Interior (st 26 x n a)
      (A.double (suc n)) (ords 32 n) (st 29 (n + x) zero a)
  restore2 zero x a = E.tick refl refl (E.tick refl refl (E.end _))
  restore2 (suc n) x a =
    E.tick refl refl (E.tick refl refl
      (subst (λ t → E.Interior (st 26 (suc x) n a)
        (A.double (suc n)) (ords 32 n) t)
        (cong (λ u → (st 29 u zero a)) (+-suc n x))
        (restore2 n (suc x) a)))

  badClear : (n x w : Nat) →
    E.Interior (st 32 x w n)
      (A.double (suc n)) (ords 40 n) (st 37 x w zero)
  badClear zero x w = E.tick refl refl (E.tick refl refl (E.end _))
  badClear (suc n) x w =
    E.tick refl refl (E.tick refl refl
      (badClear n x w))

  okClear : (n w a : Nat) →
    E.Interior (st 33 n w a)
      (A.double (suc n)) (ords 46 n) (st 41 zero w a)
  okClear zero w a = E.tick refl refl (E.tick refl refl (E.end _))
  okClear (suc n) w a =
    E.tick refl refl (E.tick refl refl
      (okClear n w a))

  install : (n x w : Nat) →
    E.Interior (st 41 x w n)
      (A.double (suc n)) (ords 50 n) (st 44 (n + x) w zero)
  install zero x w = E.tick refl refl (E.tick refl refl (E.end _))
  install (suc n) x w =
    E.tick refl refl (E.tick refl refl
      (subst (λ t → E.Interior (st 41 (suc x) w n)
        (A.double (suc n)) (ords 50 n) t)
        (cong (λ u → (st 44 u w zero)) (+-suc n x))
        (install n (suc x) w)))

  preClock : Nat → Nat
  preClock n = A.double (suc n) + (A.double (suc n) +
    (A.double (suc n) + A.double (suc n)))

  preWord : Nat → List Nat
  preWord n = ords 20 n ++ (ords 24 n ++
    (ords 28 n ++ ords 32 n))

  preGuard : (n : Nat) →
    E.Interior (st 18 n zero zero) (preClock n) (preWord n)
      (st 29 n zero (n + n))
  preGuard n =
    E.joinInterior
      (subst (λ t → E.Interior (st 18 n zero zero)
        (A.double (suc n)) (ords 20 n) t)
        (cong₂ (λ w a → st 20 zero w a)
          (+-identityʳ n) (+-identityʳ n)) (capture1 n zero zero))
      (E.joinInterior
        (subst (λ t → E.Interior (st 20 zero n n)
          (A.double (suc n)) (ords 24 n) t)
          (cong (λ x → st 23 x zero n) (+-identityʳ n))
          (restore1 n zero n))
        (E.joinInterior
          (subst (λ t → E.Interior (st 23 n zero n)
            (A.double (suc n)) (ords 28 n) t)
            (cong (λ w → st 26 zero w (n + n)) (+-identityʳ n))
            (capture2 n zero n))
          (subst (λ t → E.Interior (st 26 zero n (n + n))
            (A.double (suc n)) (ords 32 n) t)
            (cong (λ x → st 29 x zero (n + n)) (+-identityʳ n))
            (restore2 n zero (n + n)))))

  lowGuard : (n : Nat) → n + n < 256 →
    E.Interior (st 29 n zero (n + n)) 2
      (38 ∷ 39 ∷ []) (st 33 n zero (n + n))
  lowGuard n small = E.tick refl first (E.tick refl refl (E.end _))
    where
    first : N.P.global rules (st 29 n zero (n + n)) ≡
      just (38 , st 36 n zero (n + n))
    first rewrite N.K.consumeBelow 256 (n + n) small = refl

  highGuard : (n r : Nat) →
    E.Interior (st 29 n zero (256 + r)) 2
      (36 ∷ 37 ∷ []) (st 32 n zero r)
  highGuard n r = E.tick refl first (E.tick refl refl (E.end _))
    where
    first : N.P.global rules (st 29 n zero (256 + r)) ≡
      just (36 , st 35 n zero r)
    first rewrite N.K.consumePlus 256 r = refl

  successExit : (n : Nat) → E.Interior (st 44 n zero zero) 6
    (54 ∷ 55 ∷ 0 ∷ 1 ∷ 2 ∷ 3 ∷ [])
    (st 1 n zero zero)
  successExit n =
    E.tick refl refl (E.tick refl refl (E.tick refl refl
      (E.tick refl refl (E.tick refl refl (E.tick refl refl (E.end _))))))

  faultExit : (n : Nat) → E.Interior (st 37 n zero zero) 2
    (44 ∷ 45 ∷ []) (st 34 n zero zero)
  faultExit n = E.tick refl refl (E.tick refl refl (E.end _))

  lowClock : Nat → Nat
  lowClock n = suc (suc (preClock n +
    (2 + (A.double (suc n) + (A.double (suc (n + n)) + 6)))))

  lowWord : Nat → List Nat
  lowWord n = 18 ∷ 19 ∷ (preWord n ++
    ((38 ∷ 39 ∷ []) ++ (ords 46 n ++
      (ords 50 (n + n) ++
        (54 ∷ 55 ∷ 0 ∷ 1 ∷ 2 ∷ 3 ∷ [])))))

  low : (n : Nat) → n + n < 256 →
    E.LocalMacro (st 0 n zero zero) (lowClock n) (lowWord n)
      (st 1 (n + n) zero zero)
  low n small = E.enterInterior refl refl
    (E.tick refl refl
      (E.joinInterior (preGuard n)
        (E.joinInterior (lowGuard n small)
          (E.joinInterior (okClear n zero (n + n))
            (E.joinInterior
              (subst (λ t → E.Interior (st 41 zero zero (n + n))
                (A.double (suc (n + n))) (ords 50 (n + n)) t)
                (cong (λ x → st 44 x zero zero) (+-identityʳ (n + n)))
                (install (n + n) zero zero))
              (successExit (n + n))))))) refl

  highClock : Nat → Nat → Nat
  highClock n r = suc (suc (preClock n + (2 + (A.double (suc r) + 2))))

  highWord : Nat → Nat → List Nat
  highWord n r = 18 ∷ 19 ∷ (preWord n ++
    ((36 ∷ 37 ∷ []) ++ (ords 40 r ++ (44 ∷ 45 ∷ []))))

  high : (n r : Nat) → n + n ≡ 256 + r →
    E.LocalMacro (st 0 n zero zero) (highClock n r) (highWord n r)
      (st 34 n zero zero)
  high n r eq = E.enterInterior refl refl
    (E.tick refl refl
      (E.joinInterior (preGuard n)
        (E.joinInterior
          (subst (λ x → E.Interior (st 29 n zero x) 2
            (36 ∷ 37 ∷ []) (st 32 n zero r))
            (sym eq) (highGuard n r))
          (E.joinInterior (badClear r n zero) (faultExit n))))) refl

  haltExact : (n : Nat) → E.LocalMacro (st 1 n zero zero) zero []
    (st 1 n zero zero)
  haltExact n = E.zeroBoundary refl refl

  -- Full restricted checked-add/halt source model. The public wrap and
  -- effect lanes are retained, including in the atomic overflow case.
  data Source : Set where
    pending : Nat → Source
    atHalt : Nat → Source
    overflowed : Nat → Source
    finished : Nat → Source

  status : Source → Status
  status (pending n) = live
  status (atHalt n) = live
  status (overflowed n) = trapped
  status (finished n) = halted

  step : Source → Source
  step (pending n) with 256 ≤? n + n
  ... | yes _ = overflowed n
  ... | no _ = atHalt (n + n)
  step (atHalt n) = finished n
  step (overflowed n) = overflowed n
  step (finished n) = finished n

  Rel : Source → N.State → Set
  Rel (pending n) v = (n < 256) × (v ≡ st 0 n zero zero)
  Rel (atHalt n) v = (n < 256) × (v ≡ st 1 n zero zero)
  Rel (overflowed n) v = (n < 256) × (v ≡ st 34 n zero zero)
  Rel (finished n) v = (n < 256) × (v ≡ st 1 n zero zero)

  module C = Compose Source N.State step E.scan status Rel

  pay : (s : Source) (v : N.State) → status s ≡ live → Rel s v → C.Macro s v
  pay (pending n) .(st 0 n zero zero) gate (byte , refl) with 256 ≤? n + n
  ... | no small = C.macro (lowClock n) (st 1 (n + n) zero zero)
    (E.runMacro (low n (≰⇒> small))) (≰⇒> small , refl)
  ... | yes bound = C.macro (highClock n ((n + n) ∸ 256)) (st 34 n zero zero)
    (E.runMacro (high n ((n + n) ∸ 256)
      (sym (trans (+-comm 256 ((n + n) ∸ 256)) (m∸n+n≡m bound))))) (byte , refl)
  pay (atHalt n) .(st 1 n zero zero) gate (byte , refl) =
    C.macro zero (st 1 n zero zero) (E.runMacro (haltExact n)) (byte , refl)
  pay (overflowed n) v () related
  pay (finished n) v () related

  module History = C.WithLocal pay


-- Lift the actual generation digit traces into the same original
-- ambient Interior owner as drains and guards. Each supplied stage
-- must already be a complete original ordered event path, including
-- its scratch effects; neither selected ordinal nor scalar endpoint
-- alone suffices. Concrete emitter stage discharge remains separate.
module GenerationAmbient (V R : Set) (apply : R → V → Maybe V)
  (sameControl : V → R → Bool)
  (miss : (v : V) (r : R) → sameControl v r ≡ false → apply r v ≡ nothing)
  (rules : List R) (boundary : V → Bool) where

  module E = Emitted V R apply sameControl miss rules boundary
  module G = A.GenerationWord

  Path : V → V → Set
  Path v w = Σ Nat (λ n → Σ (List Nat) (λ os → E.Interior v n os w))

  emptyPath : (v : V) → Path v v
  emptyPath v = zero , ([] , E.end v)

  joinPath : ∀ {v w t} → Path v w → Path w t → Path v t
  joinPath (n , (os , p)) (m , (ps , q)) =
    (n + m) , ((os ++ ps) , E.joinInterior p q)

  module Pop (loop : Nat → Nat → V) (exit : Nat → Nat → V)
    (bitStage : (rank acc rest : Nat) (b : G.Bit) →
      G.T.pop rank ≡ (rest , G.trit b) →
      Path (loop rank acc) (loop rest (G.B.push acc (G.bit b))))
    (delimiterStage : (rank acc rest : Nat) →
      G.T.pop rank ≡ (rest , zero) →
      Path (loop rank acc) (exit rest acc)) where

    liftTrace : ∀ {rank acc rest value} →
      G.PopTrace rank acc rest value → Path (loop rank acc) (exit rest value)
    liftTrace (G.delimiter {rank} {acc} {rest} eq) =
      delimiterStage rank acc rest eq
    liftTrace (G.digit {rank} {rest} {acc} b eq tail) =
      joinPath (bitStage rank acc rest b eq) (liftTrace tail)

    exactNatural : (rank g : Nat) →
      Path (loop (G.packNatural rank g) zero) (exit rank g)
    exactNatural rank g = liftTrace (G.naturalRoundtrip rank g)

  module Push (loop : Nat → Nat → V) (exit : Nat → V)
    (bitStage : (rank g rest : Nat) (b : G.Bit) →
      (Σ Nat (λ n → g ≡ suc n)) →
      G.B.pop g ≡ (rest , G.bit b) →
      Path (loop rank g) (loop (G.T.push rank (G.trit b)) rest))
    (zeroStage : (rank : Nat) → Path (loop rank zero) (exit rank)) where

    liftTrace : ∀ {rank g result} →
      G.PushTrace rank g result → Path (loop rank g) (exit result)
    liftTrace (G.stopped {rank}) = zeroStage rank
    liftTrace (G.pushed {rank} {g} {rest} b positive eq tail) =
      joinPath (bitStage rank g rest b positive eq) (liftTrace tail)

    exactNatural : (rank g : Nat) →
      Path (loop (G.T.push rank zero) g) (exit (G.packNatural rank g))
    exactNatural rank g = liftTrace (G.naturalPush rank g)


-- The actual four-row emitter contract, over arbitrary finite valuation
-- lanes and arbitrary ambient table. The three complete fibres are
-- certified once at an anchor valuation; they transport to ALL vectors.
-- Unlike the earlier Three chart this handles clear on a one-lane
-- carrier, moves on two lanes, and capture on three or more lanes.
module UniformNumericDrain (n k : Nat) (src : F.Fin n) where
  module N = NumericTable n
  module L = N.L

  module Block (gains : List N.Change) (apart : N.Away src gains)
    (loop taken leaving done offset : Nat)
    (rules : List N.Rule) (isBoundary : Nat → Bool)
    (anchor : Vec Nat n) where

    amount : Nat
    amount = suc k

    take : N.Rule
    take = N.row loop taken ((src , amount) ∷ []) gains
    back : N.Rule
    back = N.row taken loop [] []
    fallback : N.Rule
    fallback = N.row loop leaving [] []
    leave : N.Rule
    leave = N.row leaving done [] []

    module E = Emitted N.State N.Rule N.apply N.sameControl N.miss
      rules (λ s → isBoundary (proj₁ s))

    loopEntries takenEntries leavingEntries : List N.P.Entry
    loopEntries = (offset , take) ∷ (suc (suc offset) , fallback) ∷ []
    takenEntries = (suc offset , back) ∷ []
    leavingEntries = (suc (suc (suc offset)) , leave) ∷ []

    record Certificate : Set where
      constructor certificate
      field
        loopFibre : N.P.fibre (loop , anchor) (N.P.enumerate zero rules) ≡ loopEntries
        takenFibre : N.P.fibre (taken , anchor) (N.P.enumerate zero rules) ≡ takenEntries
        leavingFibre : N.P.fibre (leaving , anchor) (N.P.enumerate zero rules) ≡ leavingEntries
        loopPrivate : isBoundary loop ≡ false
        takenPrivate : isBoundary taken ≡ false
        leavingPrivate : isBoundary leaving ≡ false
    open Certificate public

    -- A total decision procedure on arbitrary concrete table data.
    -- A rejected field refutes the whole certificate, not just a sample.
    decide : Dec Certificate
    decide with N.listEq N.entryEq
      (N.P.fibre (loop , anchor) (N.P.enumerate zero rules)) loopEntries
    ... | no absent = no (λ cert → absent (loopFibre cert))
    ... | yes l with N.listEq N.entryEq
      (N.P.fibre (taken , anchor) (N.P.enumerate zero rules)) takenEntries
    ...   | no absent = no (λ cert → absent (takenFibre cert))
    ...   | yes t with N.listEq N.entryEq
      (N.P.fibre (leaving , anchor) (N.P.enumerate zero rules)) leavingEntries
    ...     | no absent = no (λ cert → absent (leavingFibre cert))
    ...     | yes e with N.falseEq (isBoundary loop)
    ...       | no absent = no (λ cert → absent (loopPrivate cert))
    ...       | yes lp with N.falseEq (isBoundary taken)
    ...         | no absent = no (λ cert → absent (takenPrivate cert))
    ...         | yes tp with N.falseEq (isBoundary leaving)
    ...           | no absent = no (λ cert → absent (leavingPrivate cert))
    ...           | yes ep = yes (certificate l t e lp tp ep)

    module Checked (cert : Certificate) where

      scanAt : (q : Nat) (xs : Vec Nat n) (entries : List N.P.Entry) →
        N.P.fibre (q , anchor) (N.P.enumerate zero rules) ≡ entries →
        N.P.global rules (q , xs) ≡ N.P.scan entries (q , xs)
      scanAt q xs entries eq =
        sym (N.P.materializedExact rules (q , xs) entries
          (sym (trans (N.fibreAt q xs anchor (N.P.enumerate zero rules)) eq)))

      takeLocal : (rest : Nat) (xs : Vec Nat n) →
        N.P.scan loopEntries (loop , L.put src (amount + rest) xs) ≡
          just (offset , (taken , L.put src rest (N.produceAll gains xs)))
      takeLocal rest xs
        rewrite N.sameSelf loop | L.getPut src (amount + rest) xs
              | N.K.consumePlus amount rest
              | L.putPut src (amount + rest) rest xs
              | N.producePut src gains apart rest xs = refl

      takeEvent : (rest : Nat) (xs : Vec Nat n) →
        N.P.global rules (loop , L.put src (amount + rest) xs) ≡
          just (offset , (taken , L.put src rest (N.produceAll gains xs)))
      takeEvent rest xs =
        trans (scanAt loop (L.put src (amount + rest) xs) loopEntries (loopFibre cert))
          (takeLocal rest xs)

      backEvent : (xs : Vec Nat n) →
        N.P.global rules (taken , xs) ≡ just (suc offset , (loop , xs))
      backEvent xs =
        trans (scanAt taken xs takenEntries (takenFibre cert)) local
        where
        local : N.P.scan takenEntries (taken , xs) ≡ just (suc offset , (loop , xs))
        local rewrite N.sameSelf taken = refl

      fallbackLocal : (r : Nat) (xs : Vec Nat n) → r < amount →
        N.P.scan loopEntries (loop , L.put src r xs) ≡
          just (suc (suc offset) , (leaving , L.put src r xs))
      fallbackLocal r xs small
        rewrite N.sameSelf loop | L.getPut src r xs
              | N.K.consumeBelow amount r small | N.sameSelf loop = refl

      fallbackEvent : (r : Nat) (xs : Vec Nat n) → r < amount →
        N.P.global rules (loop , L.put src r xs) ≡
          just (suc (suc offset) , (leaving , L.put src r xs))
      fallbackEvent r xs small =
        trans (scanAt loop (L.put src r xs) loopEntries (loopFibre cert))
          (fallbackLocal r xs small)

      leaveEvent : (xs : Vec Nat n) →
        N.P.global rules (leaving , xs) ≡ just (suc (suc (suc offset)) , (done , xs))
      leaveEvent xs =
        trans (scanAt leaving xs leavingEntries (leavingFibre cert)) local
        where
        local : N.P.scan leavingEntries (leaving , xs) ≡
          just (suc (suc (suc offset)) , (done , xs))
        local rewrite N.sameSelf leaving = refl

      ordinals : Nat → List Nat
      ordinals zero = suc (suc offset) ∷ suc (suc (suc offset)) ∷ []
      ordinals (suc m) = offset ∷ suc offset ∷ ordinals m

      -- The native maximal drain, with its original ordinal word and
      -- exact clock, is now proved for every ambient valuation.
      exact : (m r : Nat) (xs : Vec Nat n) → r < amount →
        E.Interior (loop , L.put src (m * amount + r) xs)
          (A.double (suc m)) (ordinals m)
          (done , L.put src r (N.iterateGain gains m xs))
      exact zero r xs small =
        E.tick (loopPrivate cert) (fallbackEvent r xs small)
          (E.tick (leavingPrivate cert) (leaveEvent (L.put src r xs)) (E.end _))
      exact (suc m) r xs small rewrite +-assoc amount (m * amount) r =
        E.tick (loopPrivate cert) (takeEvent (m * amount + r) xs)
          (E.tick (takenPrivate cert)
            (backEvent (L.put src (m * amount + r) (N.produceAll gains xs)))
            (exact m r (N.produceAll gains xs) small))

      -- A coordinate not consumed by the drain has the closed affine
      -- endpoint, not just an equality of projected local states.
      endpointRead : (l : F.Fin n) → (src ≡ l → ⊥) →
        (m r : Nat) (xs : Vec Nat n) →
        L.get l (L.put src r (N.iterateGain gains m xs)) ≡
          m * N.gainAt l gains + L.get l xs
      endpointRead l disjoint m r xs =
        trans (L.getOther src l disjoint r (N.iterateGain gains m xs))
          (N.iterateRead l gains m xs)

      residualExact : (m r : Nat) (xs : Vec Nat n) →
        L.get src (L.put src r (N.iterateGain gains m xs)) ≡ r
      residualExact m r xs = L.getPut src r (N.iterateGain gains m xs)

-- Every actual drain block in the inspected CheckedAdd table has an
-- inhabited uniform certificate. No per-valuation selection premise.
module CheckedAddUniformStages where
  module Base = WideAliasedCheckedAdd zero zero
  module N = Base.N
  anchor : Vec Nat 10
  anchor = proj₂ (Base.st zero zero zero zero)
  privatePort : Nat → Bool
  privatePort q = Base.boundary (q , anchor)

  module D4 = UniformNumericDrain 10 255 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))
  module B4 = D4.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ []) (N.more (λ ()) N.none) 6 8 9 7 4
    Base.rules privatePort anchor
  certificate4 : B4.Certificate
  certificate4 = N.recover B4.decide refl
  module Stage4 = B4.Checked certificate4

  module D8 = UniformNumericDrain 10 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))
  module B8 = D8.Block ((F.zero , 1) ∷ []) (N.more (λ ()) N.none) 7 11 12 10 8
    Base.rules privatePort anchor
  certificate8 : B8.Certificate
  certificate8 = N.recover B8.decide refl
  module Stage8 = B8.Checked certificate8

  module D12 = UniformNumericDrain 10 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))
  module B12 = D12.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) , 1) ∷ []) (N.more (λ ()) N.none) 10 14 15 13 12
    Base.rules privatePort anchor
  certificate12 : B12.Certificate
  certificate12 = N.recover B12.decide refl
  module Stage12 = B12.Checked certificate12

  module D20 = UniformNumericDrain 10 0 F.zero
  module B20 = D20.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ ((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))) , 1) ∷ []) (N.more (λ ()) (N.more (λ ()) N.none)) 18 21 22 20 20
    Base.rules privatePort anchor
  certificate20 : B20.Certificate
  certificate20 = N.recover B20.decide refl
  module Stage20 = B20.Checked certificate20

  module D24 = UniformNumericDrain 10 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))
  module B24 = D24.Block ((F.zero , 1) ∷ []) (N.more (λ ()) N.none) 20 24 25 23 24
    Base.rules privatePort anchor
  certificate24 : B24.Certificate
  certificate24 = N.recover B24.decide refl
  module Stage24 = B24.Checked certificate24

  module D28 = UniformNumericDrain 10 0 F.zero
  module B28 = D28.Block (((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) , 1) ∷ ((F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))) , 1) ∷ []) (N.more (λ ()) (N.more (λ ()) N.none)) 23 27 28 26 28
    Base.rules privatePort anchor
  certificate28 : B28.Certificate
  certificate28 = N.recover B28.decide refl
  module Stage28 = B28.Checked certificate28

  module D32 = UniformNumericDrain 10 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))))
  module B32 = D32.Block ((F.zero , 1) ∷ []) (N.more (λ ()) N.none) 26 30 31 29 32
    Base.rules privatePort anchor
  certificate32 : B32.Certificate
  certificate32 = N.recover B32.decide refl
  module Stage32 = B32.Checked certificate32

  module D40 = UniformNumericDrain 10 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))
  module B40 = D40.Block ([]) N.none 32 38 39 37 40
    Base.rules privatePort anchor
  certificate40 : B40.Certificate
  certificate40 = N.recover B40.decide refl
  module Stage40 = B40.Checked certificate40

  module D46 = UniformNumericDrain 10 0 F.zero
  module B46 = D46.Block ([]) N.none 33 42 43 41 46
    Base.rules privatePort anchor
  certificate46 : B46.Certificate
  certificate46 = N.recover B46.decide refl
  module Stage46 = B46.Checked certificate46

  module D50 = UniformNumericDrain 10 0 (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))))
  module B50 = D50.Block ((F.zero , 1) ∷ []) (N.more (λ ()) N.none) 41 45 46 44 50
    Base.rules privatePort anchor
  certificate50 : B50.Certificate
  certificate50 = N.recover B50.decide refl
  module Stage50 = B50.Checked certificate50



-- Actual ordered guard arm effects, with a complete numeric dispatch
-- fibre and a singleton intermediate. Handles restoring indexed guards,
-- consuming checked-add/site/generation arms and default threshold 0.
-- Thresholds may be separated by arbitrarily many original action rows.
module UniformNumericGuard (n : Nat) (lane : F.Fin n) (dispatch : Nat)
  (rules : List (NumericTable.Rule n)) (anchor : Vec Nat n)
  (isBoundary : Nat → Bool) where
  module N = NumericTable n
  module L = N.L
  module E = Emitted N.State N.Rule N.apply N.sameControl N.miss
    rules (λ s → isBoundary (proj₁ s))

  record Arm : Set where
    constructor arm
    field
      ordinal threshold middle target : Nat
      extra : List N.Change
      restore : Bool
  open Arm public

  first : Arm → N.Rule
  first a = N.row dispatch (middle a) (N.gain lane (threshold a)) (extra a)

  restoration : Arm → List N.Change
  restoration a with restore a
  ... | false = []
  ... | true = N.gain lane (threshold a)

  second : Arm → N.Rule
  second a = N.row (middle a) (target a) [] (restoration a)

  entries : List Arm → List N.P.Entry
  entries [] = []
  entries (a ∷ as) = (ordinal a , first a) ∷ entries as

  midValue : Arm → Nat → Vec Nat n → Vec Nat n
  midValue a r xs = N.produceAll (extra a) (L.put lane r xs)

  resultValue : Arm → Nat → Vec Nat n → Vec Nat n
  resultValue a r xs = N.produceAll (restoration a) (midValue a r xs)

  firstExact : (a : Arm) (r : Nat) (xs : Vec Nat n) →
    N.apply (first a) (dispatch , L.put lane (threshold a + r) xs) ≡
      just (middle a , midValue a r xs)
  firstExact (arm i zero m t ds restore) r xs
    rewrite N.sameSelf dispatch = refl
  firstExact (arm i (suc k) m t ds restore) r xs
    rewrite N.sameSelf dispatch | L.getPut lane (suc k + r) xs
          | N.K.consumePlus (suc k) r | L.putPut lane (suc k + r) r xs = refl

  firstRefuse : (a : Arm) (x : Nat) (xs : Vec Nat n) → x < threshold a →
    N.apply (first a) (dispatch , L.put lane x xs) ≡ nothing
  firstRefuse (arm i zero m t ds restore) x xs ()
  firstRefuse (arm i (suc k) m t ds restore) x xs small
    rewrite N.sameSelf dispatch | L.getPut lane x xs
          | N.K.consumeBelow (suc k) x small = refl

  secondExact : (a : Arm) (r : Nat) (xs : Vec Nat n) →
    N.apply (second a) (middle a , midValue a r xs) ≡
      just (target a , resultValue a r xs)
  secondExact a r xs rewrite N.sameSelf (middle a) = refl

  -- Earlier-arm exclusions are arithmetic inequalities, not assumed
  -- selected events. Nonconsecutive original ordinals remain intact.
  data Earlier (x : Nat) : List Arm → Set where
    done : Earlier x []
    skip : ∀ {a as} → x < threshold a → Earlier x as → Earlier x (a ∷ as)

  -- Constructive first applicable arm, with original prefix, suffix,
  -- exact residual and proof of all prior exclusions. No search over
  -- numerical valuations or assumed selected event is needed.
  data Selection (x : Nat) : List Arm → Set where
    refused : ∀ {as} → Earlier x as → Selection x as
    chosen : (pre : List Arm) (a : Arm) (post : List Arm) (r : Nat) →
      Earlier x pre → x ≡ threshold a + r →
      Selection x (pre ++ (a ∷ post))

  select : (x : Nat) (as : List Arm) → Selection x as
  select x [] = refused done
  select x (a ∷ as) with threshold a ≤? x
  ... | yes enough =
    chosen [] a as (x ∸ threshold a) done
      (sym (trans (+-comm (threshold a) (x ∸ threshold a))
        (m∸n+n≡m enough)))
  ... | no short with select x as
  ...   | refused earlier = refused (skip (≰⇒> short) earlier)
  ...   | chosen pre b post r earlier eq =
    chosen (a ∷ pre) b post r (skip (≰⇒> short) earlier) eq

  selectedLocal : (pre : List Arm) (a : Arm) (post : List Arm)
    (r : Nat) (xs : Vec Nat n) → Earlier (threshold a + r) pre →
    N.P.scan (entries pre ++ entries (a ∷ post))
      (dispatch , L.put lane (threshold a + r) xs) ≡
      just (ordinal a , (middle a , midValue a r xs))
  selectedLocal [] a post r xs done rewrite firstExact a r xs = refl
  selectedLocal (b ∷ bs) a post r xs (skip small rest)
    rewrite firstRefuse b (threshold a + r) xs small =
    selectedLocal bs a post r xs rest

  module Selected (pre : List Arm) (a : Arm) (post : List Arm) where
    dispatchEntries : List N.P.Entry
    dispatchEntries = entries pre ++ entries (a ∷ post)

    middleEntries : List N.P.Entry
    middleEntries = (suc (ordinal a) , second a) ∷ []

    record Certificate : Set where
      constructor certificate
      field
        complete : N.P.fibre (dispatch , anchor) (N.P.enumerate zero rules) ≡ dispatchEntries
        singleton : N.P.fibre (middle a , anchor) (N.P.enumerate zero rules) ≡ middleEntries
        middlePrivate : isBoundary (middle a) ≡ false
    open Certificate public

    decide : Dec Certificate
    decide with N.listEq N.entryEq
      (N.P.fibre (dispatch , anchor) (N.P.enumerate zero rules)) dispatchEntries
    ... | no absent = no (λ c → absent (complete c))
    ... | yes d with N.listEq N.entryEq
      (N.P.fibre (middle a , anchor) (N.P.enumerate zero rules)) middleEntries
    ...   | no absent = no (λ c → absent (singleton c))
    ...   | yes m with N.falseEq (isBoundary (middle a))
    ...     | no absent = no (λ c → absent (middlePrivate c))
    ...     | yes p = yes (certificate d m p)

    module Checked (cert : Certificate) where
      firstEvent : (r : Nat) (xs : Vec Nat n) → Earlier (threshold a + r) pre →
        N.P.global rules (dispatch , L.put lane (threshold a + r) xs) ≡
          just (ordinal a , (middle a , midValue a r xs))
      firstEvent r xs earlier =
        trans (sym (N.P.materializedExact rules
          (dispatch , L.put lane (threshold a + r) xs) dispatchEntries
          (sym (trans (N.fibreAt dispatch (L.put lane (threshold a + r) xs)
            anchor (N.P.enumerate zero rules)) (complete cert)))))
          (selectedLocal pre a post r xs earlier)

      secondEvent : (r : Nat) (xs : Vec Nat n) →
        N.P.global rules (middle a , midValue a r xs) ≡
          just (suc (ordinal a) , (target a , resultValue a r xs))
      secondEvent r xs =
        trans (sym (N.P.materializedExact rules (middle a , midValue a r xs)
          middleEntries (sym (trans (N.fibreAt (middle a) (midValue a r xs)
            anchor (N.P.enumerate zero rules)) (singleton cert))))) local
        where
        local : N.P.scan middleEntries (middle a , midValue a r xs) ≡
          just (suc (ordinal a) , (target a , resultValue a r xs))
        local rewrite secondExact a r xs = refl

      exact : (r : Nat) (xs : Vec Nat n) → Earlier (threshold a + r) pre →
        isBoundary dispatch ≡ false →
        E.Interior (dispatch , L.put lane (threshold a + r) xs)
          2 (ordinal a ∷ suc (ordinal a) ∷ [])
          (target a , resultValue a r xs)
      exact r xs earlier privateDispatch =
        E.tick privateDispatch (firstEvent r xs earlier)
          (E.tick (middlePrivate cert) (secondEvent r xs) (E.end _))

      -- A source admission guard is also valid at an original boundary;
      -- only its second microstate must be private.
      sourcePair : (r : Nat) (xs : Vec Nat n) → Earlier (threshold a + r) pre →
        isBoundary dispatch ≡ true → isBoundary (target a) ≡ true →
        E.LocalMacro (dispatch , L.put lane (threshold a + r) xs)
          2 (ordinal a ∷ suc (ordinal a) ∷ [])
          (target a , resultValue a r xs)
      sourcePair r xs earlier entry exit =
        E.enterInterior entry (firstEvent r xs earlier)
          (E.tick (middlePrivate cert) (secondEvent r xs) (E.end _)) exit
