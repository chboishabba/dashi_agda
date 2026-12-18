module DASHI.ComputerScience.HyperfabricUniversalHistoryExact where

-- Reuse: TypedHyperfabricCore (DASHI; sheaf-like stalks/restrictions
-- calibrated to Duta, Cassara, Silvestri, Lio, arXiv:2309.17116);
-- StratifiedResolutionTowerExact (Mac Lane; Goresky/MacPherson calibration).
-- Counter-machine universality is classical Minsky (1967), not a new
-- DASHI priority claim. This module constructs a concrete local transition
-- geometry and a whole-history weld, not a proof of the external theorem.
-- No postulates, termination override, or bounded-run divergence promotion.

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.Reasoning.TypedHyperfabricCore as HF
import DASHI.Foundations.StratifiedResolutionTowerExact as Tower
import DASHI.ComputerScience.TinyRadixNeutralRegisterMachineExact as Tiny

------------------------------------------------------------------------
-- Time is an incidence index, not an execution fuel ceiling.
-- Each edge glues its source transported through step to its target.
------------------------------------------------------------------------

module History (S : Set) (step : S → S) where

  data Touch : Nat → Nat → Set where
    before : (n : Nat) → Touch n n
    after  : (n : Nat) → Touch (suc n) n

  transport : ∀ {v e} → Touch v e → S → S
  transport (before n) x = step x
  transport (after n) x = x

  fabric : HF.TypedHyperfabric Nat Nat
  fabric = record
    { vertexStalk = λ _ → S
    ; edgeStalk = λ _ → S
    ; incidence = Touch
    ; restrict = transport
    ; edgeProvenance = λ _ → "ordered computational transition" ∷ []
    ; edgeSalience = λ _ → 1
    ; fabricLabel = "time-indexed computational hyperfabric"
    }

  Section : Set₁
  Section = HF.GlobalSection fabric

  pathSection : (path : Nat → S) →
    ((n : Nat) → step (path n) ≡ path (suc n)) → Section
  pathSection path law = record
    { vertexValue = path
    ; edgeValue = λ n → path (suc n)
    ; compatible = glue
    ; sectionReceipt = "all time incidences commute"
    }
    where
    glue : ∀ {v e} (m : Touch v e) →
      transport m (path v) ≡ path (suc e)
    glue (before n) = law n
    glue (after n) = refl

  sectionStep : (section : Section) (n : Nat) →
    step (HF.vertexValue section n) ≡ HF.vertexValue section (suc n)
  sectionStep section n =
    trans (HF.compatible section (before n))
          (sym (HF.compatible section (after n)))

  orbit : S → Nat → S
  orbit seed zero = seed
  orbit seed (suc n) = step (orbit seed n)

  seedSection : S → Section
  seedSection seed = pathSection (orbit seed) (λ _ → refl)

  -- Backward: every compatible section is the orbit of its initial stalk,
  -- pointwise, not by assuming function extensionality.
  sectionDetermined : (section : Section) (n : Nat) →
    HF.vertexValue section n ≡ orbit (HF.vertexValue section zero) n
  sectionDetermined section zero = refl
  sectionDetermined section (suc n) =
    trans (sym (sectionStep section n))
          (cong step (sectionDetermined section n))

  data Prefix : Nat → Set where
    first : S → Prefix zero
    snoc : ∀ {n} → Prefix n → S → Prefix (suc n)

  last : ∀ {n} → Prefix n → S
  last (first x) = x
  last (snoc p x) = x

  Valid : ∀ {n} → Prefix n → Set
  Valid (first x) = ⊤
  Valid (snoc p x) = Valid p × (step (last p) ≡ x)

  CheckedPrefix : Nat → Set
  CheckedPrefix n = Σ (Prefix n) Valid

  drop : ∀ {n} → CheckedPrefix (suc n) → CheckedPrefix n
  drop (snoc p x , (valid , eq)) = p , valid

  prefixTower : Tower.ResolutionTower
  prefixTower = record { Carrier = CheckedPrefix ; project = drop }

  rawPrefix : (Nat → S) → (n : Nat) → Prefix n
  rawPrefix path zero = first (path zero)
  rawPrefix path (suc n) = snoc (rawPrefix path n) (path (suc n))

  rawLast : (path : Nat → S) (n : Nat) →
    last (rawPrefix path n) ≡ path n
  rawLast path zero = refl
  rawLast path (suc n) = refl

  validRaw : (path : Nat → S) →
    (law : (n : Nat) → step (path n) ≡ path (suc n)) →
    (n : Nat) → Valid (rawPrefix path n)
  validRaw path law zero = tt
  validRaw path law (suc n) =
    validRaw path law n ,
    trans (cong step (rawLast path n)) (law n)

  checkedAt : Section → (n : Nat) → CheckedPrefix n
  checkedAt section n =
    rawPrefix (HF.vertexValue section) n ,
    validRaw (HF.vertexValue section) (sectionStep section) n

  enclose : Section → Tower.InverseLimitPoint prefixTower
  enclose section = Tower.inverseLimitPoint (checkedAt section) (λ _ → refl)

  pointAt : Tower.InverseLimitPoint prefixTower → Nat → S
  pointAt point n = last (proj₁ (Tower.atResolution point n))

  finalEdge : ∀ {n} (p : CheckedPrefix (suc n)) →
    step (last (proj₁ (drop p))) ≡ last (proj₁ p)
  finalEdge (snoc p x , (valid , eq)) = eq

  pointStep : (point : Tower.InverseLimitPoint prefixTower) (n : Nat) →
    step (pointAt point n) ≡ pointAt point (suc n)
  pointStep point n =
    trans (cong step (sym (cong (λ p → last (proj₁ p))
                                  (Tower.coherent point n))))
          (finalEdge (Tower.atResolution point (suc n)))

  reopen : Tower.InverseLimitPoint prefixTower → Section
  reopen point = pathSection (pointAt point) (pointStep point)

  reopenEncloseAt : (section : Section) (n : Nat) →
    HF.vertexValue (reopen (enclose section)) n ≡ HF.vertexValue section n
  reopenEncloseAt section n = rawLast (HF.vertexValue section) n

  -- The reverse round trip preserves the COMPLETE raw finite prefix, not
  -- just its endpoint. Proof/receipt identity is intentionally not asserted.
  rawSplit : ∀ {n} (p : CheckedPrefix (suc n)) →
    snoc (proj₁ (drop p)) (last (proj₁ p)) ≡ proj₁ p
  rawSplit (snoc p x , (valid , eq)) = refl

  encloseReopenPrefix : (point : Tower.InverseLimitPoint prefixTower)
    (n : Nat) →
    rawPrefix (pointAt point) n ≡ proj₁ (Tower.atResolution point n)
  encloseReopenPrefix point zero with Tower.atResolution point zero
  ... | first x , valid = refl
  encloseReopenPrefix point (suc n) =
    trans
      (cong (λ p → snoc p (pointAt point (suc n)))
        (trans (encloseReopenPrefix point n)
          (sym (cong proj₁ (Tower.coherent point n)))))
      (rawSplit (Tower.atResolution point (suc n)))

------------------------------------------------------------------------
-- Partial dynamics: a stopped marker is absorbed, not an active step.
-- Every input has an enclosure, without deciding if it ever stops.
------------------------------------------------------------------------

module Partial (S : Set) (advance : S → Maybe S) where

  liftStep : Maybe S → Maybe S
  liftStep nothing = nothing
  liftStep (just x) = advance x

  module H = History (Maybe S) liftStep

  at : S → Nat → Maybe S
  at seed = H.orbit (just seed)

  whole : S → Tower.InverseLimitPoint H.prefixTower
  whole seed = H.enclose (H.seedSection (just seed))

  Halts : S → Set
  Halts seed = Σ Nat (λ n → at seed n ≡ nothing)

  Diverges : S → Set
  Diverges seed = (n : Nat) → Σ S (λ x → at seed n ≡ just x)

  justNotNothing : ∀ {x : S} → just x ≡ nothing → ⊥
  justNotNothing ()

  divergenceExcludesHalt : ∀ {seed} → Diverges seed → Halts seed → ⊥
  divergenceExcludesHalt live (n , haltedAt) with live n
  ... | x , aliveAt = justNotNothing (trans (sym aliveAt) haltedAt)

  liveIfNotStopped : (m : Maybe S) → (m ≡ nothing → ⊥) →
    Σ S (λ x → m ≡ just x)
  liveIfNotStopped nothing noStop = ⊥-elim (noStop refl)
  liveIfNotStopped (just x) noStop = x , refl

  noHaltImpliesDivergence : ∀ {seed} → (Halts seed → ⊥) → Diverges seed
  noHaltImpliesDivergence {seed} noHalt n =
    liveIfNotStopped (at seed n) (λ stopped → noHalt (n , stopped))

  encloseAt : (seed : S) (n : Nat) →
    H.pointAt (whole seed) n ≡ at seed n
  encloseAt seed n = H.reopenEncloseAt (H.seedSection (just seed)) n

  -- Existing Collatz all-horizon obstruction pattern, specialized to
  -- the same actual machine and inverse point, with no finite cutoff.
  LiveEnclosure : S → Set
  LiveEnclosure seed =
    (n : Nat) → Σ S (λ x → H.pointAt (whole seed) n ≡ just x)

  divergenceToLiveEnclosure : ∀ {seed} → Diverges seed → LiveEnclosure seed
  divergenceToLiveEnclosure {seed} live n with live n
  ... | x , eq = x , trans (encloseAt seed n) eq

  liveEnclosureToDivergence : ∀ {seed} → LiveEnclosure seed → Diverges seed
  liveEnclosureToDivergence {seed} live n with live n
  ... | x , eq = x , trans (sym (encloseAt seed n)) eq

------------------------------------------------------------------------
-- Minsky-style two-counter machine: finite program, unbounded Nat
-- stalks, local increment/decrement/zero guards, ordered hyperedges.
-- Distinguish the new local edge kernel from the Tiny ISA donor.
------------------------------------------------------------------------

record Config : Set where
  constructor cfg
  field
    control : Nat
    counterA : Nat
    counterB : Nat

open Config public

data Instruction : Set where
  incA incB jump : Nat → Instruction
  decA decB : Nat → Nat → Instruction
  stop : Instruction

Program : Set
Program = List Instruction

fetch : Program → Nat → Instruction
fetch [] q = stop
fetch (i ∷ is) zero = i
fetch (i ∷ is) (suc q) = fetch is q

-- Independent reference rule for the standard counter-machine ISA.
reference : Instruction → Config → Maybe Config
reference (incA q) (cfg p a b) = just (cfg q (suc a) b)
reference (incB q) (cfg p a b) = just (cfg q a (suc b))
reference (jump q) (cfg p a b) = just (cfg q a b)
reference (decA yes no) (cfg p zero b) = just (cfg no zero b)
reference (decA yes no) (cfg p (suc a) b) = just (cfg yes a b)
reference (decB yes no) (cfg p a zero) = just (cfg no a zero)
reference (decB yes no) (cfg p a (suc b)) = just (cfg yes a b)
reference stop s = nothing

-- Local guarded transports; a failed guard does not mutate any stalk.
data LocalEdge : Set where
  growA growB move takeA takeB emptyA emptyB : Nat → LocalEdge

transportEdge : LocalEdge → Config → Maybe Config
transportEdge (growA q) (cfg p a b) = just (cfg q (suc a) b)
transportEdge (growB q) (cfg p a b) = just (cfg q a (suc b))
transportEdge (move q) (cfg p a b) = just (cfg q a b)
transportEdge (takeA q) (cfg p zero b) = nothing
transportEdge (takeA q) (cfg p (suc a) b) = just (cfg q a b)
transportEdge (takeB q) (cfg p a zero) = nothing
transportEdge (takeB q) (cfg p a (suc b)) = just (cfg q a b)
transportEdge (emptyA q) (cfg p zero b) = just (cfg q zero b)
transportEdge (emptyA q) (cfg p (suc a) b) = nothing
transportEdge (emptyB q) (cfg p a zero) = just (cfg q a zero)
transportEdge (emptyB q) (cfg p a (suc b)) = nothing

compileEdges : Instruction → List LocalEdge
compileEdges (incA q) = growA q ∷ []
compileEdges (incB q) = growB q ∷ []
compileEdges (jump q) = move q ∷ []
compileEdges (decA yes no) = takeA yes ∷ emptyA no ∷ []
compileEdges (decB yes no) = takeB yes ∷ emptyB no ∷ []
compileEdges stop = []

chooseEdge : List LocalEdge → Config → Maybe Config
chooseEdge [] s = nothing
chooseEdge (e ∷ es) s with transportEdge e s
... | nothing = chooseEdge es s
... | just next = just next

compileCorrect : (i : Instruction) (s : Config) →
  chooseEdge (compileEdges i) s ≡ reference i s
compileCorrect (incA q) (cfg p a b) = refl
compileCorrect (incB q) (cfg p a b) = refl
compileCorrect (jump q) (cfg p a b) = refl
compileCorrect (decA yes no) (cfg p zero b) = refl
compileCorrect (decA yes no) (cfg p (suc a) b) = refl
compileCorrect (decB yes no) (cfg p a zero) = refl
compileCorrect (decB yes no) (cfg p a (suc b)) = refl
compileCorrect stop s = refl

referenceStep : Program → Config → Maybe Config
referenceStep p s = reference (fetch p (control s)) s

nativeStep : Program → Config → Maybe Config
nativeStep p s = chooseEdge (compileEdges (fetch p (control s))) s

stepCorrect : (p : Program) (s : Config) →
  nativeStep p s ≡ referenceStep p s
stepCorrect p s = compileCorrect (fetch p (control s)) s

-- Positive and negative guards are disjoint; same coarse control can
-- require opposite local edges. No truncated digit observation is used.
zeroBranch : (q r b : Nat) →
  transportEdge (takeA q) (cfg 0 0 b) ≡ nothing
zeroBranch q r b = refl

positiveBranch : (q a b : Nat) →
  transportEdge (emptyA q) (cfg 0 (suc a) b) ≡ nothing
positiveBranch q a b = refl

module Simulation (p : Program) where
  module Native = Partial Config (nativeStep p)
  module Ref = Partial Config (referenceStep p)

  liftCorrect : (s : Maybe Config) → Native.liftStep s ≡ Ref.liftStep s
  liftCorrect nothing = refl
  liftCorrect (just s) = stepCorrect p s

  allTimeCorrect : (seed : Config) (n : Nat) →
    Native.at seed n ≡ Ref.at seed n
  allTimeCorrect seed zero = refl
  allTimeCorrect seed (suc n) =
    trans (cong Native.liftStep (allTimeCorrect seed n))
          (liftCorrect (Ref.at seed n))

  haltForward : ∀ {seed} → Ref.Halts seed → Native.Halts seed
  haltForward {seed} (n , eq) = n , trans (allTimeCorrect seed n) eq

  haltBackward : ∀ {seed} → Native.Halts seed → Ref.Halts seed
  haltBackward {seed} (n , eq) = n , trans (sym (allTimeCorrect seed n)) eq

  divergeForward : ∀ {seed} → Ref.Diverges seed → Native.Diverges seed
  divergeForward {seed} live n with live n
  ... | x , eq = x , trans (allTimeCorrect seed n) eq

  divergeBackward : ∀ {seed} → Native.Diverges seed → Ref.Diverges seed
  divergeBackward {seed} live n with live n
  ... | x , eq = x , trans (sym (allTimeCorrect seed n)) eq

  wholeNativeAgrees : (seed : Config) (n : Nat) →
    Native.H.pointAt (Native.whole seed) n ≡ Ref.at seed n
  wholeNativeAgrees seed n =
    trans (Native.encloseAt seed n) (allTimeCorrect seed n)

------------------------------------------------------------------------
-- Reuse the actual existing Tiny ISA as a separate, already executable
-- donor; its own halted flag is not silently replaced by fuel exhaustion.
------------------------------------------------------------------------

tinyAdvance : Tiny.MachineState → Maybe Tiny.MachineState
tinyAdvance s with Tiny.halted s
... | true = nothing
... | false = just (Tiny.step s)

module TinyHistory = Partial Tiny.MachineState tinyAdvance

------------------------------------------------------------------------
-- Literal all-horizon inhabitants, not bounded prefix classifications.
------------------------------------------------------------------------

growthProgram : Program
growthProgram = incA 0 ∷ []

module Growth = Partial Config (nativeStep growthProgram)

growthAt : (n : Nat) → Growth.at (cfg 0 0 0) n ≡ just (cfg 0 n 0)
growthAt zero = refl
growthAt (suc n) rewrite growthAt n = refl

growthDiverges : Growth.Diverges (cfg 0 0 0)
growthDiverges n = cfg 0 n 0 , growthAt n

growthWholeLive : Growth.LiveEnclosure (cfg 0 0 0)
growthWholeLive = Growth.divergenceToLiveEnclosure growthDiverges

growthNoHalt : Growth.Halts (cfg 0 0 0) → ⊥
growthNoHalt = Growth.divergenceExcludesHalt growthDiverges

loopProgram : Program
loopProgram = jump 0 ∷ []

module Loop = Partial Config (nativeStep loopProgram)

loopAt : (n : Nat) → Loop.at (cfg 0 0 0) n ≡ just (cfg 0 0 0)
loopAt zero = refl
loopAt (suc n) rewrite loopAt n = refl

loopDiverges : Loop.Diverges (cfg 0 0 0)
loopDiverges n = cfg 0 0 0 , loopAt n

loopWholeLive : Loop.LiveEnclosure (cfg 0 0 0)
loopWholeLive = Loop.divergenceToLiveEnclosure loopDiverges

module Stopped = Partial Config (nativeStep (stop ∷ []))

stoppedHalts : Stopped.Halts (cfg 0 0 0)
stoppedHalts = 1 , refl

-- Different local paths with the same control coordinate are distinguishable.
branchProgram : Program
branchProgram = decA 1 2 ∷ stop ∷ stop ∷ []

zeroTakesEmpty : nativeStep branchProgram (cfg 0 0 7) ≡ just (cfg 2 0 7)
zeroTakesEmpty = refl

positiveTakesDecrement : nativeStep branchProgram (cfg 0 27 7) ≡ just (cfg 1 26 7)
positiveTakesDecrement = refl
