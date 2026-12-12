module DASHI.ComputerScience.HyperfabricTypedStateTransportExact where

-- General coupled state transport on the existing dependent hyperfabric.
-- Classical operational semantics and sheaf incidence are prior art.
-- JMD/SFM cross-representation direction; DASHI application weld.
-- No external effect authority, arbitrary compiler or kernel claim.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.Reasoning.TypedHyperfabricCore as HF
import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as H
import DASHI.ComputerScience.HyperfabricBalancedExecutionExact as E
import DASHI.ComputerScience.HyperfabricBalancedCounterExact as B
import DASHI.ComputerScience.HyperfabricBalancedTapeUniversalityExact as Tape
import DASHI.Algebra.Trit as T
import DASHI.Mathematics.Complexity.ConcreteTapeMachineLocalityExact as L

-- Coupled restrictions read the whole source, not independent lanes
-- when a guard or operation depends on more than one stalk.
module Coupled (S Lane : Set) (Stalk : Lane → Set)
  (read : (l : Lane) → S → Stalk l)
  (advance : S → Maybe S) where

  data Vertex : Set where
    before after : Vertex

  data Edge : Set where
    whole : Edge
    lane : Lane → Edge

  data Touch : Vertex → Edge → Set where
    beforeWhole : Touch before whole
    afterWhole : Touch after whole
    beforeLane : (l : Lane) → Touch before (lane l)
    afterLane : (l : Lane) → Touch after (lane l)

  EdgeStalk : Edge → Set
  EdgeStalk whole = Maybe S
  EdgeStalk (lane l) = Maybe (Stalk l)

  restrict : ∀ {v e} → Touch v e → S → EdgeStalk e
  restrict beforeWhole s = advance s
  restrict afterWhole s = just s
  restrict (beforeLane l) s = E.mapMaybe (read l) (advance s)
  restrict (afterLane l) s = just (read l s)

  fabric : HF.TypedHyperfabric Vertex Edge
  fabric = record
    { vertexStalk = λ _ → S
    ; edgeStalk = EdgeStalk
    ; incidence = Touch
    ; restrict = restrict
    ; edgeProvenance = λ _ → "coupled guarded source and target" ∷ []
    ; edgeSalience = λ _ → 1
    ; fabricLabel = "typed computational transport" }

  section : (s t : S) → advance s ≡ just t → HF.GlobalSection fabric
  section s t eq = record
    { vertexValue = value
    ; edgeValue = edge
    ; compatible = glue
    ; sectionReceipt = "whole state and every dependent lane agree" }
    where
    value : Vertex → S
    value before = s
    value after = t
    edge : (e : Edge) → EdgeStalk e
    edge whole = just t
    edge (lane l) = just (read l t)
    glue : ∀ {v e} (m : Touch v e) → restrict m (value v) ≡ edge e
    glue beforeWhole = eq
    glue afterWhole = refl
    glue (beforeLane l) = cong (E.mapMaybe (read l)) eq
    glue (afterLane l) = refl

  source : HF.GlobalSection fabric → S
  source g = HF.vertexValue g before
  target : HF.GlobalSection fabric → S
  target g = HF.vertexValue g after

  sound : (g : HF.GlobalSection fabric) → advance (source g) ≡ just (target g)
  sound g = trans (HF.compatible g beforeWhole) (sym (HF.compatible g afterWhole))

  sourceRoundtrip : (s t : S) (eq : advance s ≡ just t) → source (section s t eq) ≡ s
  sourceRoundtrip s t eq = refl
  targetRoundtrip : (s t : S) (eq : advance s ≡ just t) → target (section s t eq) ≡ t
  targetRoundtrip s t eq = refl

  laneLaw : (g : HF.GlobalSection fabric) (l : Lane) →
    E.mapMaybe (read l) (advance (source g)) ≡ just (read l (target g))
  laneLaw g l = cong (E.mapMaybe (read l)) (sound g)

  blocked : (s : S) → advance s ≡ nothing →
    (g : HF.GlobalSection fabric) → source g ≡ s → ⊥
  blocked s eq g same = noJust
    (trans (sym eq) (trans (cong advance (sym same)) (sound g)))
    where
    noJust : ∀ {t : S} → nothing ≡ just t → ⊥
    noJust ()

  module History = H.Partial S advance

-- Concrete heterogeneous compiler-state chart using the original tape.
-- A continuation stores caller register fibres and a return address.
record Frame : Set where
  constructor frame
  field
    returnPC : B.Counter
    savedRegisters : List B.Counter

record State : Set where
  constructor state
  field
    pc : B.Counter
    registers : List B.Counter
    memory : Tape.Tape
    continuations : List Frame
    effects : List T.Trit
open State public

data Lane : Set where
  control registersLane memoryLane continuationsLane effectsLane : Lane

Stalk : Lane → Set
Stalk control = B.Counter
Stalk registersLane = List B.Counter
Stalk memoryLane = Tape.Tape
Stalk continuationsLane = List Frame
Stalk effectsLane = List T.Trit

read : (l : Lane) → State → Stalk l
read control s = pc s
read registersLane s = registers s
read memoryLane s = memory s
read continuationsLane s = continuations s
read effectsLane s = effects s

-- Concrete coupled call/return operations. An empty return stack refuses
-- the transition; this is not a successful program halt.
call : B.Counter → B.Counter → List B.Counter → State → State
call entry resume args (state q rs mem stack log) =
  state entry args mem (frame resume rs ∷ stack) log

return : State → Maybe State
return (state q rs mem [] log) = nothing
return (state q rs mem (frame resume saved ∷ stack) log) =
  just (state resume saved mem stack log)

callReturn : (entry resume : B.Counter) (args : List B.Counter) (s : State) →
  return (call entry resume args s) ≡
  just (state resume (registers s) (memory s) (continuations s) (effects s))
callReturn entry resume args (state q rs mem stack log) = refl

module Transport (advance : State → Maybe State) =
  Coupled State Lane Stalk read advance

-- Reuse the actual tape movement owner. Control, register, continuation
-- and effect lanes are untouched by this particular memory transport.
memoryStep : L.Direction → T.Trit → State → State
memoryStep dir symbol (state q rs mem stack log) =
  state q rs (Tape.moveTape dir symbol mem) stack log

memoryStepExact : (dir : L.Direction) (symbol : T.Trit) (s : State) →
  memory (memoryStep dir symbol s) ≡ Tape.moveTape dir symbol (memory s)
memoryStepExact dir symbol (state q rs mem stack log) = refl

memoryPreservesRegisters : (dir : L.Direction) (symbol : T.Trit) (s : State) →
  registers (memoryStep dir symbol s) ≡ registers s
memoryPreservesRegisters dir symbol (state q rs mem stack log) = refl

emit : T.Trit → State → State
emit symbol (state q rs mem stack log) = state q rs mem stack (symbol ∷ log)

emitPreservesMemory : (symbol : T.Trit) (s : State) →
  memory (emit symbol s) ≡ memory s
emitPreservesMemory symbol (state q rs mem stack log) = refl

-- These operations commute because they touch disjoint owned fibres.
-- This is an actual concrete square, not a blanket optimizer theorem.
memoryEffectSquare : (dir : L.Direction) (written event : T.Trit) (s : State) →
  memoryStep dir written (emit event s) ≡ emit event (memoryStep dir written s)
memoryEffectSquare dir written event (state q rs mem stack log) = refl

module TapeTransport (dir : L.Direction) (symbol : T.Trit) =
  Transport (λ s → just (memoryStep dir symbol s))
