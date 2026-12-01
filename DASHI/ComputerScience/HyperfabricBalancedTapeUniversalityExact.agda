module DASHI.ComputerScience.HyperfabricBalancedTapeUniversalityExact where

-- Direct route to ordinary Turing completeness, independent of the CM2
-- exponential input/output convention. Reuse the actual existing standard
-- single-tape semantics; the program here is a finite literal row table,
-- not an arbitrary function oracle. Alphabet is native balanced Trit:
-- neg/pos are binary data, zer is blank. Arbitrary finite control is
-- represented by finite rows, and an absent instruction halts.
-- Classical Turing-machine universality is prior art; DASHI typed
-- construction under Johl Brown's 2026-12-01 direction.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.Algebra.Trit as T
import DASHI.ComputerScience.HyperfabricBalancedCounterExact as B
import DASHI.ComputerScience.HyperfabricBalancedExecutionExact as E
import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as H
import DASHI.Mathematics.Complexity.StandardSingleTapeMachineExact as TM
import DASHI.Mathematics.Complexity.ConcreteTapeMachineLocalityExact as L
import DASHI.Reasoning.TypedHyperfabricCore as HF

record Row (Q : Set) : Set where
  constructor row
  field
    onNeg onZero onPos : Maybe (TM.StandardTransition Q T.Trit)
open Row public

readRow : ∀ {Q} → Row Q → T.Trit → Maybe (TM.StandardTransition Q T.Trit)
readRow r T.neg = onNeg r
readRow r T.zer = onZero r
readRow r T.pos = onPos r

SourceProgram : Set
SourceProgram = List (Row Nat)

NativeProgram : Set
NativeProgram = List (Row B.Counter)

sourceFetch : SourceProgram → Nat → T.Trit → Maybe (TM.StandardTransition Nat T.Trit)
sourceFetch [] q a = nothing
sourceFetch (r ∷ rs) zero a = readRow r a
sourceFetch (r ∷ rs) (suc q) a = sourceFetch rs q a

encodeTransition : TM.StandardTransition Nat T.Trit → TM.StandardTransition B.Counter T.Trit
encodeTransition (TM.standard-transition q b d) = TM.standard-transition (B.encode q) b d

encodeRow : Row Nat → Row B.Counter
encodeRow (row n z p) = row (E.mapMaybe encodeTransition n)
  (E.mapMaybe encodeTransition z) (E.mapMaybe encodeTransition p)

compile : SourceProgram → NativeProgram
compile [] = []
compile (r ∷ rs) = encodeRow r ∷ compile rs

nativeFetch : NativeProgram → B.Counter → T.Trit →
  Maybe (TM.StandardTransition B.Counter T.Trit)
nativeFetch [] q a = nothing
nativeFetch (r ∷ rs) B.empty a = readRow r a
nativeFetch (r ∷ rs) (B.positive q) a = nativeFetch rs (B.predP q) a

rowCorrect : (r : Row Nat) (a : T.Trit) →
  readRow (encodeRow r) a ≡ E.mapMaybe encodeTransition (readRow r a)
rowCorrect (row n z p) T.neg = refl
rowCorrect (row n z p) T.zer = refl
rowCorrect (row n z p) T.pos = refl

fetchCorrect : (p : SourceProgram) (q : Nat) (a : T.Trit) →
  nativeFetch (compile p) (B.encode q) a ≡ E.mapMaybe encodeTransition (sourceFetch p q a)
fetchCorrect [] q a = refl
fetchCorrect (r ∷ rs) zero a = rowCorrect r a
fetchCorrect (r ∷ rs) (suc q) a rewrite B.predInc (B.encode q) = fetchCorrect rs q a

machine : SourceProgram → TM.StandardSingleTapeMachine Nat T.Trit
machine p = record
  { blank = T.zer ; initialState = zero ; acceptingState = zero
  ; transition = sourceFetch p }

-- No significance is attached to the unused acceptingState field; the
-- output convention here is absence of a transition, not accept-state.
Source : SourceProgram → Set
Source p = TM.StandardConfiguration (machine p)

record Tape : Set where
  constructor tape
  field
    left : List T.Trit
    scanned : T.Trit
    right : List T.Trit
open Tape public

record Config : Set where
  constructor cfg
  field
    control : B.Counter
    memory : Tape
open Config public

encode : ∀ {p} → Source p → Config
encode (TM.standard-configuration l q a r) = cfg (B.encode q) (tape l a r)

decode : (p : SourceProgram) → Config → Source p
decode p (cfg q (tape l a r)) = TM.standard-configuration l (B.decode q) a r

decodeEncode : ∀ {p} (s : Source p) → decode p (encode {p} s) ≡ s
decodeEncode (TM.standard-configuration l q a r) rewrite B.decodeEncode q = refl

encodeDecode : (p : SourceProgram) (s : Config) → encode {p} (decode p s) ≡ s
encodeDecode p (cfg q (tape l a r)) rewrite B.encodeDecode q = refl

top : List T.Trit → T.Trit
top [] = T.zer
top (x ∷ xs) = x

rest : List T.Trit → List T.Trit
rest [] = []
rest (x ∷ xs) = xs

-- Coupled local tape transport: push written cell onto one side and
-- pop the adjacent cell on the other. Blank extension is structural.
moveTape : L.Direction → T.Trit → Tape → Tape
moveTape L.moveLeft b (tape l a r) = tape (rest l) (top l) (b ∷ r)
moveTape L.stayPut b (tape l a r) = tape l b r
moveTape L.moveRight b (tape l a r) = tape (b ∷ l) (top r) (rest r)

apply : TM.StandardTransition B.Counter T.Trit → Config → Config
apply (TM.standard-transition q b d) s = cfg q (moveTape d b (memory s))

applyCorrect : (p : SourceProgram) (s : Source p) (t : TM.StandardTransition Nat T.Trit) →
  apply (encodeTransition t) (encode {p} s) ≡ encode {p} (TM.standardApplyTransition (machine p) s t)
applyCorrect p (TM.standard-configuration [] q a r) (TM.standard-transition q' b L.moveLeft) = refl
applyCorrect p (TM.standard-configuration (l ∷ ls) q a r) (TM.standard-transition q' b L.moveLeft) = refl
applyCorrect p (TM.standard-configuration l q a r) (TM.standard-transition q' b L.stayPut) = refl
applyCorrect p (TM.standard-configuration l q a []) (TM.standard-transition q' b L.moveRight) = refl
applyCorrect p (TM.standard-configuration l q a (r ∷ rs)) (TM.standard-transition q' b L.moveRight) = refl

execute : Maybe (TM.StandardTransition B.Counter T.Trit) → Config → Maybe Config
execute nothing s = nothing
execute (just t) s = just (apply t s)

step : NativeProgram → Config → Maybe Config
step p s = execute (nativeFetch p (control s) (scanned (memory s))) s

-- Direct exact source-machine simulation, not a claim that halting
-- undecidability by itself implies universality.
stepCorrect : (p : SourceProgram) (s : Source p) →
  step (compile p) (encode {p} s) ≡ E.mapMaybe (encode {p}) (TM.standardNext (machine p) s)
stepCorrect p s rewrite fetchCorrect p (TM.state s) (TM.scanned s)
  with sourceFetch p (TM.state s) (TM.scanned s)
... | nothing = refl
... | just t = cong just (applyCorrect p s t)

-- Spatial hyperfabric for one already selected instruction. Selection
-- is the finite native row lookup above; section does not assert that an
-- arbitrary supplied instruction was selected. The two stalks are
-- heterogeneous: signed control and coupled local tape window.
data Lane : Set where
  controlLane tapeLane : Lane

Stalk : Lane → Set
Stalk controlLane = B.Counter
Stalk tapeLane = Tape

data Endpoint : Set where
  before after : Lane → Endpoint

data Touch : Endpoint → Lane → Set where
  beforeTouch : (l : Lane) → Touch (before l) l
  afterTouch : (l : Lane) → Touch (after l) l

vertex : Endpoint → Set
vertex (before l) = Stalk l
vertex (after l) = Stalk l

read : (l : Lane) → Config → Stalk l
read controlLane s = control s
read tapeLane s = memory s

transport : (t : TM.StandardTransition B.Counter T.Trit) →
  ∀ {v l} → Touch v l → vertex v → Stalk l
transport t (beforeTouch controlLane) q = TM.targetState t
transport t (beforeTouch tapeLane) m = moveTape (TM.direction t) (TM.writeSymbol t) m
transport t (afterTouch l) x = x

fabric : TM.StandardTransition B.Counter T.Trit → HF.TypedHyperfabric Endpoint Lane
fabric t = record
  { vertexStalk = vertex ; edgeStalk = Stalk ; incidence = Touch
  ; restrict = transport t ; edgeProvenance = λ _ → "selected tape rule" ∷ []
  ; edgeSalience = λ _ → 1 ; fabricLabel = "native trit tape / signed control" }

section : (t : TM.StandardTransition B.Counter T.Trit) (s : Config) → HF.GlobalSection (fabric t)
section t s = record
  { vertexValue = value ; edgeValue = λ l → read l (apply t s)
  ; compatible = glue ; sectionReceipt = "selected local tape transport" }
  where
  value : (v : Endpoint) → vertex v
  value (before l) = read l s
  value (after l) = read l (apply t s)

  glue : ∀ {v l} (m : Touch v l) → transport t m (value v) ≡ read l (apply t s)
  glue (beforeTouch controlLane) with t
  ... | TM.standard-transition q b d = refl
  glue (beforeTouch tapeLane) with t
  ... | TM.standard-transition q b d = refl
  glue (afterTouch l) = refl

module Simulation (p : SourceProgram) where
  module S = H.Partial (Source p) (TM.standardNext (machine p))
  module N = H.Partial Config (step (compile p))

  liftCorrect : (s : Maybe (Source p)) →
    N.liftStep (E.mapMaybe (encode {p}) s) ≡ E.mapMaybe (encode {p}) (S.liftStep s)
  liftCorrect nothing = refl
  liftCorrect (just s) = stepCorrect p s

  allTime : (seed : Source p) (n : Nat) →
    N.at (encode {p} seed) n ≡ E.mapMaybe (encode {p}) (S.at seed n)
  allTime seed zero = refl
  allTime seed (suc n) =
    trans (cong N.liftStep (allTime seed n)) (liftCorrect (S.at seed n))

  decodeMap : (s : Maybe (Source p)) → E.mapMaybe (decode p) (E.mapMaybe (encode {p}) s) ≡ s
  decodeMap nothing = refl
  decodeMap (just s) = cong just (decodeEncode s)

  allDecoded : (seed : Source p) (n : Nat) →
    E.mapMaybe (decode p) (N.at (encode {p} seed) n) ≡ S.at seed n
  allDecoded seed n = trans (cong (E.mapMaybe (decode p)) (allTime seed n)) (decodeMap (S.at seed n))

  wholeAt : (seed : Source p) (n : Nat) →
    E.mapMaybe (decode p) (N.H.pointAt (N.whole (encode {p} seed)) n) ≡ S.at seed n
  wholeAt seed n = trans (cong (E.mapMaybe (decode p)) (N.encloseAt (encode {p} seed) n)) (allDecoded seed n)

  haltsForward : ∀ {seed} → S.Halts seed → N.Halts (encode {p} seed)
  haltsForward {seed} (n , eq) = n , trans (allTime seed n) (cong (E.mapMaybe (encode {p})) eq)

  haltsBackward : ∀ {seed} → N.Halts (encode {p} seed) → S.Halts seed
  haltsBackward {seed} (n , eq) = n , trans (sym (allDecoded seed n)) (cong (E.mapMaybe (decode p)) eq)

  divergesForward : ∀ {seed} → S.Diverges seed → N.Diverges (encode {p} seed)
  divergesForward {seed} live n with live n
  ... | s , eq = encode {p} s , trans (allTime seed n) (cong (E.mapMaybe (encode {p})) eq)

  divergesBackward : ∀ {seed} → N.Diverges (encode {p} seed) → S.Diverges seed
  divergesBackward {seed} live n with live n
  ... | s , eq = decode p s , trans (sym (allDecoded seed n)) (cong (E.mapMaybe (decode p)) eq)

  -- Preserve the last active configuration, hence output, rather than
  -- confuse the subsequent nothing marker with the terminal tape.
  SourceReturns : Source p → Source p → Set
  SourceReturns seed final = Σ Nat (λ n →
    S.at seed n ≡ just final × TM.standardNext (machine p) final ≡ nothing)

  NativeReturns : Config → Config → Set
  NativeReturns seed final = Σ Nat (λ n →
    N.at seed n ≡ just final × step (compile p) final ≡ nothing)

  returnsForward : (seed final : Source p) → SourceReturns seed final →
    NativeReturns (encode {p} seed) (encode {p} final)
  returnsForward seed final (n , atFinal , stopped) =
    n , trans (allTime seed n) (cong (E.mapMaybe (encode {p})) atFinal) ,
        trans (stepCorrect p final) (cong (E.mapMaybe (encode {p})) stopped)

  returnsBackward : (seed final : Source p) →
    NativeReturns (encode {p} seed) (encode {p} final) → SourceReturns seed final
  returnsBackward seed final (n , atFinal , stopped) =
    n , trans (sym (allDecoded seed n))
          (trans (cong (E.mapMaybe (decode p)) atFinal) (cong just (decodeEncode final))) ,
        trans (sym (decodeMap (TM.standardNext (machine p) final)))
          (trans (cong (E.mapMaybe (decode p)) (sym (stepCorrect p final)))
                 (cong (E.mapMaybe (decode p)) stopped))

-- Standard finite input convention, head starts at the first cell.
-- Every finite word and every final output is preserved exactly.
input : (p : SourceProgram) → List T.Trit → Source p
input p [] = TM.standard-configuration [] zero T.zer []
input p (a ∷ as) = TM.standard-configuration [] zero a as

nativeInput : (p : SourceProgram) → List T.Trit → Config
nativeInput p word = encode {p} (input p word)

-- Explicit universal simulator interface. The quantification is over every
-- literal finite transition table, every finite input and every observation
-- clock, not an assumed universal source theorem or total halt decider.
record FiniteTableSimulation : Set₁ where
  field
    compiler : SourceProgram → NativeProgram
    seed : (p : SourceProgram) → List T.Trit → Config
    compilerExact : (p : SourceProgram) → compiler p ≡ compile p
    seedExact : (p : SourceProgram) (word : List T.Trit) →
      seed p word ≡ encode {p} (input p word)
    pointwise : (p : SourceProgram) (word : List T.Trit) (n : Nat) →
      E.mapMaybe (decode p)
        (Simulation.N.at p (seed p word) n) ≡ Simulation.S.at p (input p word) n
    outputForward : (p : SourceProgram) (word : List T.Trit) (final : Source p) →
      Simulation.SourceReturns p (input p word) final →
      Simulation.NativeReturns p (seed p word) (encode {p} final)
    outputBackward : (p : SourceProgram) (word : List T.Trit) (final : Source p) →
      Simulation.NativeReturns p (seed p word) (encode {p} final) →
      Simulation.SourceReturns p (input p word) final

canonicalFiniteTableSimulation : FiniteTableSimulation
canonicalFiniteTableSimulation = record
  { compiler = compile ; seed = nativeInput
  ; compilerExact = λ p → refl ; seedExact = λ p w → refl
  ; pointwise = λ p w n → Simulation.allDecoded p (input p w) n
  ; outputForward = λ p w final → Simulation.returnsForward p (input p w) final
  ; outputBackward = λ p w final → Simulation.returnsBackward p (input p w) final }
