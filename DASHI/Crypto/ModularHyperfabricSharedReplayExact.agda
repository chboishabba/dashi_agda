module DASHI.Crypto.ModularHyperfabricSharedReplayExact where

-- Same-object costed replay, not a new universal machine or cryptanalytic
-- search. Spatial carrier: ModularWrapHyperfabricExact. Temporal carrier:
-- ModularHyperfabricTemporalWeldExact and #1560 History. Native clock:
-- #1560 HyperfabricBalancedCounterExact, blob fa2290be84f50448b4cc2fa0a393d1fff14ca176.
-- Counts below are structural units, not runtime allocation/bit complexity.
open import DASHI.Core.Prelude
import DASHI.Algebra.Trit as Trit
import DASHI.ComputerScience.HyperfabricBalancedCounterExact as B
import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as U
import DASHI.Crypto.ModularHyperfabricTemporalWeldExact as T
import DASHI.Crypto.ModularWrapHyperfabricExact as W
import DASHI.Crypto.ModularSignedBlockResidualExact as Block
import DASHI.Crypto.FiniteMLWEVectorLabExact as Lab
import DASHI.Reasoning.TypedHyperfabricCore as HF

-- Carry is a native signed trit; the clock is an unbounded canonical
-- balanced-ternary counter, not a fixed modular residue.
wrapTrit : (a b : Lab.Z5) → Trit.Trit
wrapTrit a b with Block.wrapWitness a b
... | Block.negativeWrap eq = Trit.neg
... | Block.noWrap eq = Trit.zer
... | Block.positiveWrap eq = Trit.pos

-- Clock carries are native; source addressing still uses the explicitly
-- charged Nat readout, rather than claiming a native source lookup.
NativeState : Set
NativeState = B.Counter × W.Tree

decodeState : NativeState → T.State
decodeState (n , tree) = B.decode n , tree

encodeState : T.State → NativeState
encodeState (n , tree) = B.encode n , tree

decodeEncode : ∀ s → decodeState (encodeState s) ≡ s
decodeEncode (n , tree) = cong (λ x → x , tree) (B.decodeEncode n)

encodeDecode : ∀ s → encodeState (decodeState s) ≡ s
encodeDecode (n , tree) = cong (λ x → x , tree) (B.encodeDecode n)

nodes : W.Tree → Nat
nodes (W.leaf _) = 1
nodes (W.join l r) = suc (nodes l + nodes r)

-- Count unique construction nodes by occurrence in a persistent append DAG:
-- one new leaf, one new join, with the previous tree retained by reference.
-- The model does not assert a particular Agda backend uses pointer sharing.
appendNodes : Nat → Nat → Nat
appendNodes base zero = base
appendNodes base (suc n) = suc (suc (appendNodes base n))

-- Independently stored snapshot trees duplicate all previous subtrees.
snapshotNodes : Nat → Nat → Nat
snapshotNodes base zero = base
snapshotNodes base (suc n) = snapshotNodes base n + appendNodes base (suc n)

listLength : ∀ {A : Set} → List A → Nat
listLength [] = zero
listLength (_ ∷ xs) = suc (listLength xs)

clockDigits : B.Counter → Nat
clockDigits c = listLength (B.digits c)

module Replay (input : Nat → Lab.Z5) where
  module Old = T.Stream input

  advance : NativeState → NativeState
  advance (n , tree) =
    B.inc n , W.join tree (W.leaf (input (B.decode n)))

  module H = U.History NativeState advance

  stepWeld : ∀ s → decodeState (advance s) ≡ Old.step (decodeState s)
  stepWeld (n , tree) = cong
    (λ x → x , W.join tree (W.leaf (input (B.decode n)))) (B.decodeInc n)

  seed : W.Tree → NativeState
  seed tree = B.empty , tree

  allTimeWeld : ∀ tree n →
    decodeState (H.orbit (seed tree) n) ≡ Old.H.orbit (Old.start tree) n
  allTimeWeld tree zero = refl
  allTimeWeld tree (suc n) =
    trans (stepWeld (H.orbit (seed tree) n))
      (cong Old.step (allTimeWeld tree n))

  exactClock : ∀ tree n →
    B.decode (proj₁ (H.orbit (seed tree) n)) ≡ n
  exactClock tree n =
    trans (cong proj₁ (allTimeWeld tree n)) (Old.clockAt tree n)

  nativeTree : W.Tree → Nat → W.Tree
  nativeTree tree n = proj₂ (H.orbit (seed tree) n)

  nativeTrace : W.Tree → Nat → HF.HyperfabricTrace W.Edge
  nativeTrace tree n = W.trace (nativeTree tree n)

  sameTrace : ∀ tree n → nativeTrace tree n ≡ Old.traceAt tree n
  sameTrace tree n = cong W.trace
    (trans (cong proj₂ (allTimeWeld tree n))
      (sym (cong proj₂ (Old.exactAt tree n))))

  advanceNodes : ∀ s → nodes (proj₂ (advance s)) ≡
    suc (suc (nodes (proj₂ s)))
  advanceNodes (n , tree)
    rewrite +-suc (nodes tree) zero | +-identityʳ (nodes tree) = refl

  structuralCount : ∀ tree n →
    nodes (nativeTree tree n) ≡ appendNodes (nodes tree) n
  structuralCount tree zero = refl
  structuralCount tree (suc n) =
    trans (advanceNodes (H.orbit (seed tree) n))
      (cong (λ x → suc (suc x)) (structuralCount tree n))

  snapshotCount : W.Tree → Nat → Nat
  snapshotCount tree zero = nodes (nativeTree tree zero)
  snapshotCount tree (suc n) =
    snapshotCount tree n + nodes (nativeTree tree (suc n))

  snapshotCountExact : ∀ tree n →
    snapshotCount tree n ≡ snapshotNodes (nodes tree) n
  snapshotCountExact tree zero = refl
  snapshotCountExact tree (suc n) =
    cong₂ _+_ (snapshotCountExact tree n) (structuralCount tree (suc n))

  -- Canonical split of an orbit at an arbitrary valid checkpoint.
  orbitSplit : ∀ s k d → H.orbit s (k + d) ≡ H.orbit (H.orbit s k) d
  orbitSplit s k zero rewrite +-identityʳ k = refl
  orbitSplit s k (suc d) rewrite +-suc k d =
    cong advance (orbitSplit s k d)

  record Checkpoint (tree : W.Tree) (k : Nat) : Set where
    constructor checked
    field
      state : NativeState
      sameState : state ≡ H.orbit (seed tree) k

  canonicalCheckpoint : ∀ tree k → Checkpoint tree k
  canonicalCheckpoint tree k = checked (H.orbit (seed tree) k) refl

  resume : ∀ {tree k} → Checkpoint tree k → Nat → NativeState
  resume c d = H.orbit (Checkpoint.state c) d

  resumeExact : ∀ {tree k} (c : Checkpoint tree k) d →
    resume c d ≡ H.orbit (seed tree) (k + d)
  resumeExact {tree} {k} c d =
    trans (cong (λ s → H.orbit s d) (Checkpoint.sameState c))
      (sym (orbitSplit (seed tree) k d))

  resumeTrace : ∀ {tree k} (c : Checkpoint tree k) d →
    W.trace (proj₂ (resume c d)) ≡ nativeTrace tree (k + d)
  resumeTrace c d = cong (λ s → W.trace (proj₂ s)) (resumeExact c d)

  -- Abstract step count: explicit successor applications, not a bit clock.
  runCounted : NativeState → Nat → NativeState × Nat
  runCounted s zero = s , zero
  runCounted s (suc d) with runCounted s d
  ... | t , cost = advance t , suc cost

  countedExact : ∀ s d → runCounted s d ≡ (H.orbit s d , d)
  countedExact s zero = refl
  countedExact s (suc d) rewrite countedExact s d = refl

  resumeCountedExact : ∀ {tree k} (c : Checkpoint tree k) d →
    runCounted (Checkpoint.state c) d ≡ (H.orbit (seed tree) (k + d) , d)
  resumeCountedExact c d =
    trans (countedExact (Checkpoint.state c) d)
      (cong (λ s → s , d) (resumeExact c d))

  -- Separate dimensions: source description, seed, clock/indices, explicit
  -- nodes, and materialisation/replay. Source charge is supplied by the
  -- declared representation, never inferred to be zero from a function.
  record CostLedger : Set where
    constructor costs
    field
      sourceUnits seedNodes treeNodes clockTrits replaySteps : Nat

  currentLedger : Nat → W.Tree → Nat → CostLedger
  currentLedger source tree n = costs source (nodes tree)
    (appendNodes (nodes tree) n)
    (clockDigits (proj₁ (H.orbit (seed tree) n))) n
