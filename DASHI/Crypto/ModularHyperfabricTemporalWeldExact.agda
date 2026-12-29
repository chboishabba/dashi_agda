module DASHI.Crypto.ModularHyperfabricTemporalWeldExact where

-- Reuse the literal History owner from #1560 at
-- ec4783801dc8a854d6ef3ec82bdecd9ee84f63ce (blob b37ec1d6eb05cf46f8198fe5bd3c2d98437f0bb5).
-- The spatial state is the existing modular hyperfabric tree. The temporal
-- state adds the source index; it does not substitute a scalar accumulator.
-- Minsky/Dudenhefner/Conway/Turing attribution remains with the donor.
-- This specialization does not assert modular reduction itself is universal.
open import DASHI.Core.Prelude
open import Data.List using (_++_)
import DASHI.Reasoning.TypedHyperfabricCore as HF
import DASHI.Foundations.StratifiedResolutionTowerExact as Tower
import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as U
import DASHI.Crypto.ModularWrapHyperfabricExact as W
import DASHI.Crypto.FiniteMLWEVectorLabExact as Lab
import DASHI.Crypto.ModularSignedBlockResidualExact as Block
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R

State : Set
State = Nat × W.Tree

-- The scheduled source is explicitly supplied; it is not a recovery oracle.
-- A time coordinate and the source itself are necessary replay dependencies.
module Stream (input : Nat → Lab.Z5) where

  step : State → State
  step (n , tree) = suc n , W.join tree (W.leaf (input n))

  module H = U.History State step

  start : W.Tree → State
  start tree = zero , tree

  execution : W.Tree → H.Section
  execution tree = H.seedSection (start tree)

  whole : W.Tree → Tower.InverseLimitPoint H.prefixTower
  whole tree = H.enclose (execution tree)

  stateAt : W.Tree → Nat → State
  stateAt tree n = H.pointAt (whole tree) n

  exactAt : ∀ tree n → stateAt tree n ≡ H.orbit (start tree) n
  exactAt tree n = H.reopenEncloseAt (execution tree) n

  stepAt : ∀ tree n → step (stateAt tree n) ≡ stateAt tree (suc n)
  stepAt tree n = H.pointStep (whole tree) n

  clockAt : ∀ tree n → proj₁ (H.orbit (start tree) n) ≡ n
  clockAt tree zero = refl
  clockAt tree (suc n) = cong suc (clockAt tree n)

  -- Actual new leaf at the actual time, with old ordered leaves preserved.
  -- Spatial addresses can be re-rooted by the join; time-indexed prefixes
  -- retain the previous path independently of the new spatial address.
  leavesAdvance : ∀ s →
    W.leaves (proj₂ (step s)) ≡
    W.leaves (proj₂ s) ++ (input (proj₁ s) ∷ [])
  leavesAdvance (n , tree) = refl

  traceAt : W.Tree → Nat → HF.HyperfabricTrace W.Edge
  traceAt tree n = W.trace (proj₂ (stateAt tree n))

  finiteConsumer : ∀ {A : Set} (f : List Lab.Z5 → A) tree n →
    f (W.readLeaves (HF.visitedEdges (traceAt tree n))) ≡
    f (W.leaves (proj₂ (stateAt tree n)))
  finiteConsumer f tree n = W.traceConsumer f (proj₂ (stateAt tree n))

  -- Same edge ledger, same actual temporal stalk, no rederived mass model.
  finiteBalance : ∀ tree n →
    W.sumEdges W.massAt (HF.visitedEdges (traceAt tree n)) +
    W.sumEdges W.debitAt (HF.visitedEdges (traceAt tree n)) ≡
    Block.code (W.root (proj₂ (stateAt tree n))) +
    W.sumEdges W.creditAt (HF.visitedEdges (traceAt tree n))
  finiteBalance tree n = W.traceBalance (proj₂ (stateAt tree n))

  -- The prefix inverse point retains the entire raw state prefix, not only
  -- final scalar residue, net carry, or even the final spatial trace.
  completePrefix : ∀ tree n →
    H.rawPrefix (stateAt tree) n ≡
    proj₁ (Tower.atResolution (whole tree) n)
  completePrefix tree n = H.encloseReopenPrefix (whole tree) n

  -- A generative receipt is a seed and horizon relative to THIS known step.
  -- It is sufficient for exact deterministic replay of a checked history.
  replayPrefix : H.Section → Nat → H.Prefix zero
  replayPrefix section n = H.first (HF.vertexValue section zero)

  prefixCong : (a b : Nat → State) → (∀ n → a n ≡ b n) →
    (n : Nat) → H.rawPrefix a n ≡ H.rawPrefix b n
  prefixCong a b eq zero = cong H.first (eq zero)
  prefixCong a b eq (suc n) =
    cong₂ H.snoc (prefixCong a b eq n) (eq (suc n))

  replaySection : H.Section → H.Section
  replaySection section = H.seedSection (HF.vertexValue section zero)

  replayAt : ∀ section n →
    HF.vertexValue section n ≡ HF.vertexValue (replaySection section) n
  replayAt section n = H.sectionDetermined section n

  replayWholePrefix : ∀ section n →
    proj₁ (H.checkedAt section n) ≡
    proj₁ (H.checkedAt (replaySection section) n)
  replayWholePrefix section n =
    prefixCong (HF.vertexValue section) (HF.vertexValue (replaySection section))
      (replayAt section) n

  -- The same initial stalk suffices for EVERY finite deterministic consumer
  -- of the raw checked prefix, for fixed source and transition law.
  replayConsumer : ∀ {A : Set} (n : Nat) (f : H.Prefix n → A) section →
    f (proj₁ (H.checkedAt section n)) ≡
    f (proj₁ (H.checkedAt (replaySection section) n))
  replayConsumer n f section = cong f (replayWholePrefix section n)

  -- Conversely coherent temporal history yields the exact local transition;
  -- no freely fabricated sequence is admitted as an execution.
  coherentStep : (point : Tower.InverseLimitPoint H.prefixTower) (n : Nat) →
    step (H.pointAt point n) ≡ H.pointAt point (suc n)
  coherentStep = H.pointStep

-- Negative control: source identity is NOT free and cannot be discarded.
zeros ones : Nat → Lab.Z5
zeros _ = Lab.z0
ones _ = Lab.z1

module Z = Stream zeros
module P = Stream ones

seed : W.Tree
seed = W.leaf Lab.z0

differentSourceHistory :
  Z.stateAt seed 1 ≡ P.stateAt seed 1 → ⊥
differentSourceHistory ()

-- Reuse RH collision on the original modular observer: a scalar seed/root
-- cannot replace an actual spatial seed, even before the first time step.
rootObserver : Lab.Error2 → Lab.Z5
rootObserver = Block.modularMass

traceObserver : Lab.Error2 → HF.HyperfabricTrace W.Edge
traceObserver = W.errorTrace

rootTraceCollision : R.ConsumerRelevantCollision rootObserver traceObserver
rootTraceCollision =
  R.consumer-relevant-collision Block.wrapLeft Block.wrapRight refl W.differentTrace

rootCannotReplayTrace : R.ConsumerSufficient rootObserver traceObserver → ⊥
rootCannotReplayTrace = R.coarseCollisionBlocksSufficiency rootTraceCollision
