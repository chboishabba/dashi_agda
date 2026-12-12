module DASHI.ComputerScience.HyperfabricIndexedDecisionQuotientExact where

-- Johl Brown discussion direction 2026-12-01: network decision consumer
-- on whole indexed history. DASHI agent-assisted integration of existing
-- coarse/fine, indexed closure and signed-trit owners. Classical
-- deterministic quotient/inductive invariant reasoning is prior art.
-- JMD/meta-introspector source attribution: see existing network owner.
-- No external theorem authority, global halting oracle or kernel receipt.

open import DASHI.Core.Prelude
import DASHI.Algebra.Trit as T
import DASHI.Core.CoarseFineRelativeFibreExact as F
import DASHI.Core.ConsumerRelativeReductionKernelExact as R
import DASHI.Core.GenericFuturePartitionRefinementExact as Future
import DASHI.Core.FiniteRankedRefinementStabilizationExact as Rank
import DASHI.Core.GovernedIndexedResidualCubeExact as Cube
import DASHI.Reasoning.HistoryTimeIndexedConsumerFibreExact as HT
import DASHI.ComputerScience.HyperfabricNetworkDecidabilityExact as D

module Quotient (S : Set) (step : S → S) (target : S → Bool)
  (geometry : F.CoarseFineReopening S)
  (dynamics : F.CoarseDynamicsClosure geometry (λ (_ : ⊤) → step))
  (consumer : F.CoarseConsumerFactorisation geometry target) where

  K : Set
  K = F.Coarse geometry

  key : S → K
  key = F.coarse geometry

  next : K → K
  next = F.coarseStep dynamics tt

  read : K → Bool
  read = F.coarseObserve consumer

  module Fine = D.Network S step
  module Coarse = D.Network K next

  -- Reuse the already-owned reduction and its retained residual.
  reduction : R.ConsumerRelativeReduction S ⊤ Bool
  reduction = F.coarseProjectionAsExactReduction geometry dynamics consumer

  residual : R.ExactResidualReopening reduction
  residual = F.coarseProjectionRetainsRelativeFineResidual geometry dynamics consumer

  reopenExact : (s : S) →
    F.reopen geometry (key s) (F.relativeFine geometry s) ≡ s
  reopenExact = F.reopenExact geometry

  orbitCommutes : (s : S) (n : Nat) →
    key (Fine.H.orbit s n) ≡ Coarse.H.orbit (key s) n
  orbitCommutes s zero = refl
  orbitCommutes s (suc n) =
    trans (F.stepCommutes dynamics tt (Fine.H.orbit s n))
          (cong next (orbitCommutes s n))

  atCommutes : (s : S) (n : Nat) →
    key (Fine.at s n) ≡ Coarse.at (key s) n
  atCommutes s n =
    trans (cong key (Fine.atOrbit s n))
      (trans (orbitCommutes s n) (sym (Coarse.atOrbit (key s) n)))

  readCommutes : (s : S) (n : Nat) →
    target (Fine.at s n) ≡ read (Coarse.at (key s) n)
  readCommutes s n =
    trans (F.observationFactors consumer (Fine.at s n))
          (cong read (atCommutes s n))

  FineTarget : S → Set
  FineTarget s = target s ≡ true

  CoarseTarget : K → Set
  CoarseTarget k = read k ≡ true

  reachForward : (s : S) →
    Fine.Reaches FineTarget s → Coarse.Reaches CoarseTarget (key s)
  reachForward s (n , hit) = n , trans (sym (readCommutes s n)) hit

  reachBackward : (s : S) →
    Coarse.Reaches CoarseTarget (key s) → Fine.Reaches FineTarget s
  reachBackward s (n , hit) = n , trans (readCommutes s n) hit

  avoidForward : (s : S) →
    Fine.Avoids FineTarget s → Coarse.Avoids CoarseTarget (key s)
  avoidForward s avoid n hit = avoid n (trans (readCommutes s n) hit)

  avoidBackward : (s : S) →
    Coarse.Avoids CoarseTarget (key s) → Fine.Avoids FineTarget s
  avoidBackward s avoid n hit = avoid n (trans (sym (readCommutes s n)) hit)

  -- Exact consumer closure, not equality of histories. At each index
  -- candidates share the current coarse state, not necessarily the seed.
  -- Depth/iteration/version remain independent external coordinates.
  Index : Set
  Index = Cube.Index S Nat Nat Nat Nat

  surface : Nat → HT.HistoryTimeConsumerFibreSurface
  surface version = record
    { History = S ; Time = Nat ; Hidden = S ; Decision = Bool
    ; ConsumerVersion = Nat
    ; liveFibreAt = λ seed n candidate →
        key (Fine.at candidate n) ≡ key (Fine.at seed n)
    ; consumerAt = λ seed n candidate → target (Fine.at candidate n)
    ; consumerVersionAt = λ _ _ → version
    ; fibreReading = "same observed key at the declared original clock"
    ; consumerReading = "literal target readout"
    ; versionReading = "fixed consumer version; refinement does not revise"
    }

  closureAt : (i : Index) →
    HT.ConsumerClosedAt (surface (Cube.Index.version i))
      (Cube.Index.history i) (Cube.Index.time i)
  closureAt i left right l r =
    trans (F.observationFactors consumer (Fine.at left (Cube.Index.time i)))
      (trans (cong read (trans l (sym r)))
        (sym (F.observationFactors consumer (Fine.at right (Cube.Index.time i)))))

  -- Equal coarse keys imply equal future readouts at every offset.
  -- This is stronger than equality of the current target bit.
  sameKeyFuture : (left right : S) → key left ≡ key right →
    (n : Nat) → target (Fine.at left n) ≡ target (Fine.at right n)
  sameKeyFuture left right same n =
    trans (readCommutes left n)
      (trans (cong (λ k → read (Coarse.at k n)) same)
        (sym (readCommutes right n)))

  -- Existing depth-refinement owner: equal keys imply every finite
  -- future refinement relation, not merely equal terminal observations.
  sameKeyDepth : (depth : Nat) (left right : S) → key left ≡ key right →
    Future.RefinesToDepth depth target (λ (_ : ⊤) → step) left right
  sameKeyDepth zero left right same =
    trans (F.observationFactors consumer left)
      (trans (cong read same) (sym (F.observationFactors consumer right)))
  sameKeyDepth (suc depth) left right same =
    sameKeyDepth zero left right same ,
    λ _ → sameKeyDepth depth (step left) (step right)
      (trans (F.stepCommutes dynamics tt left)
        (trans (cong next same) (sym (F.stepCommutes dynamics tt right))))

  -- Signed trit is a READOUT of proof status; the evidence is retained.
  trit : ∀ {s} → Fine.Observation FineTarget s → T.Trit
  trit (Fine.reached _) = T.pos
  trit (Fine.excluded _) = T.neg
  trit (Fine.unresolved _ _) = T.zer

  liftRegion : (s : S) → Coarse.ClosedRegion CoarseTarget (key s) →
    Fine.Avoids FineTarget s
  liftRegion s certificate =
    avoidBackward s (Coarse.regionExcludesTarget certificate)

  -- Arbitrary finite coarse candidates can be tested independently.
  -- A completed finite certificate below closes without a time cutoff;
  -- no assertion that such a certificate exists for every S.
  module Certificate (seed : K) where
    record Marking : Set where
      field
        marked : K → Bool
        initial : marked seed ≡ true
        successor : (k : K) → marked k ≡ true → marked (next k) ≡ true
        disjoint : (k : K) → marked k ≡ true → CoarseTarget k → ⊥

    asRegion : Marking → Coarse.ClosedRegion CoarseTarget seed
    asRegion m = record
      { region = λ k → Marking.marked m k ≡ true
      ; initial = Marking.initial m
      ; closed = Marking.successor m
      ; excludes = Marking.disjoint m }

    excludesForever : Marking → Coarse.Avoids CoarseTarget seed
    excludesForever m = Coarse.regionExcludesTarget (asRegion m)

-- Reuse the finite ranked refinement theorem: the remaining domain-specific
-- proof is the actual finite partition code, strict split and rank bound.
-- Do not treat this conditional alias as a rank inhabitant for infinite S.
partitionStabilization :
  (process : Rank.RankedRefinementProcess) →
  (start : Rank.Code process) → Rank.StabilizationWitness process start
partitionStabilization = Rank.rankedRefinementStabilizes
