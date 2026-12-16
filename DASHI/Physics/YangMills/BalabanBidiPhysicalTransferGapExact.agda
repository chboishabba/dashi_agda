{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanBidiPhysicalTransferGapExact where

------------------------------------------------------------------------
-- ROUTE-NEUTRAL BIDI INTERMEDIATE FOR THE P.408 MASS-GAP EDGE
--
-- PRIMARY SOURCES
--
-- Martin Lüscher,
-- "Construction of a Selfadjoint, Strictly Positive Transfer Matrix for
-- Euclidean Lattice Gauge Theories", Communications in Mathematical Physics
-- 54 (1977), 283--292. DOI: 10.1007/BF01614090.
--
-- Tadeusz Bałaban,
-- "Propagators and Renormalization Transformations for Lattice Gauge
-- Theories. II", Communications in Mathematical Physics 96 (1984),
-- 223--250. DOI: 10.1007/BF01240221.
--
-- DASHI CONTRIBUTION
--
-- This module is a route-neutral bidi interface.  It does not prove the
-- physical forward estimate.  It prevents a route-specific producer from
-- being promoted unless the same cutoff-indexed object also satisfies the
-- backward transfer/pullback requirements consumed by the existing master.
--
-- A forward route may be CSK10, P33, a far-band estimate, or a direct signed
-- crossing.  All routes must land in this one object before the cutoff-
-- uniform mass-gap compiler is applied.
------------------------------------------------------------------------

open import Agda.Builtin.List using (List)
open import Agda.Builtin.Nat using (Nat)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; _≤_; _<_; _-_; _+_)
import Data.Rational.Properties as ℚP

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanP33TerminalScaleGapPullbackExact as Pullback
import DASHI.Physics.YangMills.BalabanCutoffUniformPhysicalTransferGapMasterExact as Master

record BidiPhysicalTransferGap : Set₁ where
  field
    -- The literal same family is indexed once.  Forward and backward data
    -- below are therefore unable to silently change witness, marks, or cut.
    terminalGapAt : Nat → ℚ
    lossesAt : Nat → List ℚ
    physicalGapAt : Nat → ℚ

    transferChainAt : ∀ cutoff →
      Pullback.GapTransferChain
        (physicalGapAt cutoff)
        (lossesAt cutoff)
        (terminalGapAt cutoff)

    strictLossBudgetAt : ∀ cutoff →
      Pullback.discountedLossBudgetStrictlyAdmissible
        (terminalGapAt cutoff) (lossesAt cutoff)

    commonMassFloor : ℚ
    commonMassFloorPositive : 0ℚ < commonMassFloor

    -- Forward edge: the physical producer supplies one common positive floor
    -- on the actual physical gap, not merely pointwise positivity.
    forwardFloorAt : ∀ cutoff →
      commonMassFloor ≤ physicalGapAt cutoff

    -- Backward edge: the same floor is admitted by the terminal-minus-loss
    -- pullback on the same indexed family.
    backwardFloorAt : ∀ cutoff →
      commonMassFloor ≤
        Pullback.pullBackGap (terminalGapAt cutoff) (lossesAt cutoff)

open BidiPhysicalTransferGap public

forwardFloorGivesPhysicalPositivity :
  (bidi : BidiPhysicalTransferGap) → ∀ cutoff →
  0ℚ < physicalGapAt bidi cutoff
forwardFloorGivesPhysicalPositivity bidi cutoff =
  ℚP.<-≤-trans
    (commonMassFloorPositive bidi)
    (forwardFloorAt bidi cutoff)

backwardFloorGivesPullbackPositivity :
  (bidi : BidiPhysicalTransferGap) → ∀ cutoff →
  0ℚ < Pullback.pullBackGap
    (terminalGapAt bidi cutoff) (lossesAt bidi cutoff)
backwardFloorGivesPullbackPositivity bidi cutoff =
  ℚP.<-≤-trans
    (commonMassFloorPositive bidi)
    (backwardFloorAt bidi cutoff)

-- The existing transfer-chain theorem is the backward-to-physical bridge.
-- Keeping this theorem separate makes the direction visible in the bidi
-- diagram and prevents a forward certificate from being mistaken for it.
backwardPullbackBelowPhysical :
  (bidi : BidiPhysicalTransferGap) → ∀ cutoff →
  Pullback.pullBackGap (terminalGapAt bidi cutoff) (lossesAt bidi cutoff)
  ≤ physicalGapAt bidi cutoff
backwardPullbackBelowPhysical bidi cutoff =
  Pullback.pullBackGapBelowFine (transferChainAt bidi cutoff)

-- The route-neutral object can feed the existing master directly through its
-- forward field.  This is the common consumer for all physical producers.
bidiToPhysicalTransferGap :
  BidiPhysicalTransferGap → Master.CutoffUniformPhysicalTransferGap
bidiToPhysicalTransferGap bidi = record
  { Master.CutoffUniformPhysicalTransferGap.physicalGapAt =
      physicalGapAt bidi
  ; Master.CutoffUniformPhysicalTransferGap.massFloor =
      commonMassFloor bidi
  ; Master.CutoffUniformPhysicalTransferGap.massFloorPositive =
      commonMassFloorPositive bidi
  ; Master.CutoffUniformPhysicalTransferGap.massFloorBelowEveryCutoff =
      forwardFloorAt bidi
  }

-- The same object can also be viewed as the older pullback-family surface.
-- This is an adapter, not a second producer and not a new physical premise.
bidiToPullbackFamily :
  BidiPhysicalTransferGap → Master.UniformGapPullbackFamily
bidiToPullbackFamily bidi = record
  { Master.UniformGapPullbackFamily.terminalGapAt = terminalGapAt bidi
  ; Master.UniformGapPullbackFamily.lossesAt = lossesAt bidi
  ; Master.UniformGapPullbackFamily.physicalGapAt = physicalGapAt bidi
  ; Master.UniformGapPullbackFamily.transferChainAt = transferChainAt bidi
  ; Master.UniformGapPullbackFamily.strictLossBudgetAt = strictLossBudgetAt bidi
  ; Master.UniformGapPullbackFamily.commonMassFloor = commonMassFloor bidi
  ; Master.UniformGapPullbackFamily.commonMassFloorPositive =
      commonMassFloorPositive bidi
  ; Master.UniformGapPullbackFamily.commonFloorBelowPulledBackGap =
      backwardFloorAt bidi
  }

-- Both projections produce the same common floor and the same physical
-- family.  This is the formal bidi identity used by downstream consumers.
bidiProjectionsShareFloor :
  (bidi : BidiPhysicalTransferGap) →
  Master.CutoffUniformPhysicalTransferGap.massFloor
    (bidiToPhysicalTransferGap bidi)
  ≡ Master.UniformGapPullbackFamily.commonMassFloor
    (bidiToPullbackFamily bidi)
bidiProjectionsShareFloor bidi = refl

bidiCompilerLevel : ProofLevel
bidiCompilerLevel = machineChecked

-- The physical forwardFloorAt field remains the actual P0 theorem.  The
-- compiler is closed; the physical inhabitant is intentionally conditional.
bidiPhysicalInstantiationLevel : ProofLevel
bidiPhysicalInstantiationLevel = conditional
