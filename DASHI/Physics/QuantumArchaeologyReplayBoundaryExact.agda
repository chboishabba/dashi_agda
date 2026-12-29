{-# OPTIONS --safe #-}
module DASHI.Physics.QuantumArchaeologyReplayBoundaryExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.String using (String)
open import Agda.Builtin.List using (List; []; _∷_)

import DASHI.Biology.SpectralMemoryCausalConeExact as CausalCone

------------------------------------------------------------------------
-- QUANTUM-ARCHAEOLOGY REPLAY BOUNDARY
--
-- This module closes the reusable information-theoretic cut behind the
-- quantum-archaeology discussion.  It does not claim that an ordinary wall
-- retains a quantum recording.  It separates:
--
--   (1) exact replay when a sufficient retained coordinate exists;
--   (2) impossibility when the available observation is non-injective; and
--   (3) the engineering conditions required before either theorem can be
--       instantiated by a physical device.
--
-- No postulate, physical promotion, or silent inverse is used.
------------------------------------------------------------------------

data Bottom : Set where

notEq : {A : Set} → A → A → Set
notEq x y = x ≡ y → Bottom

symEq : {A : Set} {x y : A} → x ≡ y → y ≡ x
symEq refl = refl

transEq : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
transEq refl q = q

trueNotFalse : true ≡ false → Bottom
trueNotFalse ()

------------------------------------------------------------------------
-- Exact retained-state replay

record ReplayKernel : Set₁ where
  field
    Source : Set
    Retained : Set
    retain : Source → Retained
    decode : Retained → Source
    decodeRetain : (source : Source) →
      decode (retain source) ≡ source

open ReplayKernel public

record ExactReplayCertificate (K : ReplayKernel) : Set₁ where
  field
    replay :
      (source : Source K) →
      decode K (retain K source) ≡ source

canonicalExactReplayCertificate :
  (K : ReplayKernel) → ExactReplayCertificate K
canonicalExactReplayCertificate K =
  record
    { replay = decodeRetain K
    }

------------------------------------------------------------------------
-- The observation must be sufficient, not merely suggestive.
--
-- The factorisation law says that the retained coordinate is the complete
-- input to the decoder.  A physical claim must provide this law, or an
-- equivalent same-object witness, rather than merely naming tomography,
-- entropy, phonons, or error correction.

record SufficientRetainedObservation (K : ReplayKernel) : Set₁ where
  field
    observation : Source K → Retained K
    observationAgreesWithRetention :
      (source : Source K) →
      observation source ≡ retain K source

canonicalSufficientObservation :
  (K : ReplayKernel) → SufficientRetainedObservation K
canonicalSufficientObservation K =
  record
    { observation = retain K
    ; observationAgreesWithRetention = λ source → refl
    }

------------------------------------------------------------------------
-- Exact non-recovery from a collapsed local observation.
--
-- This is the finite counterexample used by the boundary: two distinct
-- source histories may have exactly the same available observation.  No
-- decoder of that observation can recover both histories.  It is the
-- formal core of the information-leakage objection.

data Unit : Set where
  tt : Unit

constantObservation : Bool → Unit
constantObservation _ = tt

record BinaryDecoderWitness : Set where
  field
    decoder : Unit → Bool
    decodesTrueSource : decoder tt ≡ true
    decodesFalseSource : decoder tt ≡ false

binaryDecoderImpossible : BinaryDecoderWitness → Bottom
binaryDecoderImpossible witness =
  trueNotFalse
    (transEq
      (symEq (BinaryDecoderWitness.decodesTrueSource witness))
      (BinaryDecoderWitness.decodesFalseSource witness))

record NonInjectiveObservationWitness : Set₁ where
  field
    sourceLeft sourceRight : Bool
    sourceLeftIsTrue : sourceLeft ≡ true
    sourceRightIsFalse : sourceRight ≡ false
    sameObservedValue :
      constantObservation sourceLeft ≡ constantObservation sourceRight
    sourceValuesDistinct : notEq sourceLeft sourceRight

canonicalNonInjectiveObservationWitness :
  NonInjectiveObservationWitness
canonicalNonInjectiveObservationWitness =
  record
    { sourceLeft = true
    ; sourceRight = false
    ; sourceLeftIsTrue = refl
    ; sourceRightIsFalse = refl
    ; sameObservedValue = refl
    ; sourceValuesDistinct = trueNotFalse
    }

------------------------------------------------------------------------
-- A causal cone can support replay only on its demanded retained
-- coordinates.  The existing causal-cone induction supplies the exact
-- local theorem; this adapter makes that dependency explicit without
-- asserting that an arbitrary material satisfies the cone hypotheses.

record CausalReplayAdapter (I X : Set) : Set₁ where
  field
    cone : CausalCone.Cone I X

------------------------------------------------------------------------
-- Physical lanes and their promotion boundary

data ReplayLane : Set where
  liveClassicalVibrationMeasurement : ReplayLane
  activelyMonitoredEngineeredMemory : ReplayLane
  closedSystemControlledEcho : ReplayLane
  ordinaryPostHocRoomTemperatureReplay : ReplayLane

data ReplayPromotion : Set where
  admittedFiniteReplay : ReplayPromotion
  conditionalEngineeredReplay : ReplayPromotion
  notAdmittedOrdinaryHistoricalReplay : ReplayPromotion

record EngineeredReplayPrerequisites : Set where
  field
    sourcePreparedBeforeEvent : Bool
    retainedCoordinateMeasuredDuringEvent : Bool
    environmentOrLeakageCaptured : Bool
    decoderRightInverseSupplied : Bool
    calibrationAndSameObjectIdentitySupplied : Bool

record QuantumArchaeologyScopeDecision : Set₁ where
  field
    liveClassicalLane : Bool
    liveClassicalLaneIsTrue : liveClassicalLane ≡ true

    engineeredMemoryLane : Bool
    engineeredMemoryLaneIsTrue : engineeredMemoryLane ≡ true

    closedSystemEchoLane : Bool
    closedSystemEchoLaneIsTrue : closedSystemEchoLane ≡ true

    ordinaryPostHocReplay : Bool
    ordinaryPostHocReplayIsFalse : ordinaryPostHocReplay ≡ false

    finiteReplayRequiresRightInverse : Bool
    finiteReplayRequiresRightInverseIsTrue :
      finiteReplayRequiresRightInverse ≡ true

    leakageDestroysUnqualifiedReplay : Bool
    leakageDestroysUnqualifiedReplayIsTrue :
      leakageDestroysUnqualifiedReplay ≡ true

    tomographyNamesDoNotSupplyRetention : Bool
    tomographyNamesDoNotSupplyRetentionIsTrue :
      tomographyNamesDoNotSupplyRetention ≡ true

    physicalQuantumPromotion : Bool
    physicalQuantumPromotionIsFalse : physicalQuantumPromotion ≡ false

    notes : List String

canonicalQuantumArchaeologyScopeDecision :
  QuantumArchaeologyScopeDecision
canonicalQuantumArchaeologyScopeDecision =
  record
    { liveClassicalLane = true
    ; liveClassicalLaneIsTrue = refl
    ; engineeredMemoryLane = true
    ; engineeredMemoryLaneIsTrue = refl
    ; closedSystemEchoLane = true
    ; closedSystemEchoLaneIsTrue = refl
    ; ordinaryPostHocReplay = false
    ; ordinaryPostHocReplayIsFalse = refl
    ; finiteReplayRequiresRightInverse = true
    ; finiteReplayRequiresRightInverseIsTrue = refl
    ; leakageDestroysUnqualifiedReplay = true
    ; leakageDestroysUnqualifiedReplayIsTrue = refl
    ; tomographyNamesDoNotSupplyRetention = true
    ; tomographyNamesDoNotSupplyRetentionIsTrue = refl
    ; physicalQuantumPromotion = false
    ; physicalQuantumPromotionIsFalse = refl
    ; notes =
        "exact replay is conditional on a retained sufficient coordinate"
        ∷ "an observation collision is an exact obstruction to universal replay"
        ∷ "ordinary material is not promoted to an engineered quantum memory"
        ∷ "live sensing and pre-engineered memory remain distinct consumers"
        ∷ []
    }

canonicalOrdinaryPostHocReplayFalse :
  QuantumArchaeologyScopeDecision.ordinaryPostHocReplay
    canonicalQuantumArchaeologyScopeDecision ≡ false
canonicalOrdinaryPostHocReplayFalse = refl

canonicalPhysicalQuantumPromotionFalse :
  QuantumArchaeologyScopeDecision.physicalQuantumPromotion
    canonicalQuantumArchaeologyScopeDecision ≡ false
canonicalPhysicalQuantumPromotionFalse = refl

------------------------------------------------------------------------
-- The retained-coordinate theorem is the formal completion target:
-- once a concrete physical source supplies a ReplayKernel, the theorem is
-- already kernel-level.  The unresolved question is physical instantiation,
-- not an untyped decoder trick.
------------------------------------------------------------------------

exactReplayRequiresNoAdditionalPhysics :
  (K : ReplayKernel) →
  (source : Source K) →
  decode K (retain K source) ≡ source
exactReplayRequiresNoAdditionalPhysics K =
  ReplayKernel.decodeRetain K
