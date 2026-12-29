{-# OPTIONS --safe #-}
module DASHI.Physics.QuantumArchaeologyReplayBoundaryExactTest where

open import Agda.Builtin.Bool using (false; true)
open import Agda.Builtin.Equality using (_≡_; refl)

import DASHI.Physics.QuantumArchaeologyReplayBoundaryExact as Q

scopeDecisionOrdinaryReplayIsFalse :
  Q.QuantumArchaeologyScopeDecision.ordinaryPostHocReplay
    Q.canonicalQuantumArchaeologyScopeDecision ≡ false
scopeDecisionOrdinaryReplayIsFalse =
  Q.canonicalOrdinaryPostHocReplayFalse

scopeDecisionPhysicalPromotionIsFalse :
  Q.QuantumArchaeologyScopeDecision.physicalQuantumPromotion
    Q.canonicalQuantumArchaeologyScopeDecision ≡ false
scopeDecisionPhysicalPromotionIsFalse =
  Q.canonicalPhysicalQuantumPromotionFalse

nonInjectiveWitnessHasEqualObservation :
  Q.NonInjectiveObservationWitness.sameObservedValue
    Q.canonicalNonInjectiveObservationWitness
  ≡ refl
nonInjectiveWitnessHasEqualObservation = refl
