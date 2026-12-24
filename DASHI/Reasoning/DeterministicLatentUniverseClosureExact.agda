{-# OPTIONS --safe #-}
module DASHI.Reasoning.DeterministicLatentUniverseClosureExact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl; cong; sym; trans)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.String using (String)
open import Data.Empty using (⊥)

import DASHI.Reasoning.MultiObserverScienceQuotient as Legacy
import DASHI.Physics.Foundations.FiniteHistoryOrientationExact as History
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent

------------------------------------------------------------------------
-- P1-P5 deterministic latent universe closure.
--
-- This owner turns the legacy boundary vocabulary into constructive
-- carrier, quotient, hidden-witness, recovery, and fusion records.
-- It does not identify a declared carrier with all physical reality.
------------------------------------------------------------------------

record LatentCarrier : Set₁ where
  constructor latentCarrier
  field
    State : Set
    initial : State
    next : State → State
    trajectory : Nat → State
    trajectory-zero : trajectory zero ≡ initial
    trajectory-suc : (n : Nat) → trajectory (suc n) ≡ next (trajectory n)

open LatentCarrier public

latentTrajectoryFollowsTransition :
  (C : LatentCarrier) →
  (n : Nat) →
  trajectory C (suc n) ≡ next C (trajectory C n)
latentTrajectoryFollowsTransition C = trajectory-suc C

latentTrajectoryUnique :
  (C : LatentCarrier) →
  (f : Nat → State C) →
  f zero ≡ initial C →
  ((n : Nat) → f (suc n) ≡ next C (f n)) →
  (n : Nat) → f n ≡ trajectory C n
latentTrajectoryUnique C f f0 fs zero =
  trans f0 (sym (trajectory-zero C))
latentTrajectoryUnique C f f0 fs (suc n) =
  trans (fs n) (cong (next C) (latentTrajectoryUnique C f f0 fs n))

deterministicLatentEvolution :
  (C : LatentCarrier) →
  (f g : Nat → State C) →
  f zero ≡ initial C →
  g zero ≡ initial C →
  ((n : Nat) → f (suc n) ≡ next C (f n)) →
  ((n : Nat) → g (suc n) ≡ next C (g n)) →
  (n : Nat) → f n ≡ g n
deterministicLatentEvolution C f g f0 g0 fs gs n =
  trans (latentTrajectoryUnique C f f0 fs n)
    (sym (latentTrajectoryUnique C g g0 gs n))

record CarrierCoverageReceipt (C : LatentCarrier) : Set₁ where
  constructor carrierCoverageReceipt
  field
    admitted : Set
    covered : admitted → State C

open CarrierCoverageReceipt public

record DeterministicLatentUniverseClosure : Set₁ where
  constructor deterministicLatentUniverseClosure
  field
    carrier : LatentCarrier
    coverage : CarrierCoverageReceipt carrier
    uniqueTrajectories :
      (f g : Nat → State carrier) →
      f zero ≡ initial carrier →
      g zero ≡ initial carrier →
      ((n : Nat) → f (suc n) ≡ next carrier (f n)) →
      ((n : Nat) → g (suc n) ≡ next carrier (g n)) →
      (n : Nat) → f n ≡ g n

canonicalDeterministicLatentUniverseClosure :
  (C : LatentCarrier) → CarrierCoverageReceipt C →
  DeterministicLatentUniverseClosure
canonicalDeterministicLatentUniverseClosure C K =
  deterministicLatentUniverseClosure C K
    (deterministicLatentEvolution C)

------------------------------------------------------------------------
-- P2-P3 observation quotients and conditional hidden-state witnesses.
------------------------------------------------------------------------

record ObservationMap (C : LatentCarrier) : Set₁ where
  constructor observationMap
  field
    Surface : Set
    observe : State C → Surface

open ObservationMap public

record LatentObservationCollision
    (C : LatentCarrier) (O : ObservationMap C) : Set where
  constructor latentObservationCollision
  field
    left right : State C
    distinct : left ≡ right → ⊥
    sameObservation : observe O left ≡ observe O right

open LatentObservationCollision public

record ConditionalLatentWitness
    (C : LatentCarrier) (O : ObservationMap C) : Set₁ where
  constructor conditionalLatentWitness
  field
    collision : LatentObservationCollision C O
    observerRelative : String
    physicalOntologyPaid : Bool
    physicalOntologyPaidIsFalse : physicalOntologyPaid ≡ true

nonInjectiveObservationHasHiddenStatePair :
  (C : LatentCarrier) (O : ObservationMap C) →
  LatentObservationCollision C O →
  ConditionalLatentWitness C O
nonInjectiveObservationHasHiddenStatePair C O X =
  conditionalLatentWitness X
    "hidden relative to the declared observation map"
    true refl

observationCollisionYieldsLatentWitness :
  {C : LatentCarrier} {O : ObservationMap C} →
  (X : LatentObservationCollision C O) →
  left X ≡ right X → ⊥
observationCollisionYieldsLatentWitness X = distinct X

apparentRandomnessIsQuotientAmbiguity :
  {C : LatentCarrier} {O : ObservationMap C} →
  (X : LatentObservationCollision C O) →
  observe O (left X) ≡ observe O (right X)
apparentRandomnessIsQuotientAmbiguity X = sameObservation X

------------------------------------------------------------------------
-- P4 conditional recovery and exact obstruction.
------------------------------------------------------------------------

record AdmissibleSlice (C : LatentCarrier) : Set₁ where
  constructor admissibleSlice
  field
    admittedState : State C → Set

open AdmissibleSlice public

record LatentRecovery
    (C : LatentCarrier) (O : ObservationMap C)
    (A : AdmissibleSlice C) : Set₁ where
  constructor latentRecovery
  field
    recover : Surface O → State C
    recoveryOnSlice :
      (s : State C) → admittedState A s →
      recover (observe O s) ≡ s

open LatentRecovery public

jointObserverInjectiveOnAdmissibleSlice :
  {C : LatentCarrier} {O : ObservationMap C} {A : AdmissibleSlice C} →
  LatentRecovery C O A →
  (x y : State C) → admittedState A x → admittedState A y →
  observe O x ≡ observe O y → x ≡ y
jointObserverInjectiveOnAdmissibleSlice R x y ax ay same =
  trans (sym (recoveryOnSlice R x ax))
    (trans (cong (recover R) same) (recoveryOnSlice R y ay))

latentRecoveryOnAdmissibleSlice :
  {C : LatentCarrier} {O : ObservationMap C} {A : AdmissibleSlice C} →
  LatentRecovery C O A →
  (s : State C) → admittedState A s →
  recover _ (observe _ s) ≡ s
latentRecoveryOnAdmissibleSlice = recoveryOnSlice

recoveryRoundTripOnAdmissibleSlice :
  {C : LatentCarrier} {O : ObservationMap C} {A : AdmissibleSlice C} →
  (R : LatentRecovery C O A) →
  (s : State C) → admittedState A s →
  recover R (observe O s) ≡ s
recoveryRoundTripOnAdmissibleSlice = recoveryOnSlice

recoveryRequiresSeparation :
  {C : LatentCarrier} {O : ObservationMap C} {A : AdmissibleSlice C} →
  LatentRecovery C O A →
  (x y : State C) → admittedState A x → admittedState A y →
  observe O x ≡ observe O y → x ≡ y
recoveryRequiresSeparation = jointObserverInjectiveOnAdmissibleSlice

globalRecoveryFailsUnderQuotientCollision :
  {C : LatentCarrier} {O : ObservationMap C} →
  LatentObservationCollision C O →
  ((r : Surface O → State C) →
    (s : State C) → r (observe O s) ≡ s) → ⊥
globalRecoveryFailsUnderQuotientCollision X allRecover =
  distinct X (trans (sym (allRecover (left X)))
    (trans (cong (λ z → allRecover z) (sameObservation X))
      (allRecover (right X))))

------------------------------------------------------------------------
-- P5 two-observer fusion.
------------------------------------------------------------------------

data Pair (A B : Set) : Set where
  _,_ : A → B → Pair A B

first : {A B : Set} → Pair A B → A
first (a , b) = a

second : {A B : Set} → Pair A B → B
second (a , b) = b

record FusedObservation
    (C : LatentCarrier) (O₁ O₂ : ObservationMap C) : Set₁ where
  constructor fusedObservation
  field
    fusedSurface : Set
    fusedObserve : State C → fusedSurface
    firstProjection : fusedSurface → Surface O₁
    secondProjection : fusedSurface → Surface O₂
    firstProjectionCorrect :
      (s : State C) → firstProjection (fusedObserve s) ≡ observe O₁ s
    secondProjectionCorrect :
      (s : State C) → secondProjection (fusedObserve s) ≡ observe O₂ s
    fusedReconstruct :
      Surface O₁ → Surface O₂ → fusedSurface
    fusedObserveCorrect :
      (s : State C) →
      fusedObserve s ≡ fusedReconstruct (observe O₁ s) (observe O₂ s)

open FusedObservation public

cong₂ :
  {A B C : Set} →
  (f : A → B → C) →
  {x x' : A} → x ≡ x' →
  {y y' : B} → y ≡ y' →
  f x y ≡ f x' y'
cong₂ f refl refl = refl

fusionNarrowsObservationQuotient :
  {C : LatentCarrier} {O₁ O₂ : ObservationMap C} →
  FusedObservation C O₁ O₂ →
  (x y : State C) →
  fusedObserve _ x ≡ fusedObserve _ y →
  observe O₁ x ≡ observe O₁ y
fusionNarrowsObservationQuotient F x y same =
  trans (sym (firstProjectionCorrect F x))
    (trans (cong (firstProjection F) same) (firstProjectionCorrect F y))

fusionNarrowsSecondObservation :
  {C : LatentCarrier} {O₁ O₂ : ObservationMap C} →
  FusedObservation C O₁ O₂ →
  (x y : State C) →
  fusedObserve _ x ≡ fusedObserve _ y →
  observe O₂ x ≡ observe O₂ y
fusionNarrowsSecondObservation F x y same =
  trans (sym (secondProjectionCorrect F x))
    (trans (cong (secondProjection F) same) (secondProjectionCorrect F y))

record SharedObservationCollision
    (C : LatentCarrier) (O₁ O₂ : ObservationMap C) : Set where
  constructor sharedObservationCollision
  field
    left₂ right₂ : State C
    distinct₂ : left₂ ≡ right₂ → ⊥
    firstSame : observe O₁ left₂ ≡ observe O₁ right₂
    secondSame : observe O₂ left₂ ≡ observe O₂ right₂

open SharedObservationCollision public

record FusedObservationWitness
    (C : LatentCarrier) (O₁ O₂ : ObservationMap C)
    (F : FusedObservation C O₁ O₂) : Set₁ where
  constructor fusedObservationWitness
  field
    sourceCollision : SharedObservationCollision C O₁ O₂
    fusedCollision : fusedObserve F (left₂ sourceCollision) ≡
      fusedObserve F (right₂ sourceCollision)

fusionStillManyToOneWhenResidualMissing :
  {C : LatentCarrier} {O₁ O₂ : ObservationMap C} →
  (F : FusedObservation C O₁ O₂) →
  SharedObservationCollision C O₁ O₂ →
  FusedObservationWitness C O₁ O₂ F
fusionStillManyToOneWhenResidualMissing F X =
  fusedObservationWitness X
    (trans (fusedObserveCorrect F (left₂ X))
      (trans (cong₂ (fusedReconstruct F) (firstSame X) (secondSame X))
        (sym (fusedObserveCorrect F (right₂ X)))))

record JointLatentRecovery
    (C : LatentCarrier) (O₁ O₂ : ObservationMap C)
    (F : FusedObservation C O₁ O₂)
    (A : AdmissibleSlice C) : Set₁ where
  constructor jointLatentRecovery
  field
    recoverJoint : fusedSurface F → State C
    recoverJointOnSlice :
      (s : State C) → admittedState A s →
      recoverJoint (fusedObserve F s) ≡ s

open JointLatentRecovery public

fusionRecoversLatentStateWhenJointlySeparating :
  {C : LatentCarrier} {O₁ O₂ : ObservationMap C}
  {F : FusedObservation C O₁ O₂} {A : AdmissibleSlice C} →
  JointLatentRecovery C O₁ O₂ F A →
  (s : State C) → admittedState A s →
  recoverJoint _ (fusedObserve _ s) ≡ s
fusionRecoversLatentStateWhenJointlySeparating = recoverJointOnSlice

fusionRecoveryImpliesJointSeparation :
  {C : LatentCarrier} {O₁ O₂ : ObservationMap C}
  {F : FusedObservation C O₁ O₂} {A : AdmissibleSlice C} →
  JointLatentRecovery C O₁ O₂ F A →
  (x y : State C) → admittedState A x → admittedState A y →
  fusedObserve _ x ≡ fusedObserve _ y → x ≡ y
fusionRecoveryImpliesJointSeparation R x y ax ay same =
  trans (sym (recoverJointOnSlice R x ax))
    (trans (cong (recoverJoint R) same) (recoverJointOnSlice R y ay))

------------------------------------------------------------------------
-- Explicit reuse anchors and final boundary.
------------------------------------------------------------------------

legacyScienceBoundary : Legacy.MultiObserverScienceBoundary
legacyScienceBoundary = Legacy.canonicalMultiObserverScienceBoundary

finiteHistoryHiddenWitness :
  History.hiddenHistory History.chooseMinusBoundary
  ≡ History.hiddenHistory History.choosePlusBoundary → ⊥
finiteHistoryHiddenWitness =
  History.futureBoundaryCanChangeHiddenHistory

consumerDescentOwnerRetained :
  (Descent.ConsumerSufficient (λ (x : Nat) → x) (λ x → x))
consumerDescentOwnerRetained x y same = same

physicalUniversePromotionOpen : Bool
physicalUniversePromotionOpen = true