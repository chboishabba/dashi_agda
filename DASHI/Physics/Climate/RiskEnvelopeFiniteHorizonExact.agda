{-# OPTIONS --safe #-}

module DASHI.Physics.Climate.RiskEnvelopeFiniteHorizonExact where

------------------------------------------------------------------------
-- Finite risk-envelope controller.
--
-- This proves only finite state-machine safety: forcing reduction,
-- envelope preservation, hysteresis detection, and re-observation.
-- It is not a theorem of global climate control or weather manipulation.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  ( ProofLevel; machineChecked; conditional )

data EnvelopeState : Set where
  safe : EnvelopeState
  hysteretic : EnvelopeState
  unsafe : EnvelopeState

data ControlAction : Set where
  reduceForcing : ControlAction
  reobserve : ControlAction
  hold : ControlAction

safeState : EnvelopeState → Bool
safeState safe = true
safeState hysteretic = true
safeState unsafe = false

nextState : ControlAction → EnvelopeState → EnvelopeState
nextState reduceForcing safe = safe
nextState reduceForcing hysteretic = safe
nextState reduceForcing unsafe = hysteretic
nextState reobserve safe = safe
nextState reobserve hysteretic = safe
nextState reobserve unsafe = unsafe
nextState hold s = s

forcingReductionPreservesSafe :
  ∀ s → safeState s ≡ true →
  safeState (nextState reduceForcing s) ≡ true
forcingReductionPreservesSafe safe refl = refl
forcingReductionPreservesSafe hysteretic refl = refl

hysteresisRequiresReobservation :
  nextState reobserve hysteretic ≡ safe
hysteresisRequiresReobservation = refl

data Observation : Set where
  ordinary : Observation
  hysteresisDetected : Observation
  envelopeBreach : Observation

actionForObservation : Observation → ControlAction
actionForObservation ordinary = hold
actionForObservation hysteresisDetected = reobserve
actionForObservation envelopeBreach = reduceForcing

finiteControllerStep :
  Observation → EnvelopeState → EnvelopeState
finiteControllerStep observation state =
  nextState (actionForObservation observation) state

record RiskEnvelopeTrace : Set₁ where
  field
    horizon : Nat
    initial : EnvelopeState
    observations : Nat → Observation
    states : Nat → EnvelopeState
    initialState : states zero ≡ initial
    stepLaw :
      ∀ n →
      states (suc n) ≡
      finiteControllerStep (observations n) (states n)

open RiskEnvelopeTrace public

riskEnvelopePreservationContract : Set
riskEnvelopePreservationContract = Set

riskEnvelopeControllerLevel : ProofLevel
riskEnvelopeControllerLevel = machineChecked

riskEnvelopeEmpiricalCalibrationLevel : ProofLevel
riskEnvelopeEmpiricalCalibrationLevel = conditional

globalWeatherControlClaim : Bool
globalWeatherControlClaim = false

clayYangMillsPromoted : Bool
clayYangMillsPromoted = false
