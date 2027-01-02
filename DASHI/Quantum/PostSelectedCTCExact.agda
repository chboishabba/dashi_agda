{-# OPTIONS --safe #-}
module DASHI.Quantum.PostSelectedCTCExact where

open import DASHI.Core.Prelude
open import Agda.Builtin.Equality using (_≡_; refl)

import DASHI.Quantum.BoundaryConditionSourceRegistryExact as Sources

------------------------------------------------------------------------
-- FINITE POST-SELECTED-CTC CIRCUIT SURFACE
--
-- Source: Lloyd et al., Physical Review Letters 106, 040403 (2011),
-- DOI 10.1103/PhysRevLett.106.040403.  This is a finite circuit-level
-- reconstruction of the postselected-teleportation and consistency-filter
-- shape.  It is not a claim that a spacetime CTC has been built.
------------------------------------------------------------------------

data CTCInput : Set where
  ctcInputZero ctcInputOne : CTCInput

data CTCOutput : Set where
  ctcOutputZero ctcOutputOne : CTCOutput

data BellProjectionResult : Set where
  bellProjectionAccepted bellProjectionRejected : BellProjectionResult

data LoopCase : Set where
  consistentZeroLoop consistentOneLoop grandfatherParadoxLoop : LoopCase

data BellResource : Set where
  maximallyEntangledBellResource : BellResource

data TeleportationCircuit : Set where
  bellResourceAndPostselectedTeleportation : TeleportationCircuit

bellResource : TeleportationCircuit → BellResource
bellResource bellResourceAndPostselectedTeleportation =
  maximallyEntangledBellResource

bellProjection : TeleportationCircuit → LoopCase → BellProjectionResult
bellProjection _ consistentZeroLoop = bellProjectionAccepted
bellProjection _ consistentOneLoop = bellProjectionAccepted
bellProjection _ grandfatherParadoxLoop = bellProjectionRejected

rawLoopWeight : LoopCase → Nat
rawLoopWeight consistentZeroLoop = 1
rawLoopWeight consistentOneLoop = 1
rawLoopWeight grandfatherParadoxLoop = 0

-- The finite normaliser is the exact branch-level analogue of conditioning on
-- a nonzero postselection event.  It is intentionally not presented as a full
-- density-matrix trace quotient.
normaliseWeight : Nat → Nat
normaliseWeight zero = 0
normaliseWeight (suc _) = 1

normalisedLoopWeight : LoopCase → Nat
normalisedLoopWeight loop = normaliseWeight (rawLoopWeight loop)

consistentZeroAccepted :
  bellProjection bellResourceAndPostselectedTeleportation consistentZeroLoop
  ≡ bellProjectionAccepted
consistentZeroAccepted = refl

consistentOneAccepted :
  bellProjection bellResourceAndPostselectedTeleportation consistentOneLoop
  ≡ bellProjectionAccepted
consistentOneAccepted = refl

grandfatherParadoxRejected :
  bellProjection bellResourceAndPostselectedTeleportation grandfatherParadoxLoop
  ≡ bellProjectionRejected
grandfatherParadoxRejected = refl

grandfatherParadoxHasZeroAmplitude :
  rawLoopWeight grandfatherParadoxLoop ≡ 0
grandfatherParadoxHasZeroAmplitude = refl

consistentZeroHasUnitNormalisedWeight :
  normalisedLoopWeight consistentZeroLoop ≡ 1
consistentZeroHasUnitNormalisedWeight = refl

consistentOneHasUnitNormalisedWeight :
  normalisedLoopWeight consistentOneLoop ≡ 1
consistentOneHasUnitNormalisedWeight = refl

grandfatherParadoxIsRemovedByPostselection :
  normalisedLoopWeight grandfatherParadoxLoop ≡ 0
grandfatherParadoxIsRemovedByPostselection = refl

postselectedTeleport : CTCInput → CTCOutput
postselectedTeleport ctcInputZero = ctcOutputZero
postselectedTeleport ctcInputOne = ctcOutputOne

selectedInputOutput : CTCInput → CTCOutput
selectedInputOutput ctcInputZero = ctcOutputZero
selectedInputOutput ctcInputOne = ctcOutputOne

teleportationPreservesSelectedInput :
  (input : CTCInput) →
  postselectedTeleport input ≡ selectedInputOutput input
teleportationPreservesSelectedInput ctcInputZero = refl
teleportationPreservesSelectedInput ctcInputOne = refl

record PostSelectedCTC : Set where
  constructor postSelectedCTC
  field
    circuit : TeleportationCircuit
    bellProjectionPresent : Bool
    postselectionPresent : Bool
    renormalisedMapPresent : Bool
    inconsistentBranchHasZeroWeight : Bool
    actualSpacetimeCTCConstructed : Bool
    ordinaryUnitaryWithoutPostselection : Bool

open PostSelectedCTC public

canonicalPostSelectedCTC : PostSelectedCTC
canonicalPostSelectedCTC =
  postSelectedCTC
    bellResourceAndPostselectedTeleportation
    true true true true false false

record PostSelectedCTCBoundary : Set where
  constructor postSelectedCTCBoundary
  field
    source : Sources.BoundaryConditionSource
    finiteCircuitConstructed : Bool
    consistencyFilterConstructed : Bool
    zeroAmplitudeBranchConstructed : Bool
    pctcIsOrdinaryDelayedChoiceExperiment : Bool
    pctcIsIdenticalToTSVF : Bool
    physicalCTCOrTimeMachineConstructed : Bool

open PostSelectedCTCBoundary public

canonicalPostSelectedCTCBoundary : PostSelectedCTCBoundary
canonicalPostSelectedCTCBoundary =
  postSelectedCTCBoundary
    Sources.lloydEtAl2011PCTC
    true true true false false false
