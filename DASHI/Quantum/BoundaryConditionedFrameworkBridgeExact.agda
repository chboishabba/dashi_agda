{-# OPTIONS --safe #-}
module DASHI.Quantum.BoundaryConditionedFrameworkBridgeExact where

open import DASHI.Core.Prelude
open import Agda.Builtin.Equality using (_≡_; refl)

import DASHI.Quantum.BoundaryConditionSourceRegistryExact as Sources
import DASHI.Quantum.DelayedChoiceEntanglementSwappingExact as Delayed
import DASHI.Quantum.TSVFStoriesExact as Stories
import DASHI.Quantum.PostSelectedCTCExact as PCTC

------------------------------------------------------------------------
-- LIMITED THREE-WAY BRIDGE
--
-- The common object proved here is only a boundary-conditioned selection
-- pattern.  It is not a physical equivalence theorem.  Delayed-choice
-- swapping is an ordinary quantum experiment, TSVF stories are a
-- pre/post-selected formalism, and P-CTCs are a postselected-teleportation
-- circuit proposal.  Their source ownership and semantic status remain
-- distinct.
------------------------------------------------------------------------

data BoundaryConditionedFramework : Set where
  delayedChoiceFramework : BoundaryConditionedFramework
  tsvfStoriesFramework : BoundaryConditionedFramework
  postSelectedCTCFramework : BoundaryConditionedFramework

data SharedBoundaryPattern : Set where
  boundaryConditionedSelection : SharedBoundaryPattern

sharedBoundaryPattern :
  BoundaryConditionedFramework → SharedBoundaryPattern
sharedBoundaryPattern _ = boundaryConditionedSelection

sharedPatternIsExactStructuralCommonality :
  (framework : BoundaryConditionedFramework) →
  sharedBoundaryPattern framework ≡ boundaryConditionedSelection
sharedPatternIsExactStructuralCommonality _ = refl

record BoundaryConditionedFrameworkBridge : Set₁ where
  constructor boundaryConditionedFrameworkBridge
  field
    delayedChoice : Delayed.DelayedChoiceExperiment
    stories : Stories.StrictNonseparableWitness
    postSelectedCTC : PCTC.PostSelectedCTC

    delayedChoiceSource : Sources.BoundaryConditionSource
    storiesSource : Sources.BoundaryConditionSource
    postSelectedCTCSource : Sources.BoundaryConditionSource

    sharedPattern : SharedBoundaryPattern
    delayedChoiceHasSharedPattern :
      sharedPattern ≡ sharedBoundaryPattern delayedChoiceFramework
    storiesHaveSharedPattern :
      sharedPattern ≡ sharedBoundaryPattern tsvfStoriesFramework
    pctcHasSharedPattern :
      sharedPattern ≡ sharedBoundaryPattern postSelectedCTCFramework

    frameworksArePhysicallyIdentical : Bool
    frameworksArePhysicallyIdenticalIsFalse :
      frameworksArePhysicallyIdentical ≡ false

    delayedChoiceIsPCTC : Bool
    delayedChoiceIsPCTCIsFalse : delayedChoiceIsPCTC ≡ false

    storiesArePCTC : Bool
    storiesArePCTCIsFalse : storiesArePCTC ≡ false

    structuralCommonalityIsPhysicalEquivalence : Bool
    structuralCommonalityIsPhysicalEquivalenceIsFalse :
      structuralCommonalityIsPhysicalEquivalence ≡ false

open BoundaryConditionedFrameworkBridge public

canonicalBoundaryConditionedFrameworkBridge : BoundaryConditionedFrameworkBridge
canonicalBoundaryConditionedFrameworkBridge =
  boundaryConditionedFrameworkBridge
    Delayed.canonicalDelayedChoiceExperiment
    Stories.canonicalStrictNonseparableWitness
    PCTC.canonicalPostSelectedCTC
    Sources.maEtAl2012DelayedChoice
    Sources.michalskiDraganStories
    Sources.lloydEtAl2011PCTC
    boundaryConditionedSelection
    refl refl refl
    false refl
    false refl
    false refl
    false refl

record BoundaryConditionedFrameworkBoundary : Set where
  constructor boundaryConditionedFrameworkBoundary
  field
    sourceAttributionPreserved : Bool
    delayedChoiceFiniteCarrierPaid : Bool
    delayedChoiceMarginalNoSignalPaid : Bool
    storiesFiniteCompatibilityPaid : Bool
    storiesFiniteStrictNonseparabilityPaid : Bool
    pctcFiniteTeleportationPaid : Bool
    pctcConsistencyFilterPaid : Bool
    fullPhysicalEquivalencePaid : Bool
    fullPhysicalEquivalencePaidIsFalse : fullPhysicalEquivalencePaid ≡ false

open BoundaryConditionedFrameworkBoundary public

canonicalBoundaryConditionedFrameworkBoundary : BoundaryConditionedFrameworkBoundary
canonicalBoundaryConditionedFrameworkBoundary =
  boundaryConditionedFrameworkBoundary
    true true true true true true true false refl
