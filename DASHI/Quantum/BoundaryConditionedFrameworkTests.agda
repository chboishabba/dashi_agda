{-# OPTIONS --safe #-}
module DASHI.Quantum.BoundaryConditionedFrameworkTests where

open import Agda.Builtin.Equality using (_≡_; refl)

import DASHI.Quantum.DelayedChoiceEntanglementSwappingExact as Delayed
import DASHI.Quantum.TSVFStoriesExact as Stories
import DASHI.Quantum.PostSelectedCTCExact as PCTC
import DASHI.Quantum.BoundaryConditionedFrameworkBridgeExact as Bridge

delayedChoiceMarginalRegression :
  Delayed.bellEndpointMarginal Delayed.endpoint00
  ≡ Delayed.productEndpointMarginal Delayed.endpoint00
delayedChoiceMarginalRegression =
  Delayed.sameEndpointMarginalAfterChoice Delayed.endpoint00

storyStrictnessRegression :
  Stories.StrictNonseparableWitness
storyStrictnessRegression = Stories.canonicalStrictNonseparableWitness

pctcConsistencyRegression :
  PCTC.normalisedLoopWeight PCTC.grandfatherParadoxLoop ≡ 0
pctcConsistencyRegression = PCTC.grandfatherParadoxIsRemovedByPostselection

sharedPatternRegression :
  Bridge.sharedBoundaryPattern Bridge.delayedChoiceFramework
  ≡ Bridge.sharedBoundaryPattern Bridge.postSelectedCTCFramework
sharedPatternRegression = refl

physicalIdentityRemainsUnpaid :
  Bridge.frameworksArePhysicallyIdentical
    Bridge.canonicalBoundaryConditionedFrameworkBridge ≡ false
physicalIdentityRemainsUnpaid = refl
