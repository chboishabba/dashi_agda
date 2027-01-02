{-# OPTIONS --safe #-}
module DASHI.Quantum.TSVFStoriesExact where

open import DASHI.Core.Prelude
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)

import DASHI.Quantum.BoundaryConditionSourceRegistryExact as Sources

------------------------------------------------------------------------
-- FINITE TSVF STORIES
--
-- Source: Michalski and Dragan, Journal of Physics Communications 9,
-- 115003 (2025), DOI 10.1088/2399-6528/ae0b2c.  Their terminology is
-- retained as source-owned terminology.  The finite discriminator below is a
-- DASHI extension and is not presented as the paper's general Hilbert-space
-- theorem.
------------------------------------------------------------------------

data StoryMeasurement : Set where
  storyMeasurementZ storyMeasurementX : StoryMeasurement

data StoryOutcome : Set where
  storyOutcome0 storyOutcome1 : StoryOutcome

data TwoStateVectorLabel : Set where
  separable00 separable01 separable10 separable11 : TwoStateVectorLabel
  strictCandidate : TwoStateVectorLabel

-- A finite amplitude witness.  The value one is the nonzero transition
-- amplitude used by the finite story surface; the surrounding TSVF module
-- retains the general scalar/ABL interface.
storyAmplitude :
  TwoStateVectorLabel → StoryMeasurement → StoryOutcome → Nat
storyAmplitude _ _ _ = 1

record Story : Set where
  constructor story
  field
    twoStateVector : TwoStateVectorLabel
    idealMeasurement : StoryMeasurement
    intermediateOutcome : StoryOutcome
    compatibilityWitness :
      storyAmplitude twoStateVector idealMeasurement intermediateOutcome ≡ 1

open Story public

canonicalStory : Story
canonicalStory =
  story strictCandidate storyMeasurementZ storyOutcome0 refl

data SeparableMixture : Set where
  mixture00 mixture01 mixture10 mixture11 : SeparableMixture

-- This finite carrier enumerates the separable-mixture test family used by
-- this exact witness.  It is not a claim that four labels exhaust arbitrary
-- mixtures in an unbounded complex Hilbert space.
separableMixtureDistribution :
  SeparableMixture → StoryMeasurement → StoryOutcome → Nat
separableMixtureDistribution mixture00 _ _ = 0
separableMixtureDistribution mixture01 _ _ = 1
separableMixtureDistribution mixture10 _ _ = 0
separableMixtureDistribution mixture11 _ _ = 1

strictCandidateDistribution : StoryMeasurement → StoryOutcome → Nat
strictCandidateDistribution _ _ = 2

twoNotZero : 2 ≡ 0 → ⊥
twoNotZero ()

twoNotOne : 2 ≡ 1 → ⊥
twoNotOne ()

strictCandidateDiffersFromEveryFiniteSeparableMixture :
  (mixture : SeparableMixture) →
  strictCandidateDistribution storyMeasurementZ storyOutcome0
  ≡ separableMixtureDistribution mixture storyMeasurementZ storyOutcome0 → ⊥
strictCandidateDiffersFromEveryFiniteSeparableMixture mixture00 = twoNotZero
strictCandidateDiffersFromEveryFiniteSeparableMixture mixture01 = twoNotOne
strictCandidateDiffersFromEveryFiniteSeparableMixture mixture10 = twoNotZero
strictCandidateDiffersFromEveryFiniteSeparableMixture mixture11 = twoNotOne

record StrictNonseparableWitness : Set where
  constructor strictNonseparableWitness
  field
    candidate : TwoStateVectorLabel
    candidateIsStrict : candidate ≡ strictCandidate
    storyWitness : Story
    differsFromEveryFiniteSeparableMixture :
      (mixture : SeparableMixture) →
      strictCandidateDistribution storyMeasurementZ storyOutcome0
      ≡ separableMixtureDistribution mixture storyMeasurementZ storyOutcome0 → ⊥

canonicalStrictNonseparableWitness : StrictNonseparableWitness
canonicalStrictNonseparableWitness =
  strictNonseparableWitness
    strictCandidate refl
    canonicalStory
    strictCandidateDiffersFromEveryFiniteSeparableMixture

record TSVFStoriesBoundary : Set where
  constructor tsvfStoriesBoundary
  field
    source : Sources.BoundaryConditionSource
    storyIsTwoStateVectorAndMeasurement : Bool
    compatibilityIsNonzeroAmplitudeWitness : Bool
    finiteStrictNonseparabilityConstructed : Bool
    arbitraryHilbertMixtureTheorem : Bool
    sourceTerminologyReassignedToDASHI : Bool

open TSVFStoriesBoundary public

canonicalTSVFStoriesBoundary : TSVFStoriesBoundary
canonicalTSVFStoriesBoundary =
  tsvfStoriesBoundary
    Sources.michalskiDraganStories
    true true true false false
