module DASHI.Geometry.AstrologicalCyclicObserverExact where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; _∷_; [])
open import Agda.Builtin.Nat using (Nat; _*_)

import DASHI.Dynamics.LogisticPolyphaseSelectionBoundary as Polyphase

------------------------------------------------------------------------
-- ASTROLOGICAL CYCLIC OBSERVER / SEMANTIC-FIBRE SURFACE
--
-- Repository-native exact finite reconstruction.
--
-- External semantic/source calibration:
--   * Nikola Stojanović degree theory: repeating 1..12 zodiac-degree
--     correspondence, as documented in contemporary astrology references.
--   * Traditional critical degrees: 0/13/26 cardinal, 9/21 fixed,
--     4/17 mutable (Ivy Goldstein-Jacobson / later glossary tradition).
--   * Marc Edmund Jones + Elsie Wheeler: 360 Sabian degree-symbol indexing
--     (1925); this module stores only the INDEX carrier, not copyrighted
--     symbol wording or a truth claim for the interpretation.
--   * Michael Erlewine: Local Space as an observer/projection tradition.
--
-- Source attribution is claim-boundary metadata, not scientific validation.
-- No causal, predictive, physical-energy, or empirical efficacy claim for
-- astrology is made here.
--
-- Existing DASHI owners to reuse rather than identify:
--   DASHI.Physics.WaveAlgorithmLift
--   DASHI.Foundations.Base369CirclePhase
--   DASHI.Geometry.GielisBase369NyquistPhase36Exact
--   DASHI.Reasoning.FibreRoutingJoinedObserverAdequacyExact
--
-- In particular this file does NOT identify the 30-degree, 12-archetype,
-- 36-phase, Q9, C3, C6, or C9 carriers.  Any bridge must be an explicit
-- observer map with its own loss/adequacy statement.
------------------------------------------------------------------------

data Sign12 : Set where
  aries taurus gemini cancer leo virgo
  libra scorpio sagittarius capricorn aquarius pisces : Sign12

data Degree30 : Set where
  d0 d1 d2 d3 d4 d5 d6 d7 d8 d9
  d10 d11 d12 d13 d14 d15 d16 d17 d18 d19
  d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 : Degree30

------------------------------------------------------------------------
-- Exact 12-cycle used by Stojanović-style degree theory.
-- Zero is kept separate because the published repeating correspondence begins
-- at 1 degree.  This prevents silently inventing a zodiac residue for 0.

data DegreeArchetype : Set where
  liminal0 : DegreeArchetype
  ariesDegree taurusDegree geminiDegree cancerDegree leoDegree virgoDegree
  libraDegree scorpioDegree sagittariusDegree capricornDegree aquariusDegree
  piscesDegree : DegreeArchetype

degreeArchetype : Degree30 → DegreeArchetype
degreeArchetype d0 = liminal0
degreeArchetype d1 = ariesDegree
degreeArchetype d2 = taurusDegree
degreeArchetype d3 = geminiDegree
degreeArchetype d4 = cancerDegree
degreeArchetype d5 = leoDegree
degreeArchetype d6 = virgoDegree
degreeArchetype d7 = libraDegree
degreeArchetype d8 = scorpioDegree
degreeArchetype d9 = sagittariusDegree
degreeArchetype d10 = capricornDegree
degreeArchetype d11 = aquariusDegree
degreeArchetype d12 = piscesDegree
degreeArchetype d13 = ariesDegree
degreeArchetype d14 = taurusDegree
degreeArchetype d15 = geminiDegree
degreeArchetype d16 = cancerDegree
degreeArchetype d17 = leoDegree
degreeArchetype d18 = virgoDegree
degreeArchetype d19 = libraDegree
degreeArchetype d20 = scorpioDegree
degreeArchetype d21 = sagittariusDegree
degreeArchetype d22 = capricornDegree
degreeArchetype d23 = aquariusDegree
degreeArchetype d24 = piscesDegree
degreeArchetype d25 = ariesDegree
degreeArchetype d26 = taurusDegree
degreeArchetype d27 = geminiDegree
degreeArchetype d28 = cancerDegree
degreeArchetype d29 = leoDegree

ariesCycle13 : degreeArchetype d13 ≡ ariesDegree
ariesCycle13 = refl

aquariusCycle23 : degreeArchetype d23 ≡ aquariusDegree
aquariusCycle23 = refl

leoCycle29 : degreeArchetype d29 ≡ leoDegree
leoCycle29 = refl

------------------------------------------------------------------------
-- 360-state absolute zodiac index as Sign x local degree.
-- This is an exact finite INDEX carrier.  No Sabian wording is copied here.

record AbsoluteDegree360 : Set where
  constructor absoluteDegree
  field
    sign : Sign12
    localDegree : Degree30

open AbsoluteDegree360 public

sabianIndexProjection : AbsoluteDegree360 → AbsoluteDegree360
sabianIndexProjection x = x

localDegreeProjection : AbsoluteDegree360 → Degree30
localDegreeProjection = localDegree

signProjection : AbsoluteDegree360 → Sign12
signProjection = sign

------------------------------------------------------------------------
-- Traditional critical-degree channel.
-- Criticality depends on modality as well as local degree; it must not be
-- collapsed to Degree30 -> Bool.

data Modality : Set where
  cardinal fixed mutable : Modality

criticalAt : Modality → Degree30 → Bool
criticalAt cardinal d0 = true
criticalAt cardinal d13 = true
criticalAt cardinal d26 = true
criticalAt fixed d9 = true
criticalAt fixed d21 = true
criticalAt mutable d4 = true
criticalAt mutable d17 = true
criticalAt _ _ = false

cardinal13Critical : criticalAt cardinal d13 ≡ true
cardinal13Critical = refl

fixed22NotTraditionalCritical : criticalAt fixed d22 ≡ false
fixed22NotTraditionalCritical = refl

mutable17Critical : criticalAt mutable d17 ≡ true
mutable17Critical = refl

------------------------------------------------------------------------
-- Observer-family carrier over one underlying dynamical event.
-- These fields are intentionally abstract: concrete ephemeris/world-line
-- implementations must supply the actual coordinate transformations.

record OrbitalObserverFamily : Set₁ where
  field
    EventState : Set
    GeocentricObservation : Set
    HeliocentricObservation : Set
    LocalSpaceObservation : Set
    SynodicObservation : Set

    geocentric : EventState → GeocentricObservation
    heliocentric : EventState → HeliocentricObservation
    localSpace : EventState → LocalSpaceObservation
    synodic : EventState → SynodicObservation

------------------------------------------------------------------------
-- Semantic fibres remain source-labelled and do not overwrite one another.

data SemanticTradition : Set where
  stojanovicDegreeTheory
  traditionalCriticalDegrees
  sabianIndex
  modernGloss : SemanticTradition

record SemanticClaim : Set where
  constructor semanticClaim
  field
    tradition : SemanticTradition
    sourceLabel : String
    claimBoundary : String

degreeTheorySource : SemanticClaim
degreeTheorySource =
  semanticClaim
    stojanovicDegreeTheory
    "Nikola Stojanovic degree theory"
    "Astrological semantic convention; repeating 1..12 sign correspondence"

criticalDegreeSource : SemanticClaim
criticalDegreeSource =
  semanticClaim
    traditionalCriticalDegrees
    "Traditional critical-degree convention"
    "Astrological semantic convention; modality-dependent degree sets"

sabianSource : SemanticClaim
sabianSource =
  semanticClaim
    sabianIndex
    "Marc Edmund Jones / Elsie Wheeler, 1925"
    "Only the 360-position index is retained here; no symbol wording or empirical claim"

------------------------------------------------------------------------
-- Promotion boundary.

nonClaimBoundary : List String
nonClaimBoundary =
  "Astrological meanings are retained as attributed semantic conventions, not established physical causes"
  ∷ "Astronomical coordinate projections and orbital phases may be physical; semantic assignments are a separate layer"
  ∷ "No identification of Degree30, Sign12, Phase36, Q9, C3, C6, C9, or any other finite carrier is inferred from cardinality or visual similarity"
  ∷ "No Sabian symbol wording is reproduced; only the exact 12 x 30 index carrier is represented"
  ∷ "No empirical predictive accuracy, causal mechanism, force, energy transfer, or biological effect is claimed"
  ∷ []


------------------------------------------------------------------------
-- Existing 360-degree phase atlas weld.
--
-- Reuse the repository's established full-circle phase resolution instead of
-- introducing another 360-state cyclic type.  These are refinement-count
-- identities only; they do not identify the source carriers as groups.

astrologyFullCircleResolution : Polyphase.PhaseResolution
astrologyFullCircleResolution = Polyphase.phase360

twelveSignsTimesThirtyDegrees : 12 * 30 ≡ 360
twelveSignsTimesThirtyDegrees = refl

fivefoldSamplesAtSeventyTwoDegrees : 5 * 72 ≡ 360
fivefoldSamplesAtSeventyTwoDegrees = refl

phase36SamplesAtTenDegrees : 36 * 10 ≡ 360
phase36SamplesAtTenDegrees = refl

sixfoldAspectSamplesAtSixtyDegrees : 6 * 60 ≡ 360
sixfoldAspectSamplesAtSixtyDegrees = refl

threefoldAspectSamplesAtOneTwentyDegrees : 3 * 120 ≡ 360
threefoldAspectSamplesAtOneTwentyDegrees = refl

twofoldAspectSamplesAtOneEightyDegrees : 2 * 180 ≡ 360
twofoldAspectSamplesAtOneEightyDegrees = refl

------------------------------------------------------------------------
-- Synodic phase is a relative observer, not a new physical force.
--
-- A concrete ephemeris may supply two absolute phase observations and a
-- relative-phase calculation.  The semantic layer consumes the observation
-- downstream; it does not alter the astronomical state.

record RelativePhaseObserver : Set₁ where
  field
    State : Set
    AbsolutePhase : Set
    RelativePhase : Set
    leftPhase rightPhase : State → AbsolutePhase
    difference : AbsolutePhase → AbsolutePhase → RelativePhase
    observeRelative : State → RelativePhase

record RelativePhaseObserverLaw (R : RelativePhaseObserver) : Set₁ where
  open RelativePhaseObserver R
  field
    observationIsDifference :
      (x : State) →
      observeRelative x ≡ difference (leftPhase x) (rightPhase x)

------------------------------------------------------------------------
-- Source-data boundary for ephemeris calibration.
--
-- JPL Solar System Dynamics publishes sidereal orbital periods.  Numeric
-- period arithmetic and real ephemeris evaluation live in the executable
-- fixture / future ephemeris adapter rather than being smuggled into this
-- finite semantic index module.

record EphemerisSourceBoundary : Set where
  constructor ephemerisSourceBoundary
  field
    source : String
    quantity : String
    semanticPromotionFromPeriodAlone : Bool
    semanticPromotionFromPeriodAloneIsFalse :
      semanticPromotionFromPeriodAlone ≡ false

jplSiderealPeriodBoundary : EphemerisSourceBoundary
jplSiderealPeriodBoundary =
  ephemerisSourceBoundary
    "NASA/JPL Solar System Dynamics Planetary Physical Parameters"
    "sidereal orbital period"
    false refl
