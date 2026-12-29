module DASHI.Biology.AliceBrownCorpusLoom where

open import Agda.Builtin.List using (List)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Biology.EducationCorpusSourceRegistry as Sources
import DASHI.Biology.OEFAIFeedbackFormalisationFull as AI
import DASHI.Biology.HumourOnlineEngagementFramework as Humour
import DASHI.Biology.HumourEpistemicAgencyHyperfabricBridge as HumourAgency
import DASHI.Biology.StudentVoiceEpistemicAgencyBridge as Voice
import DASHI.Biology.StudentIdentifiedSupportStrategiesBridge as Strategies
import DASHI.Biology.EcologyOfDataHyperfabricBridge as Ecology
import DASHI.Biology.ParentAllyshipMultiObserverBridge as Allyship
import DASHI.Biology.ParentalFearIndependentMobilityExact as FearMobility
import DASHI.Biology.ParentalFearSourceAttributionExact as FearAttribution
import DASHI.Biology.ParentalFearObserverRefinementExact as FearObserver
import DASHI.Biology.ParentalFearConsumerSufficiencyBridgeExact as FearSufficiency
import DASHI.Biology.ParentalFearDynamicQuotientBridgeExact as FearDynamics
import DASHI.Biology.ParentalFearIntegratedFormalismExact as FearIntegrated
import DASHI.Biology.InterpretiveCodingSystem as Coding
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development
import DASHI.Biology.AliceBrownTranche123AuditExact as TrancheAudit

------------------------------------------------------------------------
-- Corpus-level loom.
--
-- This aggregate preserves each source paper as its own fibre, while exposing
-- typed cross-paper relations and DASHI extensions.  It does not flatten the
-- corpus into one claimed theory or promote any author/paper to authority.
------------------------------------------------------------------------

record AliceBrownCorpusLoom : Set₁ where
  constructor mkAliceBrownCorpusLoom
  field
    sourceRegistry : Sources.EducationCorpusSourceRegistry
    sourceRegistryIsCanonical :
      sourceRegistry ≡ Sources.canonicalEducationCorpusSourceRegistry

    aiFeedbackFormalisation : AI.OEFAIFeedbackFormalisationFull
    aiFeedbackFormalisationIsCanonical :
      aiFeedbackFormalisation ≡ AI.canonicalOEFAIFeedbackFormalisationFull

    humourFramework : Humour.HumourFrameworkSourceSurface
    humourFrameworkIsCanonical :
      humourFramework ≡ Humour.canonicalHumourFrameworkSourceSurface

    humourEpistemicAgencyBridge :
      HumourAgency.HumourEpistemicAgencyHyperfabricBridge
    humourEpistemicAgencyBridgeIsCanonical :
      humourEpistemicAgencyBridge
      ≡ HumourAgency.canonicalHumourEpistemicAgencyHyperfabricBridge

    studentVoiceAgencyBridge : Voice.StudentVoiceEpistemicAgencyBridge
    studentVoiceAgencyBridgeIsCanonical :
      studentVoiceAgencyBridge ≡ Voice.canonicalStudentVoiceEpistemicAgencyBridge

    supportStrategiesBridge : Strategies.StudentIdentifiedSupportStrategiesBridge
    supportStrategiesBridgeIsCanonical :
      supportStrategiesBridge ≡
      Strategies.canonicalStudentIdentifiedSupportStrategiesBridge

    ecologyHyperfabricBridge : Ecology.EcologyOfDataHyperfabricBridge
    ecologyHyperfabricBridgeIsCanonical :
      ecologyHyperfabricBridge ≡ Ecology.canonicalEcologyOfDataHyperfabricBridge

    parentAllyshipBridge : Allyship.ParentAllyshipMultiObserverBridge
    parentAllyshipBridgeIsCanonical :
      parentAllyshipBridge ≡ Allyship.canonicalParentAllyshipMultiObserverBridge

    parentalFearMobilityBridge : FearMobility.ParentalFearEcologyBridge
    parentalFearMobilityBridgeIsCanonical :
      parentalFearMobilityBridge ≡ FearMobility.canonicalParentalFearEcologyBridge

    parentalFearAttribution : FearAttribution.ParentalFearSourceAttribution
    parentalFearAttributionIsCanonical :
      parentalFearAttribution ≡
      FearAttribution.canonicalParentalFearSourceAttribution

    parentalFearObserverRefinement :
      FearObserver.ParentalFearObserverRefinementBridge
    parentalFearObserverRefinementIsCanonical :
      parentalFearObserverRefinement ≡
      FearObserver.canonicalParentalFearObserverRefinementBridge

    parentalFearConsumerSufficiency :
      FearSufficiency.ParentalFearConsumerSufficiencyBridge
    parentalFearConsumerSufficiencyIsCanonical :
      parentalFearConsumerSufficiency ≡
      FearSufficiency.canonicalParentalFearConsumerSufficiencyBridge

    parentalFearDynamicQuotient :
      FearDynamics.ParentalFearDynamicQuotientBridge
    parentalFearDynamicQuotientIsCanonical :
      parentalFearDynamicQuotient ≡
      FearDynamics.canonicalParentalFearDynamicQuotientBridge

    parentalFearIntegratedFormalism :
      FearIntegrated.ParentalFearIntegratedFormalism
    parentalFearIntegratedFormalismIsCanonical :
      parentalFearIntegratedFormalism ≡
      FearIntegrated.canonicalParentalFearIntegratedFormalism

    interpretiveCodingSystem : Coding.InterpretiveCodingSystem
    interpretiveCodingSystemIsCanonical :
      interpretiveCodingSystem ≡ Coding.canonicalInterpretiveCodingSystem

    dialecticalDevelopment : Development.CrossPaperDialecticalDevelopment
    dialecticalDevelopmentIsCanonical :
      dialecticalDevelopment ≡
      Development.canonicalCrossPaperDialecticalDevelopment

    paperFibresNotFlattened : Bool
    paperFibresNotFlattenedIsTrue : paperFibresNotFlattened ≡ true

    sourceClaimsNotCrossPaperInferences : Bool
    sourceClaimsNotCrossPaperInferencesIsTrue :
      sourceClaimsNotCrossPaperInferences ≡ true

    crossPaperInferencesNotEmpiricalResults : Bool
    crossPaperInferencesNotEmpiricalResultsIsTrue :
      crossPaperInferencesNotEmpiricalResults ≡ true

    studentAndParentObserverFibresRemainDistinct : Bool
    studentAndParentObserverFibresRemainDistinctIsTrue :
      studentAndParentObserverFibresRemainDistinct ≡ true

    agencyAndCustodianshipGovernDownstreamUse : Bool
    agencyAndCustodianshipGovernDownstreamUseIsTrue :
      agencyAndCustodianshipGovernDownstreamUse ≡ true

    humourSourcePreservedBeforeDialecticalCorrection : Bool
    humourSourcePreservedBeforeDialecticalCorrectionIsTrue :
      humourSourcePreservedBeforeDialecticalCorrection ≡ true

    parentalFearSourcePreservedBeforeEcologyBridge : Bool
    parentalFearSourcePreservedBeforeEcologyBridgeIsTrue :
      parentalFearSourcePreservedBeforeEcologyBridge ≡ true

    parentalFearAttributionRetainedThroughExtensions : Bool
    parentalFearAttributionRetainedThroughExtensionsIsTrue :
      parentalFearAttributionRetainedThroughExtensions ≡ true

    parentalFearStaticAndDynamicNonDescentSeparated : Bool
    parentalFearStaticAndDynamicNonDescentSeparatedIsTrue :
      parentalFearStaticAndDynamicNonDescentSeparated ≡ true

    corpusLoomCandidateOnly : Bool
    corpusLoomCandidateOnlyIsTrue : corpusLoomCandidateOnly ≡ true

    reading : String

open AliceBrownCorpusLoom public

canonicalAliceBrownCorpusLoom : AliceBrownCorpusLoom
canonicalAliceBrownCorpusLoom =
  mkAliceBrownCorpusLoom
    Sources.canonicalEducationCorpusSourceRegistry refl
    AI.canonicalOEFAIFeedbackFormalisationFull refl
    Humour.canonicalHumourFrameworkSourceSurface refl
    HumourAgency.canonicalHumourEpistemicAgencyHyperfabricBridge refl
    Voice.canonicalStudentVoiceEpistemicAgencyBridge refl
    Strategies.canonicalStudentIdentifiedSupportStrategiesBridge refl
    Ecology.canonicalEcologyOfDataHyperfabricBridge refl
    Allyship.canonicalParentAllyshipMultiObserverBridge refl
    FearMobility.canonicalParentalFearEcologyBridge refl
    FearAttribution.canonicalParentalFearSourceAttribution refl
    FearObserver.canonicalParentalFearObserverRefinementBridge refl
    FearSufficiency.canonicalParentalFearConsumerSufficiencyBridge refl
    FearDynamics.canonicalParentalFearDynamicQuotientBridge refl
    FearIntegrated.canonicalParentalFearIntegratedFormalism refl
    Coding.canonicalInterpretiveCodingSystem refl
    Development.canonicalCrossPaperDialecticalDevelopment refl
    true refl
    true refl
    true refl
    true refl
    true refl
    true refl
    true refl
    true refl
    true refl
    true refl
    "Corpus-level candidate loom: the OEF/AI paper supplies scalable proxy classification; the source-bound humour paper supplies a seven-consideration teacher-side pedagogical framework; the humour/agency hyperfabric bridge exposes constitutive governance without rewriting the source; voice/agency supplies epistemic-participation gates; online-support research supplies student-identified support families; ecology-of-data supplies person-place custodianship; dyslexia allyship research supplies plural observer and proximity fibres; the parental fear/IAST study supplies a situated reciprocal negotiation model whose O'Connor/Brown 2013 Health & Place attribution and DOI remain first-class. Its observer bridge constructs a coarse-fear collision, the generic consumer-descent owner proves fear-only insufficiency and factorization failure for intervention need, the generic dynamic-quotient owner gives a distinct synthetic terminalisation defect, and ParentalFearIntegratedFormalismExact packages source, provenance, ecology, static observer mathematics, consumer sufficiency and dynamic safety into one canonical object. Source claims, cross-paper inferences, static DASHI theorems, dynamic DASHI countermodels and future empirical tests remain distinct."

canonicalCorpusLoomSourceCountReading : String
canonicalCorpusLoomSourceCountReading =
  "nine source-bound papers/items with title, authors, DOI-or-explicit-no-DOI, venue and boundary metadata"


-- Resolve the publication index through the existing registry; no new
-- independent evidence fibre is introduced by the journal publication.
corpusPublicationIndex : List Sources.PaperReference
corpusPublicationIndex = Sources.canonicalEducationCorpusPublicationIndex

corpusHumourPublicationVersions : List Sources.PaperReference
corpusHumourPublicationVersions =
  Sources.paperPublicationVersions Sources.humourFrameworkPaper


corpusBibliographicIndex : List Sources.PaperReference
corpusBibliographicIndex = Sources.canonicalEducationCorpusBibliographicIndex
