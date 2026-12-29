module DASHI.Biology.AliceBrownCorpusOntologyEpistemicCrosswalkExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownCorpusLoom as Loom

------------------------------------------------------------------------
-- Non-promotion corpus crosswalk.
--
-- This module prepares abstract, ontological, epistemic, philosophical,
-- trauma, memory, learning, brain, biological, chemical and statistical
-- lenses. It deliberately contains no promotion dimension.
------------------------------------------------------------------------

data CorpusDomain : Set where
  abstractDomain : CorpusDomain
  ontologyDomain : CorpusDomain
  epistemicDomain : CorpusDomain
  philosophyDomain : CorpusDomain
  traumaDomain : CorpusDomain
  memoryDomain : CorpusDomain
  learningDomain : CorpusDomain
  brainDomain : CorpusDomain
  biologyDomain : CorpusDomain
  chemistryDomain : CorpusDomain
  statisticsDomain : CorpusDomain
  experimentalDesignDomain : CorpusDomain
  attributionDomain : CorpusDomain

data LensStatus : Set where
  sourceNative : LensStatus
  methodologicalBridge : LensStatus
  externalUnattached : LensStatus
  lensStatsNotIngested : LensStatus

record DomainLens : Set where
  constructor domain-lens
  field
    domain : CorpusDomain
    objectPath : String
    objectRole : String
    status : LensStatus
    boundary : String

open DomainLens public

domainLenses : List DomainLens
domainLenses =
  domain-lens abstractDomain
    "DASHI/Biology/InterpretiveCodingSystem.agda"
    "interpretive coding and category formation"
    sourceNative
    "Coding is an interpretive representation, not a neutral copy of the source."
  ∷ domain-lens ontologyDomain
    "DASHI/Biology/EcologyOfDataHyperfabricBridge.agda"
    "person-place-data custodianship and context"
    sourceNative
    "Contextual ontology does not guarantee complete context recovery."
  ∷ domain-lens epistemicDomain
    "DASHI/Biology/StudentVoiceEpistemicAgencyBridge.agda"
    "voice, agency, observer and authority separation"
    sourceNative
    "Feedback, survey response and invitation do not become agency by default."
  ∷ domain-lens epistemicDomain
    "DASHI/Biology/AliceBrownEducationAuditAdmissibilityCrossPollinationExact.agda"
    "claim-route admissibility and non-promotion"
    methodologicalBridge
    "The audit is DASHI methodology using source fibres; it is not an Alice source-paper result."
  ∷ domain-lens philosophyDomain
    "DASHI/Reasoning/DialecticInvariantGeometry.agda"
    "dialectic, contradiction and invariant-preserving interpretation"
    methodologicalBridge
    "Philosophical structure is a reasoning lens, not an attributed source claim."
  ∷ domain-lens traumaDomain
    "DASHI/TraumaRelationalPerspectiveHyperfabricExact.agda"
    "trauma as situated relational perspective and access boundary"
    methodologicalBridge
    "No clinical, developmental or causal trauma claim is imported into the corpus without source evidence."
  ∷ domain-lens memoryDomain
    "DASHI/Cognition/PNF/MemoryFibre.agda"
    "memory as a typed fibre rather than an undifferentiated store"
    methodologicalBridge
    "Memory fibre structure is a methodological carrier, not evidence of a source participant’s memory state."
  ∷ domain-lens learningDomain
    "DASHI/Cognition/PNF/LearningAlgebra.agda"
    "learning transitions, state and representation"
    methodologicalBridge
    "Learning algebra does not identify learning from engagement alone."
  ∷ domain-lens brainDomain
    "DASHI/Biology/DyadicSynchronyDevelopmentalAttunementBridgeExact.agda"
    "developmental attunement and relational synchrony"
    methodologicalBridge
    "Brain/development language remains bounded; a presentation or resource is not a measured neural effect."
  ∷ domain-lens biologyDomain
    "DASHI/Biology/Everything.agda"
    "repository biological object aggregate"
    externalUnattached
    "No biological mechanism is asserted as an Alice-corpus finding without a source-specific bridge."
  ∷ domain-lens chemistryDomain
    "DASHI/Chemistry/Everything.agda"
    "repository chemistry object aggregate"
    externalUnattached
    "Chemistry is not a native explanatory layer of the Alice corpus; no chemistry claim is attached."
  ∷ domain-lens statisticsDomain
    "DASHI/Reasoning/EvidenceDesignAdmissibilityExact.agda"
    "estimand, design and evidence admissibility"
    methodologicalBridge
    "The design gate exists; source-specific sample sizes, estimates and uncertainty have not yet been extracted."
  ∷ domain-lens statisticsDomain
    "DASHI/Reasoning/PredicateNormalFormEvidenceAuditExact.agda"
    "claim/evidence normalisation and audit"
    methodologicalBridge
    "The audit structure is available; it is not a statistical result."
  ∷ domain-lens experimentalDesignDomain
    "DASHI/Education/DigitalESDGetenetExperimentalProofSearchExact.agda"
    "experimental design, proof search and claim ceiling"
    methodologicalBridge
    "Experimental design objects do not turn Alice source records into intervention findings."

data AttributionRole : Set where
  listedSourceAuthors : AttributionRole
  repositoryFormalisation : AttributionRole

data StatisticalStatus : Set where
  sourceStatsNotIngested : StatisticalStatus
  statsRequiresPrimaryExtraction : StatisticalStatus
  attendanceOnly : StatisticalStatus
  qualitativeOrConceptual : StatisticalStatus

record SourceAttributionReceipt : Set where
  constructor source-attribution-receipt
  field
    sourceKey : String
    sourceRecordModule : String
    attributionOwner : String
    attributionRole : AttributionRole
    statisticalStatus : StatisticalStatus
    boundary : String

open SourceAttributionReceipt public

sourceAttributionReceipts : List SourceAttributionReceipt
sourceAttributionReceipts =
  source-attribution-receipt
    "oef-online-engagement-framework-2018"
    "DASHI/Biology/AliceBrownTranche1TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "oef-conceptual-framework-2022"
    "DASHI/Biology/AliceBrownTranche1TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "nudge-protocol-2023"
    "DASHI/Biology/AliceBrownTranche1TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "nudge-effectiveness-2024"
    "DASHI/Biology/AliceBrownTranche1TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "student-perceptions-online-engagement-2023"
    "DASHI/Biology/AliceBrownTranche1TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "online-engagement-fatigue-2023"
    "DASHI/Biology/AliceBrownTranche1TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "online-strategies-instructors-2026"
    "DASHI/Biology/AliceBrownTranche1TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "ajet-oef-ai-feedback-2024"
    "DASHI/Biology/AliceBrownTranche1TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "student-voice-epistemic-expansion-2026"
    "DASHI/Biology/AliceBrownTranche1TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "ecology-of-data-custodianship-2025"
    "DASHI/Biology/AliceBrownTranche1TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "humour-online-engagement-2026"
    "DASHI/Biology/AliceBrownTranche2TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "teacher-education-online-strategies-2026"
    "DASHI/Biology/AliceBrownTranche2TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "oef-redesign-design-experiment-2025"
    "DASHI/Biology/AliceBrownTranche2TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "successful-knowledge-transfer-ecec-2025"
    "DASHI/Biology/AliceBrownTranche2TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "ecec-collaborative-partnerships-2025"
    "DASHI/Biology/AliceBrownTranche2TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "satisfaction-enrolment-location-2024"
    "DASHI/Biology/AliceBrownTranche2TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "parental-allyship-dyslexia-conceptual-2024"
    "DASHI/Biology/AliceBrownTranche2TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "advocacy-allyship-dyslexia-2024"
    "DASHI/Biology/AliceBrownTranche2TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "rapport-sensitive-interviews-2024"
    "DASHI/Biology/AliceBrownTranche2TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "healthy-kids-capacity-building-2023"
    "DASHI/Biology/AliceBrownTranche2TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "pivoting-online-engagement-2023"
    "DASHI/Biology/AliceBrownTranche3TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "lms-video-log-engagement-2022"
    "DASHI/Biology/AliceBrownTranche3TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "empirical-nudge-intervention-2023"
    "DASHI/Biology/AliceBrownTranche3TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "course-specific-nudging-2021"
    "DASHI/Biology/AliceBrownTranche3TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "critical-reflection-online-engagement-2021"
    "DASHI/Biology/AliceBrownTranche3TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "successful-knowledge-transfer-ecec-2020"
    "DASHI/Biology/AliceBrownTranche3TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "disengaged-learning-analytics-nudging-2019"
    "DASHI/Biology/AliceBrownTranche3TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "che-principles-dialogical-interviews-2017"
    "DASHI/Biology/AliceBrownTranche3TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "critical-narrative-border-crossing-2016"
    "DASHI/Biology/AliceBrownTranche3TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "parents-screen-time-interpretations-2016"
    "DASHI/Biology/AliceBrownTranche3TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "fear-independent-physical-activity-2013"
    "DASHI/Biology/AliceBrownTranche4TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "professional-development-realisation-2013"
    "DASHI/Biology/AliceBrownTranche4TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "international-teachers-crossing-over-2010"
    "DASHI/Biology/AliceBrownTranche4TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "people-pedagogy-connection-2010"
    "DASHI/Biology/AliceBrownTranche4TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "student-perspectives-scholarship-2009"
    "DASHI/Biology/AliceBrownTranche4TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "transnational-pedagogy-policy-practice-2008"
    "DASHI/Biology/AliceBrownTranche4TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "collaborative-professional-learning-practicum-2008"
    "DASHI/Biology/AliceBrownTranche4TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "pre-service-child-protection-understandings-2008"
    "DASHI/Biology/AliceBrownTranche4TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "sociocultural-engagement-chapter-2025"
    "DASHI/Biology/AliceBrownTranche4TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "online-student-engagement-handbook-chapter-2024"
    "DASHI/Biology/AliceBrownTranche4TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "institutional-pedagogy-journey-2013"
    "DASHI/Biology/AliceBrownTranche5TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "five-principles-pedagogy-review-2013"
    "DASHI/Biology/AliceBrownTranche5TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "principles-to-practice-learning-2013"
    "DASHI/Biology/AliceBrownTranche5TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "student-learning-experiences-five-principles-2013"
    "DASHI/Biology/AliceBrownTranche5TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "student-context-pedagogy-2013"
    "DASHI/Biology/AliceBrownTranche5TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "staff-perspectives-five-principles-2013"
    "DASHI/Biology/AliceBrownTranche5TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "salt-fellowship-learning-2013"
    "DASHI/Biology/AliceBrownTranche5TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "sustainability-flexibility-pedagogy-2013"
    "DASHI/Biology/AliceBrownTranche5TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "responsive-agile-institutional-pedagogy-2013"
    "DASHI/Biology/AliceBrownTranche5TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "paediatric-inactivity-context-2008"
    "DASHI/Biology/AliceBrownTranche5TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "cognitive-social-teacher-presence-2007"
    "DASHI/Biology/AliceBrownTranche6TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "herdsa-guide-online-engagement-2023"
    "DASHI/Biology/AliceBrownTranche6TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "respectful-research-young-families-2019"
    "DASHI/Biology/AliceBrownTranche6TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "producing-pedagogy-2013"
    "DASHI/Biology/AliceBrownTranche6TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "kids-more-zip-2010"
    "DASHI/Biology/AliceBrownTranche6TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "kids-more-zip-2008"
    "DASHI/Biology/AliceBrownTranche6TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "ekindy-capacity-report-2023"
    "DASHI/Biology/AliceBrownTranche6TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "conversation-online-lectures-2025"
    "DASHI/Biology/AliceBrownTranche6TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "underrepresented-students-online-engagement-2025"
    "DASHI/Biology/AliceBrownTranche6TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "learning-analytics-interventionalist-2024"
    "DASHI/Biology/AliceBrownTranche6TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "nudge-or-badge-2024"
    "DASHI/Biology/AliceBrownTranche7TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "nudge-nag-conundrum-2023"
    "DASHI/Biology/AliceBrownTranche7TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "five-conditions-online-engagement-2023"
    "DASHI/Biology/AliceBrownTranche7TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "nudging-timely-recordings-2019"
    "DASHI/Biology/AliceBrownTranche7TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "critical-times-nudge-2018"
    "DASHI/Biology/AliceBrownTranche7TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "cyfa-state-of-children-2014"
    "DASHI/Biology/AliceBrownTranche7TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "(re)visioning-ecec-pedagogy-2012"
    "DASHI/Biology/AliceBrownTranche7TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "winning-formula-2010-2006"
    "DASHI/Biology/AliceBrownTranche7TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "international-salt-tool-2010"
    "DASHI/Biology/AliceBrownTranche7TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "south-burnett-early-movement-2009"
    "DASHI/Biology/AliceBrownTranche7TenSourcesExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "phd-new-frontier-2012"
    "DASHI/Biology/AliceBrownTranche8RemainingArtefactsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "transition-retention-undergraduate-report-2006"
    "DASHI/Biology/AliceBrownTranche8RemainingArtefactsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "connecting-with-kids-cards-2009"
    "DASHI/Biology/AliceBrownTranche8RemainingArtefactsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "infant-massage-nappy-aerobics-2007"
    "DASHI/Biology/AliceBrownTranche8RemainingArtefactsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "quality-care-early-childhood-dvd-2006"
    "DASHI/Biology/AliceBrownTranche8RemainingArtefactsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "peer-engaged-learning-2026"
    "DASHI/Biology/AliceBrownTranche9PresentationsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "sotl-place-legacy-2025"
    "DASHI/Biology/AliceBrownTranche9PresentationsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "five-cs-research-2025"
    "DASHI/Biology/AliceBrownTranche9PresentationsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "trauma-toxic-stress-2023"
    "DASHI/Biology/AliceBrownTranche9PresentationsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "trauma-brain-2021"
    "DASHI/Biology/AliceBrownTranche9PresentationsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "connecting-kids-townsville-2018"
    "DASHI/Biology/AliceBrownTranche9PresentationsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "connecting-kids-first5-forever-2018"
    "DASHI/Biology/AliceBrownTranche9PresentationsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "power-lunches-2014"
    "DASHI/Biology/AliceBrownTranche9PresentationsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "gladwrapped-tafe-2013"
    "DASHI/Biology/AliceBrownTranche9PresentationsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "gladwrapped-invitation-to-play-2012"
    "DASHI/Biology/AliceBrownTranche9PresentationsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "power-lunches-mcsa-2011"
    "DASHI/Biology/AliceBrownTranche9PresentationsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "floating-clouds-2009"
    "DASHI/Biology/AliceBrownTranche9PresentationsExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "under-review-widening-doors-he"
    "DASHI/Biology/AliceBrownUnderReviewIdentifiedExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "under-review-five-cs-formula"
    "DASHI/Biology/AliceBrownUnderReviewIdentifiedExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "under-review-online-engagement-framework"
    "DASHI/Biology/AliceBrownUnderReviewIdentifiedExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "under-review-online-strategies-instructors"
    "DASHI/Biology/AliceBrownUnderReviewIdentifiedExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "under-review-humour-online-engagement"
    "DASHI/Biology/AliceBrownUnderReviewIdentifiedExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷
  source-attribution-receipt
    "under-review-elearning-model-early-childhood"
    "DASHI/Biology/AliceBrownUnderReviewIdentifiedExact.agda"
    "DASHI/Biology/EducationCorpusSourceRegistry.agda"
    listedSourceAuthors
    sourceStatsNotIngested
    "Source identity and authorship remain source-bound; statistical values require primary-source extraction."
  ∷ []

sourceAttributionReceiptCount : Nat
sourceAttributionReceiptCount = 93

sourceAttributionReceiptCountIsNinetyThree :
  sourceAttributionReceiptCount ≡ 93
sourceAttributionReceiptCountIsNinetyThree = refl

canonicalCorpus : Loom.AliceBrownCorpusLoom
canonicalCorpus = Loom.canonicalAliceBrownCorpusLoom

identifiedOutputCount : Nat
identifiedOutputCount = Loom.identifiedOutputCount Loom.canonicalAliceBrownCorpusLoom

identifiedOutputCountIs87 : identifiedOutputCount ≡ 87
identifiedOutputCountIs87 = refl

statisticsWereIngested : Bool
statisticsWereIngested = false

statisticsWereIngestedIsFalse :
  statisticsWereIngested ≡ false
statisticsWereIngestedIsFalse = refl

statsBoundary : String
statsBoundary =
  "The repository has statistical admissibility and design objects, but the Alice source corpus has not yet been populated with source-specific sample sizes, descriptive statistics, effect estimates, uncertainty intervals, tests, models or meta-analytic inputs."

promotionRelationDeferred : Bool
promotionRelationDeferred = true

promotionRelationDeferredIsTrue :
  promotionRelationDeferred ≡ true
promotionRelationDeferredIsTrue = refl
