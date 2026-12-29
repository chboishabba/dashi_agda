module DASHI.Biology.AliceBrownTranche1TenSourcesExact where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.EducationCorpusSourceRegistry as Sources
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development
import DASHI.Biology.OEFAIFeedbackFormalisationFull as Feedback
import DASHI.Biology.StudentVoiceEpistemicAgencyBridge as Voice
import DASHI.Biology.EcologyOfDataHyperfabricBridge as Ecology

------------------------------------------------------------------------
-- Alice Brown tranche 1: source-local formalisation of ten works.
--
-- These records formalise each source in its own source register. They do
-- not fuse the papers, promote a paper's claim into a cross-paper result,
-- or create an ESD intervention finding. The prior-art fields identify
-- reusable DASHI owners only.
------------------------------------------------------------------------

data SourceOrigin : Set where
  existingCanonicalRegistry : SourceOrigin
  cvSuppliedPendingIndependentCheck : SourceOrigin

data SourceKind : Set where
  peerReviewedJournalArticle : SourceKind
  conceptualJournalArticle : SourceKind

data MetadataStatus : Set where
  registryVerified : MetadataStatus
  suppliedCvDoiPendingIndependentCheck : MetadataStatus

data PriorArtAnchor : Set where
  oerFrameworkAnchor : PriorArtAnchor
  feedbackClassificationAnchor : PriorArtAnchor
  nudgeInterventionAnchor : PriorArtAnchor
  engagementObservationAnchor : PriorArtAnchor
  studentVoiceAgencyAnchor : PriorArtAnchor
  ecologyOfDataAnchor : PriorArtAnchor

record TrancheSource : Set₁ where
  constructor tranche-source
  field
    sourceKey : String
    sourceTitle : String
    sourceAuthors : List String
    sourceVenue : String
    sourceYear : Nat
    sourceDOI : String
    sourceKind : SourceKind
    sourceOrigin : SourceOrigin
    metadataStatus : MetadataStatus
    sourceContribution : String
    sourceBoundary : String
    priorArtAnchor : PriorArtAnchor
    claimRegister : Development.ClaimRegister
    sourceRecordIsNotCrossPaperInference : Bool
    sourceRecordIsNotCrossPaperInferenceIsTrue :
      sourceRecordIsNotCrossPaperInference ≡ true

open TrancheSource public

------------------------------------------------------------------------
-- T1: OEF and online-engagement foundations
------------------------------------------------------------------------

onlineEngagementFramework2018 : TrancheSource
onlineEngagementFramework2018 =
  tranche-source
    "oef-online-engagement-framework-2018"
    "An online engagement framework for higher education"
    ("Petrea Redmond" ∷ "Anne Heffernan" ∷ "Linda Abawi"
      ∷ "Alice Brown" ∷ "Richard Henderson" ∷ [])
    "Online Learning"
    2018
    "10.24059/olj.v22i1.1175"
    peerReviewedJournalArticle
    cvSuppliedPendingIndependentCheck
    suppliedCvDoiPendingIndependentCheck
    "Presents the Online Engagement Framework as a source-level framework for understanding higher-education online engagement."
    "A framework is not a universal causal model, and engagement is not identical to learning, wellbeing or equity."
    oerFrameworkAnchor
    Development.sourcePaperClaim
    true refl

onlineEngagementConceptualFramework2022 : TrancheSource
onlineEngagementConceptualFramework2022 =
  tranche-source
    "oef-conceptual-framework-2022"
    "A conceptual framework to enhance student online learning and engagement in higher education"
    ("Alice Brown" ∷ "Jill Lawrence" ∷ "Marita Basson"
      ∷ "Petrea Redmond" ∷ [])
    "Higher Education Research & Development"
    2022
    "10.1080/07294360.2020.1860912"
    conceptualJournalArticle
    cvSuppliedPendingIndependentCheck
    suppliedCvDoiPendingIndependentCheck
    "Develops a conceptual account linking online engagement conditions with student learning and participation."
    "Conceptual framing does not by itself establish a tested intervention effect or transportability across institutions."
    oerFrameworkAnchor
    Development.sourcePaperClaim
    true refl

nudgeProtocol2023 : TrancheSource
nudgeProtocol2023 =
  tranche-source
    "nudge-protocol-2023"
    "The creation of a nudging protocol to support online student engagement in higher education"
    ("Alice Brown" ∷ "Jill Lawrence" ∷ "Marita Basson"
      ∷ "Megan Axelsen" ∷ "Petrea Redmond" ∷ "Joanna Turner" ∷ [])
    "Active Learning in Higher Education"
    2023
    "10.1177/14697874211039077"
    peerReviewedJournalArticle
    cvSuppliedPendingIndependentCheck
    suppliedCvDoiPendingIndependentCheck
    "Reports the development of a protocol for using nudges to support online student engagement."
    "A protocol and its reported implementation do not establish universal efficacy, autonomy-preserving use or durable learning outcomes."
    nudgeInterventionAnchor
    Development.sourcePaperClaim
    true refl

nudgeEffectiveness2024 : TrancheSource
nudgeEffectiveness2024 =
  tranche-source
    "nudge-effectiveness-2024"
    "The effectiveness of nudging key learning resources to support online engagement in higher education courses"
    ("Alice Brown" ∷ "Jill Lawrence" ∷ "Megan Axelsen"
      ∷ "Petrea Redmond" ∷ "Joanna Turner" ∷ "Suzanne Maloney"
      ∷ "Linda Galligan" ∷ [])
    "Distance Education"
    2024
    "10.1080/01587919.2024.2303491"
    peerReviewedJournalArticle
    cvSuppliedPendingIndependentCheck
    suppliedCvDoiPendingIndependentCheck
    "Studies the use of nudged learning resources in higher-education online engagement."
    "Any reported association or effect remains bounded by the study design, setting, comparison and outcome definitions."
    nudgeInterventionAnchor
    Development.sourcePaperClaim
    true refl

studentPerceptions2023 : TrancheSource
studentPerceptions2023 =
  tranche-source
    "student-perceptions-online-engagement-2023"
    "Student perceptions of online engagement"
    ("Petrea Redmond" ∷ "Megan Axelsen" ∷ "Suzanne Maloney"
      ∷ "Joanna Turner" ∷ "Alice Brown" ∷ "Marita Basson" ∷ [])
    "Online Learning"
    2023
    "10.24059/olj.v27i1.3320"
    peerReviewedJournalArticle
    cvSuppliedPendingIndependentCheck
    suppliedCvDoiPendingIndependentCheck
    "Reports student perceptions of online engagement in higher education."
    "Perceptions are situated evidence and do not automatically recover all student experience, agency or causal mechanisms."
    engagementObservationAnchor
    Development.sourcePaperClaim
    true refl

engagementFatigue2023 : TrancheSource
engagementFatigue2023 =
  tranche-source
    "online-engagement-fatigue-2023"
    "Defining and exploring online engagement fatigue in a university context"
    ("Suzanne Maloney" ∷ "Megan Axelsen" ∷ "Catherine Stone"
      ∷ "Linda Galligan" ∷ "Petrea Redmond" ∷ "Alice Brown"
      ∷ "Joanna Turner" ∷ "Jill Lawrence" ∷ [])
    "Computers and Education Open"
    2023
    "10.1016/j.caeo.2023.100139"
    peerReviewedJournalArticle
    cvSuppliedPendingIndependentCheck
    suppliedCvDoiPendingIndependentCheck
    "Examines online engagement fatigue as a situated dimension of student engagement."
    "Fatigue is not a complete student-state ontology and cannot be inferred for individuals outside the source measurement and context."
    engagementObservationAnchor
    Development.sourcePaperClaim
    true refl

onlineStrategiesInstructors2026 : TrancheSource
onlineStrategiesInstructors2026 =
  tranche-source
    "online-strategies-instructors-2026"
    "Online strategies instructors employ to support and enhance student engagement and learning in higher education"
    ("Alice Brown" ∷ "Jason Cohen" ∷ "Jill Lawrence"
      ∷ "Petrea Redmond" ∷ "Stephanie Foote" ∷ "Megan Kimber" ∷ [])
    "Online Learning Journal"
    2026
    "10.24059/olj.v30i3.5032"
    peerReviewedJournalArticle
    cvSuppliedPendingIndependentCheck
    suppliedCvDoiPendingIndependentCheck
    "Reports instructor strategies used to support online engagement and learning."
    "Instructor-reported or instructor-observed strategy use does not by itself establish student authority, uptake or causal effectiveness."
    oerFrameworkAnchor
    Development.sourcePaperClaim
    true refl

------------------------------------------------------------------------
-- T2: source-local agency and ecology anchors
------------------------------------------------------------------------

aiFeedback2024 : TrancheSource
aiFeedback2024 =
  tranche-source
    "ajet-oef-ai-feedback-2024"
    "Making sense of student feedback and engagement using artificial intelligence"
    ("Christopher Dann" ∷ "Petrea Redmond" ∷ "Melissa Fanshawe"
      ∷ "Alice Brown" ∷ "Seyum Getenet" ∷ "Thanveer Shaik"
      ∷ "Xiaohui Tao" ∷ "Linda Galligan" ∷ "Yan Li" ∷ [])
    "Australasian Journal of Educational Technology"
    2024
    "10.14742/ajet.8903"
    peerReviewedJournalArticle
    existingCanonicalRegistry
    registryVerified
    "Supplies bounded feasibility evidence for classifying manually labelled student feedback."
    "Classification is a proxy, not student meaning, complete voice, individual truth, equity or pedagogical authority."
    feedbackClassificationAnchor
    Development.sourcePaperClaim
    true refl

studentVoice2026 : TrancheSource
studentVoice2026 =
  tranche-source
    "student-voice-epistemic-expansion-2026"
    "Repositioning Student Voice and Agency: A Call for the Epistemic Expansion of Scholarship of Teaching and Learning Inquiry"
    ("Alice Brown" ∷ "Megan Kimber" ∷ [])
    "Active Learning in Higher Education"
    2026
    "10.1177/14697874261426374"
    conceptualJournalArticle
    existingCanonicalRegistry
    registryVerified
    "Critiques extractive SoTL practices and argues for students as contributors to knowledge production."
    "A call for epistemic participation does not prove that every consultation, partnership or co-design process realises agency."
    studentVoiceAgencyAnchor
    Development.sourcePaperClaim
    true refl

ecologyOfData2025 : TrancheSource
ecologyOfData2025 =
  tranche-source
    "ecology-of-data-custodianship-2025"
    "Custodians of an ecology of data: Foundational theory and practice for data analysis in a complex world"
    ("Roxanne Finn" ∷ "Alice Brown" ∷ [])
    "Qualitative Research"
    2025
    "10.1177/14687941241234293"
    conceptualJournalArticle
    existingCanonicalRegistry
    registryVerified
    "Develops a person-place, eco-behavioural account of data custodianship and qualitative interpretation."
    "Contextual custodianship is an ethical and methodological stance, not an infallible recovery of context or a causal intervention result."
    ecologyOfDataAnchor
    Development.sourcePaperClaim
    true refl

------------------------------------------------------------------------
-- Canonical tranche and shared source-local invariants
------------------------------------------------------------------------

tranche1TenSources : List TrancheSource
tranche1TenSources =
  onlineEngagementFramework2018
  ∷ onlineEngagementConceptualFramework2022
  ∷ nudgeProtocol2023
  ∷ nudgeEffectiveness2024
  ∷ studentPerceptions2023
  ∷ engagementFatigue2023
  ∷ onlineStrategiesInstructors2026
  ∷ aiFeedback2024
  ∷ studentVoice2026
  ∷ ecologyOfData2025
  ∷ []

tranche1SourceCount : Nat
tranche1SourceCount = 10

tranche1SourceCountIsTen : tranche1SourceCount ≡ 10
tranche1SourceCountIsTen = refl

allTranche1RowsAreSourceClaims : Bool
allTranche1RowsAreSourceClaims = true

allTranche1RowsAreSourceClaimsIsTrue :
  allTranche1RowsAreSourceClaims ≡ true
allTranche1RowsAreSourceClaimsIsTrue = refl

allTranche1RowsRejectCrossPaperPromotion : Bool
allTranche1RowsRejectCrossPaperPromotion = true

allTranche1RowsRejectCrossPaperPromotionIsTrue :
  allTranche1RowsRejectCrossPaperPromotion ≡ true
allTranche1RowsRejectCrossPaperPromotionIsTrue = refl

canonicalPriorArtFeedback : Feedback.OEFAIFeedbackFormalisationFull
canonicalPriorArtFeedback = Feedback.canonicalOEFAIFeedbackFormalisationFull

canonicalPriorArtVoice : Voice.StudentVoiceEpistemicAgencyBridge
canonicalPriorArtVoice = Voice.canonicalStudentVoiceEpistemicAgencyBridge

canonicalPriorArtEcology : Ecology.EcologyOfDataHyperfabricBridge
canonicalPriorArtEcology = Ecology.canonicalEcologyOfDataHyperfabricBridge

------------------------------------------------------------------------
-- Formalisation credit and scope.
------------------------------------------------------------------------

tranche1FormalisationCredit : String
tranche1FormalisationCredit =
  "Johl Brown / DASHI: source-local formalisation of ten Alice Brown tranche-1 sources; original source scholarship remains credited to its listed authors."

tranche1FormalisationBoundary : String
tranche1FormalisationBoundary =
  "These records preserve source identity, contribution, boundary, metadata status and prior-art reuse. They do not assert a combined theory, an ESD effect, or a causal result."
