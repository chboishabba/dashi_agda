module DASHI.Biology.HumourOnlineEngagementFramework where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String)

import DASHI.Biology.EducationCorpusSourceRegistry as Sources

------------------------------------------------------------------------
-- SOURCE-BOUND HUMOUR FRAMEWORK
--
-- Bibliographic anchor:
--   Alice Brown, Josephine Pryce, Anja Pabel (2025),
--   "Considerations for integrating humour as a strategy to heighten online
--   student engagement and learning in higher education: An emerging
--   framework", Higher Education Research and Development Society of
--   Australasia (HERDSA) Conference, Perth, p. 64.
--   DOI: no DOI assigned/listed for the conference item.
--
-- Content basis:
--   The seven-consideration surface below is source-bound to the supplied
--   manuscript/draft discussed in the accompanying correspondence.  The
--   bibliographic conference item anchors author/title/venue/year; this module
--   does not promote the richer draft into a peer-reviewed empirical claim.
--
-- Source/DASHI boundary:
--   This file preserves the framework before any later intersectional,
--   epistemic-agency, PNF, hyperfabric, or dynamic-quotient reinterpretation.
------------------------------------------------------------------------

data HumourConsideration : Set where
  rationaleConsideration : HumourConsideration
  presenterConsideration : HumourConsideration
  audienceContextConsideration : HumourConsideration
  contentConsideration : HumourConsideration
  technicalSkillsConsideration : HumourConsideration
  humourTypeConsideration : HumourConsideration
  feedbackConsideration : HumourConsideration

considerationName : HumourConsideration → String
considerationName rationaleConsideration = "rationale"
considerationName presenterConsideration = "presenter disposition and skills"
considerationName audienceContextConsideration = "audience and context"
considerationName contentConsideration = "content"
considerationName technicalSkillsConsideration = "technical skills / delivery"
considerationName humourTypeConsideration = "type of humour"
considerationName feedbackConsideration = "feedback to humour"

canonicalHumourConsiderations : List HumourConsideration
canonicalHumourConsiderations =
  rationaleConsideration
  ∷ presenterConsideration
  ∷ audienceContextConsideration
  ∷ contentConsideration
  ∷ technicalSkillsConsideration
  ∷ humourTypeConsideration
  ∷ feedbackConsideration
  ∷ []

------------------------------------------------------------------------
-- Source-level role orientation.
--
-- These roles describe the grammar of the supplied framework.  They do not
-- claim teacher intent determines student meaning and do not yet import the
-- later Brown/Kimber epistemic-agency correction.
------------------------------------------------------------------------

data FrameworkParticipantRole : Set where
  teacherDesignerRole : FrameworkParticipantRole
  studentAudienceRole : FrameworkParticipantRole
  studentFeedbackRole : FrameworkParticipantRole
  studentHumourContributorRole : FrameworkParticipantRole

primaryRoleAt : HumourConsideration → FrameworkParticipantRole
primaryRoleAt rationaleConsideration = teacherDesignerRole
primaryRoleAt presenterConsideration = teacherDesignerRole
primaryRoleAt audienceContextConsideration = studentAudienceRole
primaryRoleAt contentConsideration = teacherDesignerRole
primaryRoleAt technicalSkillsConsideration = teacherDesignerRole
primaryRoleAt humourTypeConsideration = teacherDesignerRole
primaryRoleAt feedbackConsideration = studentFeedbackRole

record HumourFrameworkSourceSurface : Set where
  constructor humourFrameworkSourceSurface
  field
    sourcePaper : Sources.PaperReference
    sourcePaperIsCanonical : sourcePaper ≡ Sources.humourFrameworkPaper
    considerations : List HumourConsideration
    considerationsAreCanonical : considerations ≡ canonicalHumourConsiderations

    researcherCoConstructionReported : Bool
    researcherCoConstructionReportedIsTrue :
      researcherCoConstructionReported ≡ true

    studentFrameworkCoConstructionReported : Bool
    studentFrameworkCoConstructionReportedIsFalse :
      studentFrameworkCoConstructionReported ≡ false

    futureWorkSeeksStudentPerspectives : Bool
    futureWorkSeeksStudentPerspectivesIsTrue :
      futureWorkSeeksStudentPerspectives ≡ true

    studentHumourContributionMentioned : Bool
    studentHumourContributionMentionedIsTrue :
      studentHumourContributionMentioned ≡ true

    sourceFrameworkClaimsEpistemicAgency : Bool
    sourceFrameworkClaimsEpistemicAgencyIsFalse :
      sourceFrameworkClaimsEpistemicAgency ≡ false

    sourceFrameworkPreservedBeforeLaterCorrection : Bool
    sourceFrameworkPreservedBeforeLaterCorrectionIsTrue :
      sourceFrameworkPreservedBeforeLaterCorrection ≡ true

    reading : String

open HumourFrameworkSourceSurface public

canonicalHumourFrameworkSourceSurface : HumourFrameworkSourceSurface
canonicalHumourFrameworkSourceSurface =
  humourFrameworkSourceSurface
    Sources.humourFrameworkPaper refl
    canonicalHumourConsiderations refl
    true refl
    false refl
    true refl
    true refl
    false refl
    true refl
    "Source-bound emerging framework: researchers co-construct seven practical considerations for online humour; students are primarily modelled as audience and feedback sources, with student humour contribution mentioned and student perspectives proposed as future work. No later epistemic-agency, intersectional-hyperfabric or dynamic-safety claim is retrofitted into the source paper."


------------------------------------------------------------------------
-- Published Table 2 (pp. 9-10) reconciliation; independent DASHI encoding.
-- Source: Sources.humourFrameworkPublishedPaper, DOI 10.24059/olj.v30i4.5276.
-- The correspondence concerns the seven ordered consideration categories,
-- not equality of the entire supplied draft and journal text.
------------------------------------------------------------------------

data PublishedTable2Row : Set where
  c1 c2 c3 c4 c5 c6 c7 : PublishedTable2Row

publishedToConsideration : PublishedTable2Row → HumourConsideration
publishedToConsideration c1 = rationaleConsideration
publishedToConsideration c2 = presenterConsideration
publishedToConsideration c3 = audienceContextConsideration
publishedToConsideration c4 = contentConsideration
publishedToConsideration c5 = technicalSkillsConsideration
publishedToConsideration c6 = humourTypeConsideration
publishedToConsideration c7 = feedbackConsideration

considerationToPublished : HumourConsideration → PublishedTable2Row
considerationToPublished rationaleConsideration = c1
considerationToPublished presenterConsideration = c2
considerationToPublished audienceContextConsideration = c3
considerationToPublished contentConsideration = c4
considerationToPublished technicalSkillsConsideration = c5
considerationToPublished humourTypeConsideration = c6
considerationToPublished feedbackConsideration = c7

publishedRoundTrip : (r : PublishedTable2Row) →
  considerationToPublished (publishedToConsideration r) ≡ r
publishedRoundTrip c1 = refl
publishedRoundTrip c2 = refl
publishedRoundTrip c3 = refl
publishedRoundTrip c4 = refl
publishedRoundTrip c5 = refl
publishedRoundTrip c6 = refl
publishedRoundTrip c7 = refl

historicalRoundTrip : (c : HumourConsideration) →
  publishedToConsideration (considerationToPublished c) ≡ c
historicalRoundTrip rationaleConsideration = refl
historicalRoundTrip presenterConsideration = refl
historicalRoundTrip audienceContextConsideration = refl
historicalRoundTrip contentConsideration = refl
historicalRoundTrip technicalSkillsConsideration = refl
historicalRoundTrip humourTypeConsideration = refl
historicalRoundTrip feedbackConsideration = refl

publishedTable2Rows : List PublishedTable2Row
publishedTable2Rows = c1 ∷ c2 ∷ c3 ∷ c4 ∷ c5 ∷ c6 ∷ c7 ∷ []

decodePublishedRows : List PublishedTable2Row → List HumourConsideration
decodePublishedRows [] = []
decodePublishedRows (r ∷ rs) = publishedToConsideration r ∷ decodePublishedRows rs

publishedOrderPreserved :
  decodePublishedRows publishedTable2Rows ≡ canonicalHumourConsiderations
publishedOrderPreserved = refl

data PublishedMethodStage : Set where
  narrativeReview thematicClustering criticalSynthesis
    contextualInterpretation frameworkDevelopment : PublishedMethodStage

publishedMethodStages : List PublishedMethodStage
publishedMethodStages =
  narrativeReview ∷ thematicClustering ∷ criticalSynthesis ∷
  contextualInterpretation ∷ frameworkDevelopment ∷ []

data PublishedResearchProposal : Set where
  learnerCoResearch inclusiveDesign neurodiverseScaffolding
    formalFrameworkValidation : PublishedResearchProposal

publishedFutureResearch : List PublishedResearchProposal
publishedFutureResearch =
  learnerCoResearch ∷ inclusiveDesign ∷ neurodiverseScaffolding ∷
  formalFrameworkValidation ∷ []

publishedFrameworkPaper : Sources.PaperReference
publishedFrameworkPaper = Sources.humourFrameworkPublishedPaper

publishedSourceBoundary : String
publishedSourceBoundary =
  "Figure 1 p. 7 describes revisiting themes; Table 2 pp. 9-10 specifies the considerations; pp. 15-17 propose student-inclusive validation; p. 18 declares no primary participant data. The framework is conceptual and not formally tested."


-- Source-bound claim/locator index. These are paraphrased extraction
-- candidates, not reviewed EvidenceSpan objects or causal estimates.
-- Pabel/Brown/Pryce retain authorship of the article; source antecedents
-- remain attributable separately. The index/typing is Johl Brown / DASHI.

data PublishedEvidenceRole : Set where
  conceptualConsideration antecedentModel methodologicalDescription
    explicitLimitation proposedResearch : PublishedEvidenceRole

data PublishedClaim : Set where
  table2Claim : PublishedTable2Row → PublishedClaim
  figure1Method : PublishedClaim
  threeCsAntecedent : PublishedClaim
  riskTaxonomyAntecedent : PublishedClaim
  frameworkNotFormallyTested : PublishedClaim
  noPrimaryParticipantData : PublishedClaim
  informalFeedbackNotValidation : PublishedClaim
  futureResearchClaim : PublishedResearchProposal → PublishedClaim

publishedClaimRole : PublishedClaim → PublishedEvidenceRole
publishedClaimRole (table2Claim _) = conceptualConsideration
publishedClaimRole figure1Method = methodologicalDescription
publishedClaimRole threeCsAntecedent = antecedentModel
publishedClaimRole riskTaxonomyAntecedent = antecedentModel
publishedClaimRole frameworkNotFormallyTested = explicitLimitation
publishedClaimRole noPrimaryParticipantData = explicitLimitation
publishedClaimRole informalFeedbackNotValidation = explicitLimitation
publishedClaimRole (futureResearchClaim _) = proposedResearch

publishedClaimLocator : PublishedClaim → String
publishedClaimLocator (table2Claim c1) = "Table 2 p. 9 C1"
publishedClaimLocator (table2Claim c2) = "Table 2 p. 9 C2"
publishedClaimLocator (table2Claim c3) = "Table 2 p. 9 C3"
publishedClaimLocator (table2Claim c4) = "Table 2 p. 9 C4"
publishedClaimLocator (table2Claim c5) = "Table 2 pp. 9-10 C5"
publishedClaimLocator (table2Claim c6) = "Table 2 p. 10 C6"
publishedClaimLocator (table2Claim c7) = "Table 2 p. 10 C7"
publishedClaimLocator figure1Method = "Figure 1 and methodology p. 7"
publishedClaimLocator threeCsAntecedent = "pp. 4-6"
publishedClaimLocator riskTaxonomyAntecedent = "Table 1 p. 4"
publishedClaimLocator frameworkNotFormallyTested = "p. 15"
publishedClaimLocator noPrimaryParticipantData = "Research and Publication Ethics p. 18"
publishedClaimLocator informalFeedbackNotValidation = "p. 15"
publishedClaimLocator (futureResearchClaim learnerCoResearch) = "p. 16"
publishedClaimLocator (futureResearchClaim inclusiveDesign) = "pp. 15-16"
publishedClaimLocator (futureResearchClaim neurodiverseScaffolding) = "pp. 15-16"
publishedClaimLocator (futureResearchClaim formalFrameworkValidation) = "p. 15"

publishedClaimReading : PublishedClaim → String
publishedClaimReading (table2Claim c1) = "Consider educator purpose, including emotional ease, attention and connection."
publishedClaimReading (table2Claim c2) = "Consider educator confidence, disposition and repertoire."
publishedClaimReading (table2Claim c3) = "Adapt to learners and setting; avoid harm and exclusion."
publishedClaimReading (table2Claim c4) = "Distinguish prepared curriculum-linked and spontaneous material."
publishedClaimReading (table2Claim c5) = "Plan timing, delivery and placement across online touchpoints."
publishedClaimReading (table2Claim c6) = "Select a humour form appropriate to its communication medium."
publishedClaimReading (table2Claim c7) = "Consider student reactions and adjust subsequent use."
publishedClaimReading figure1Method = "Narrative review, clustering, critical synthesis, contextual interpretation and framework development with iteration."
publishedClaimReading threeCsAntecedent = "Comfort, concentration and connections are applied from Pearce (2009) and Pearce/Pabel (2015)."
publishedClaimReading riskTaxonomyAntecedent = "Table 1 adapts lower, moderate and higher risk strategies from Berk (2021); not a universal empirical risk ordering."
publishedClaimReading frameworkNotFormallyTested = "The framework remains conceptual and untested."
publishedClaimReading noPrimaryParticipantData = "This synthesis collected no primary human participant data."
publishedClaimReading informalFeedbackNotValidation = "Informal dissemination responses were not formally collected or analysed."
publishedClaimReading (futureResearchClaim learnerCoResearch) = "Proposed learner co-research and collaborative validation."
publishedClaimReading (futureResearchClaim inclusiveDesign) = "Proposed investigation of accessibility and humour-based universal design."
publishedClaimReading (futureResearchClaim neurodiverseScaffolding) = "Proposed testing of comprehension scaffolding across cognitive profiles."
publishedClaimReading (futureResearchClaim formalFrameworkValidation) = "Proposed empirical testing, including risks and interaction among considerations."

publishedClaimSource : PublishedClaim → Sources.PaperReference
publishedClaimSource _ = publishedFrameworkPaper

canonicalPublishedClaims : List PublishedClaim
canonicalPublishedClaims =
  table2Claim c1 ∷ table2Claim c2 ∷ table2Claim c3 ∷
  table2Claim c4 ∷ table2Claim c5 ∷ table2Claim c6 ∷ table2Claim c7 ∷
  figure1Method ∷ threeCsAntecedent ∷ riskTaxonomyAntecedent ∷
  frameworkNotFormallyTested ∷ noPrimaryParticipantData ∷
  informalFeedbackNotValidation ∷ futureResearchClaim learnerCoResearch ∷
  futureResearchClaim inclusiveDesign ∷ futureResearchClaim neurodiverseScaffolding ∷
  futureResearchClaim formalFrameworkValidation ∷ []
