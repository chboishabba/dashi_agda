module DASHI.Education.DigitalESDGetenetArtifactRelevanceExact where

-- Getenet, S.; Burke, K.; Fanshawe, M.; Brown, A. (2026).
-- Supporting online learning in teacher education: student-identified
-- strategies and social constructivist implications. Distance Education.
-- DOI 10.1080/01587919.2026.2669288, online 20 May 2026.
-- Original published 23-page PDF (one cover page; printed page = PDF index-1).
-- Recovered from user-provided file library, raw SHA-256 checked locally.
-- Johl Brown / DASHI: exact coordinate bindings, candidate paraphrases,
-- and source relevance / admission checks. No new empirical claim or
-- independent reviewer approval. No original PDF text redistributed.
open import DASHI.Core.Prelude
import DASHI.Education.DigitalESDGetenetSourcePartCandidateExact as E
import DASHI.Education.DigitalESDOpenAxisStudyPartWorldExact as W
import DASHI.Education.DigitalESDSLRSourceReviewBridgeExact as SLR
import DASHI.Education.DigitalESDSituatedAuditObserverExact as Situated
import DASHI.Interop.SLRCanonicalEvidenceSubstrateExact as Canonical
import DASHI.Education.IntersectionalPrincipleFutureLanguageExact as Upgrade
import DASHI.Education.IntersectionalIndexedConsumerResidualCubeExact as Cube
import DASHI.Education.IntersectionalLatentRelationalInterfaceExact as Latent
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Nullary using (Dec; yes; no)
import Data.Nat.Properties as NatP
import DASHI.Education.DigitalESDDependencyScopedWorldRevisionExact as Rev

Part : Set
Part = E.StudyPart E.getenetStudy
Axis : Set
Axis = E.CandidateAxis

digest : String
digest = "00f44527552698a3c1e0938613f0f0fd1573469fbf8290aa9db512af9c57f174"

revision : String
revision = "sha256:00f44527552698a3c1e0938613f0f0fd1573469fbf8290aa9db512af9c57f174"

manifestation : Canonical.EvidenceManifestation
manifestation = Canonical.mkCandidateManifestation
  "getenet-2026-published-pdf" Canonical.pdfDocument
  "https://doi.org/10.1080/01587919.2026.2669288"
  revision digest "User library file recovered; locally hashed; 23 PDF pages"

sourceRevision : Canonical.EvidenceSourceRevision
sourceRevision = Canonical.mkSourceRevision manifestation "exact recovered PDF bytes"

-- Each constructor has a unique, typed part/axis address. The spans use
-- 1-based PDF page number and zero-based half-open Unicode character
-- offsets in PyMuPDF 1.26.7 page.get_text(), soft hyphens removed, then
-- split()/single-space join. Multi-segment digest joins slices with LF.
data Anchor : Part → Axis → Set where
  questions : Anchor E.originalQuestions E.pedagogyAndLearning
  sample : Anchor E.eligiblePopulationAndSampling E.participantVoice
  instrument : Anchor E.openResponseInstrument E.participantVoice
  coding : Anchor E.codingAndThematicMethod E.pedagogyAndLearning
  positionality : Anchor E.researcherPositionality E.researcherEpistemicPosition
  autonomyCount : Anchor E.autonomyAndFlexibility E.pedagogyAndLearning
  resourceCount : Anchor E.accessibleResources E.pedagogyAndLearning
  communityCount : Anchor E.communityAndInteraction E.pedagogyAndLearning
  scaffoldCount : Anchor E.scaffoldingAndGuidance E.pedagogyAndLearning
  organisationCount : Anchor E.selfOrganisation E.pedagogyAndLearning
  negativeCount : Anchor E.negativeAndOutlierResponses E.pedagogyAndLearning
  demographics : Anchor E.eligiblePopulationAndSampling E.effectiveDisabilityAccess
  autonomyVoice : Anchor E.autonomyAndFlexibility E.participantVoice
  resourceVoice : Anchor E.accessibleResources E.participantVoice
  forumAuthority : Anchor E.communityAndInteraction E.consequentialDecisionAuthority
  nonresponse : Anchor E.unobservedAndExcludedPositions E.participantVoice
  theory : Anchor E.socialConstructivistTheory E.pedagogyAndLearning
  conclusion : Anchor E.boundedOriginalInterpretation E.pedagogyAndLearning
  limits : Anchor E.boundedOriginalInterpretation E.researcherEpistemicPosition
  negativeVoice : Anchor E.negativeAndOutlierResponses E.participantVoice

record AnchorDetails : Set where
  constructor details
  field
    key coordinate spanDigest question report ceiling : String
open AnchorDetails public

anchorDetails : ∀ {p a} → Anchor p a → AnchorDetails
anchorDetails questions = details "questions" "3:2147-2498" "17937e5770ea662172e268d9d38746e9f9ca31bf38b1711ef60f74206f0cdc57"
  "What questions did the study ask?" "Three research questions on helpful ideas, theoretical alignment and design implications."
  "Research questions; not empirical answers."
anchorDetails sample = details "sample" "7:1899-2594;8:156-310" "eab5c7e3088f0da370175bfddee030c5da12370802b1fbe68b548c98d608d788"
  "Who supplied the study responses?" "584 responses from 885 survey invitations across 12 offerings, 2019-2024."
  "No demographic stratification or unique-person nonresponse inference."
anchorDetails instrument = details "instrument" "7:2594-3114;8:0-310" "62e7d11b20300a59d02e8634a0bd1cffb1ce36b26af34d735941fe3bbb3c8466"
  "What was the elicitation instrument?" "One open-ended helpful-idea question."
  "Elicited self-report, not exhaustive experience or decision authority."
anchorDetails coding = details "coding" "8:310-2808;9:20-1738;10:1150-1256" "f074cb22336e1cf4197f830280dcf8fe0635090fa37983bc8162aab127beef9a"
  "How were the reported themes constructed?" "Inductive six-phase thematic analysis; 45 responses assigned two themes."
  "Author-reported method, not independently reproduced coding."
anchorDetails positionality = details "positionality" "9:1738-2089;10:21-597" "8274bd6737d1c9ebf1339a528518b196c33724513b576e0b943bda9d258c1315"
  "What researcher positions and safeguards are reported?" "Teacher-educator positionality, independent initial coding and negotiation."
  "Reported reflexive practice, not a proof of absence of bias."
anchorDetails autonomyCount = details "autonomyCount" "10:2622-2663" "b2bd46d7e71a14fe461b5493adde39af6c6d3628af02914409fa98ca4543d0a7"
  "What is the reported autonomy theme assignment count?" "101 coded assignments in Table 2."
  "Assignment count, not causal effect or general autonomy."
anchorDetails resourceCount = details "resourceCount" "10:2514-2568" "bdc002c8cbf9405766e3fba4a53257333a735009342e5cda6b71f44a3ddefd1d"
  "What is the reported resources theme assignment count?" "126 coded assignments in Table 2."
  "Assignment count, not measured disability access."
anchorDetails communityCount = details "communityCount" "10:2470-2514" "72964779a91f4ac86d2d91d4740d812831370e21a4f9782fa125c236410c48ff"
  "What is the reported interaction theme assignment count?" "146 coded assignments in Table 2."
  "Assignment count, not measured consequential authority."
anchorDetails scaffoldCount = details "scaffoldCount" "10:2663-2702" "b72fc7614ab40c21605ce1ad02b1c906a75ea0011f1ccce924e29e872f22a48c"
  "What is the reported scaffolding theme assignment count?" "100 coded assignments in Table 2."
  "Assignment count, not intervention effect."
anchorDetails organisationCount = details "organisationCount" "10:2568-2622" "e47c4206060100a900e98a0a9d27172bb8b2218da82c15eeae5c01117012220f"
  "What is the reported self-management theme assignment count?" "115 coded assignments in Table 2."
  "Assignment count, not independent autonomy or benefit."
anchorDetails negativeCount = details "negativeCount" "10:2702-2757" "9908a04c7d6f160ff50f9914a56d02f0194de2a8875f3436a98ec2bb229d3e2a"
  "What contrasting categories and total assignments are reported?" "26 negative, 15 outliers; total 629 assignments."
  "Not an exhaustive negative-experience prevalence estimate."
anchorDetails demographics = details "demographics" "7:2301-2594" "58d0c20b6a480b6e7327276504a4351d63404a4319a9bffe7365fe16cc9e2f05"
  "Were cohort-specific demographic data collected?" "The authors state cohort-specific demographics were not collected."
  "Evidence of scoped measurement limitation, not direct measurement of disability-specific access."
anchorDetails autonomyVoice = details "autonomyVoice" "10:1990-2406;11:21-615" "68aa8de5edb0bb3613ed6071e8b43ca84443e4360fc8745e4e6e32678e8cb418"
  "How do the published learner examples describe flexibility?" "Selected examples of scheduling, caring/work obligations and revisiting material."
  "Source-mediated excerpts, not independently recovered participant histories."
anchorDetails resourceVoice = details "resourceVoice" "11:2303-3236" "480959a26409e657109c9eb7965252f273e08fc363161d6aefe10e086d3063c0"
  "How do published learners describe resource access?" "Examples describe printing and recorded tutorials fitting circumstances."
  "No disability inference or universal accessibility."
anchorDetails forumAuthority = details "forumAuthority" "12:1548-1792;16:1712-2035" "657776b3303e52ac783273539d45a7eb4b6c9d8f1fdab743756c53686b611724"
  "What assessment constraint contextualises participation?" "Weekly forums described as mandatory learning; forum posts part of assessment."
  "Contextual evidence only; no actual participant authority, refusal or alternatives established."
anchorDetails nonresponse = details "nonresponse" "8:156-310" "06c6706fdffc585da543dedd119911e9dae2ca5fcc0e69632d4d2f2fe02a7465"
  "What invitation-minus-response denominator is recoverable?" "885 minus 584 equals 301 invitation-minus-response units."
  "No unique-person assertion or imputation of absent experiences."
anchorDetails theory = details "theory" "4:3376-3607" "2f6fd1fce33c6bf7aa01b7fadbcb6141fc5f71586d84a169d693012c6de5720e"
  "What theoretical lens frames the research?" "Social constructivism is introduced as an interactive-learning lens."
  "Theoretical framing, not a tested mechanism."
anchorDetails conclusion = details "conclusion" "19:196-1362" "4f24a3eb9894a47f8108e1b0e539f33274f8ab4884c391899cd26e1e6256fe59"
  "What bounded interpretation do the authors give?" "Five supportive themes, contrasting challenges, interpreted through social constructivism."
  "Descriptive and interpretive findings, no universal causal efficacy."
anchorDetails limits = details "limits" "19:1362-1884" "2075053e0f37ec720f4f48701102b306c0b152b072974b7ebb5e5762ca47a483"
  "What limitations do the authors state?" "Single open response, potential recall bias, positive prompt and need for broader evidence."
  "Limits the claim ceiling, not an estimate of bias magnitude."
anchorDetails negativeVoice = details "negativeVoice" "15:21-1687" "db611135945d995f13d7c2fe64304d32982daf3bc118ca185255c89fe9d69db6"
  "What contrasting learner experiences are illustrated?" "Selected reports of difficulty, reduced support and disengagement."
  "Source-mediated accounts; no diagnostic or causal inference."

span : ∀ {p a} → Anchor p a → Canonical.EvidenceSpan
span x = Canonical.mkStructuredCoordinate revision (key (anchorDetails x))
  (coordinate (anchorDetails x))

observation : ∀ {p a} → Anchor p a → Canonical.EvidenceObservation
observation x = Canonical.mkCandidateObservation (key (anchorDetails x))
  revision (span x) (question (anchorDetails x)) (report (anchorDetails x))

spanWeld : ∀ {p a} (x : Anchor p a) →
  Canonical.ObservationRevisionWeld (observation x)
spanWeld x = Canonical.observation-revision-weld refl

-- The scoped unmeasured disability cell has a real limitation anchor but
-- is not promoted to a measured participant-access observation.
data ReportEligible : ∀ {p a} → Anchor p a → Set where
  eligible-questions : ReportEligible questions
  eligible-sample : ReportEligible sample
  eligible-instrument : ReportEligible instrument
  eligible-coding : ReportEligible coding
  eligible-positionality : ReportEligible positionality
  eligible-autonomyCount : ReportEligible autonomyCount
  eligible-resourceCount : ReportEligible resourceCount
  eligible-communityCount : ReportEligible communityCount
  eligible-scaffoldCount : ReportEligible scaffoldCount
  eligible-organisationCount : ReportEligible organisationCount
  eligible-negativeCount : ReportEligible negativeCount
  eligible-autonomyVoice : ReportEligible autonomyVoice
  eligible-resourceVoice : ReportEligible resourceVoice
  eligible-forumAuthority : ReportEligible forumAuthority
  eligible-nonresponse : ReportEligible nonresponse
  eligible-theory : ReportEligible theory
  eligible-conclusion : ReportEligible conclusion
  eligible-limits : ReportEligible limits
  eligible-negativeVoice : ReportEligible negativeVoice

candidateOf : SLR.ReviewedSLRAuditObservation E.getenetSource →
  SLR.SLRCandidateAuditObservation E.getenetSource
candidateOf r = SLR.candidate (SLR.reviewReceipt r)

-- Application-specific relevance is exact source/revision + typed address +
-- actual candidate observation + reviewed scoped question and claim ceiling.
-- Do not choose a trivial predicate inside a receipt. The numeric audit
-- score is not invented by this owner. Original reviewed observation must
-- also agree with the actual candidate observation accepted for review.
record RelevantAt (p : Part) (a : Axis)
  (r : SLR.ReviewedSLRAuditObservation E.getenetSource) : Set where
  constructor relevant-at
  field
    anchor : Anchor p a
    reportEligible : ReportEligible anchor
    exactCanonicalObservation :
      SLR.canonicalEvidenceObservation (candidateOf r) ≡ observation anchor
    exactCandidateDigest :
      SLR.fullTextArtifactSha256 (SLR.SLRSourceUnitAnalysisReceipt.fullText (SLR.SLRCandidateAuditObservation.analysis (candidateOf r))) ≡ digest
    exactCandidateRevision :
      SLR.fullTextRevisionReference (SLR.SLRSourceUnitAnalysisReceipt.fullText (SLR.SLRCandidateAuditObservation.analysis (candidateOf r))) ≡ revision
    reviewedMatchesCandidate :
      SLR.reviewedObservation r ≡ SLR.candidateObservation (candidateOf r)
    reviewedQuestionIsAnchor :
      Situated.consumerQuestion (SLR.reviewedObservation r) ≡ question (anchorDetails anchor)
    reviewedCeilingIsAnchor :
      Situated.claimCeilingReading (SLR.reviewedObservation r) ≡ ceiling (anchorDetails anchor)

relevance : (s : E.OriginalStudy) → (p : E.StudyPart s) → (a : Axis) →
  SLR.ReviewedSLRAuditObservation (W.studySource E.studyScope s) → Set
relevance E.getenetStudy p a r = RelevantAt p a r

module Migrated = Upgrade.EvidenceScopeUpgrade relevance

scope : W.StudyWorldScope
scope = Migrated.upgradedScope

baseline : W.AccountedStudyWorld scope
baseline = Migrated.migratedWorld

-- Source inspection pays four additional BOUNDED candidate accounts.
-- Preserve the old baseline exactly; this is accounting enrichment, not
-- source revision, causal identification or reviewed admission.
newAccount : ∀ (p : Part) (a : Axis) → W.PartAxisAccounting scope E.getenetStudy p a
newAccount E.socialConstructivistTheory E.pedagogyAndLearning = W.sourceReportedPendingReview
  "PDF structured coordinate 4:3376-3607" "Social constructivism is introduced as an interactive-learning lens." "Theoretical framing, not a tested mechanism. Independent SLR review/admission pending."
newAccount E.boundedOriginalInterpretation E.pedagogyAndLearning = W.sourceReportedPendingReview
  "PDF structured coordinate 19:196-1362" "Five supportive themes, contrasting challenges, interpreted through social constructivism." "Descriptive and interpretive findings, no universal causal efficacy. Independent SLR review/admission pending."
newAccount E.boundedOriginalInterpretation E.researcherEpistemicPosition = W.sourceReportedPendingReview
  "PDF structured coordinate 19:1362-1884" "Single open response, potential recall bias, positive prompt and need for broader evidence." "Limits the claim ceiling, not an estimate of bias magnitude. Independent SLR review/admission pending."
newAccount E.negativeAndOutlierResponses E.participantVoice = W.sourceReportedPendingReview
  "PDF structured coordinate 15:21-1687" "Selected reports of difficulty, reduced support and disengagement." "Source-mediated accounts; no diagnostic or causal inference. Independent SLR review/admission pending."
newAccount p a = W.accounting baseline E.getenetStudy p a

sourceAnchoredWorld : W.AccountedStudyWorld scope
sourceAnchoredWorld = W.accounted-study-world (λ { E.getenetStudy → newAccount })

-- Additional packet coherence obligations. The generic owner already
-- enforces reviewed membership and admitted-fabric membership. This
-- adapter refuses a different candidate analysis, even if revision labels
-- have been copied, and requires actual membership in the packet.
record ExactArtifactAdmission (p : Part) (a : Axis) : Set₁ where
  field
    receipt : W.ReviewedPartAxisEvidence scope E.getenetStudy p a
    exactPacketDigest :
      SLR.fullTextArtifactSha256 (SLR.SLRSourceReviewPacket.fullText (W.packet receipt)) ≡ digest
    exactPacketRevision :
      SLR.fullTextRevisionReference (SLR.SLRSourceReviewPacket.fullText (W.packet receipt)) ≡ revision
    candidateInPacket :
      candidateOf (W.reviewed receipt) ∈ SLR.candidateObservations (W.packet receipt)
    candidateAnalysisIsPacketAnalysis :
      SLR.SLRCandidateAuditObservation.analysis (candidateOf (W.reviewed receipt)) ≡ SLR.SLRSourceReviewPacket.analysis (W.packet receipt)

admitExact : ∀ {p a} → ExactArtifactAdmission p a →
  W.PartAxisAccounting scope E.getenetStudy p a
admitExact r = W.directReviewed (ExactArtifactAdmission.receipt r)

-- Concrete source limitation stays unmeasured; there is no report-eligible
-- anchor for that measurement claim in the candidate map.
noDisabilityMeasureAdmission :
  ReportEligible demographics → ⊥
noDisabilityMeasureAdmission ()

-- This module supplies real source-byte identity and relevant anchors,
-- NOT an inhabitant of ExactArtifactAdmission. The remaining receipt
-- dependencies are actual independent reviewer acceptance, source audit
-- admission and proof-bearing membership, not another abstract predicate.


-- Re-run the existing latent-interface acquisition on the actual enriched
-- source-accounting world. No need to invent a new type-recovery owner.
anchoredStatus : Part → Axis → Cube.AccountStatus
anchoredStatus p a = Cube.accountStatus (W.accounting sourceAnchoredWorld E.getenetStudy p a)

module AnchoredParts = Latent.Signature anchoredStatus
module AnchoredAxes = Latent.Signature (λ a p → anchoredStatus p a)
module AnchoredRelation = Latent.TwoRoles anchoredStatus

partCode : Part → List Cube.AccountStatus
partCode = AnchoredParts.encode E.allCandidateAxes

axisCode : Axis → List Cube.AccountStatus
axisCode = AnchoredAxes.encode E.allStudyParts

partSufficient : (a : Axis) → D.ConsumerSufficient partCode (λ p → anchoredStatus p a)
partSufficient a = AnchoredParts.codeSufficient E.allCandidateAxes a (E.axisListed a) Cube.notAssessed

axisSufficient : (p : Part) → D.ConsumerSufficient axisCode (anchoredStatus p)
axisSufficient p = AnchoredAxes.codeSufficient E.allStudyParts p (E.partListed E.getenetStudy p) Cube.notAssessed

jointExact : ∀ p q a b → partCode p ≡ partCode q → axisCode a ≡ axisCode b →
  anchoredStatus p a ≡ anchoredStatus q b
jointExact = AnchoredRelation.joint partCode axisCode partSufficient axisSufficient

-- A genuine readback-driven refinement: theoretical framing and the
-- proposed DASHI recomposition formerly had equal all-unknown signatures.
-- The published framing has now been anchored, the recomposition has not.
oldTheoreticalCollision :
  Latent.partCode E.socialConstructivistTheory ≡ Latent.partCode E.researcherRecomposition
oldTheoreticalCollision = refl

newTheoreticalSplit :
  partCode E.socialConstructivistTheory ≡ partCode E.researcherRecomposition → ⊥
newTheoreticalSplit ()

oldSignatureFailsNewConsumer : D.ConsumerNonDescentWitness Latent.partCode
  (λ p → anchoredStatus p E.pedagogyAndLearning)
oldSignatureFailsNewConsumer = D.consumerNonDescentWitness
  E.socialConstructivistTheory E.researcherRecomposition
  oldTheoreticalCollision (λ ())

-- New grounding still leaves the two wholly unassessed columns unresolved.
stillSameUnknownAxes :
  axisCode E.materialEcologicalBurden ≡ axisCode E.temporalInstitutionalDurability
stillSameUnknownAxes = refl

-- Published versus recomputed arithmetic: printed 65.98%, conventional
-- two-decimal rounding of 584/885 = 65.99%. Table 2 component percentages
-- sum to 99% by independent rounding. Do not silently rewrite the source.
reportedResponseRateHundredthsPercent : Nat
reportedResponseRateHundredthsPercent = 6598

recomputedRoundedResponseRateHundredthsPercent : Nat
recomputedRoundedResponseRateHundredthsPercent = 6599

reportedTableRoundedComponents : Nat
reportedTableRoundedComponents = 23 + 20 + 18 + 16 + 16 + 4 + 2

roundedComponentsAre99 : reportedTableRoundedComponents ≡ 99
roundedComponentsAre99 = refl


-- A finite exact-address write, not a whole-world dependency verdict.
-- Indices are derived local enumeration codes, not participant identities.

partIndex : Part → Nat
partIndex E.originalQuestions = 0
partIndex E.socialConstructivistTheory = 1
partIndex E.eligiblePopulationAndSampling = 2
partIndex E.openResponseInstrument = 3
partIndex E.codingAndThematicMethod = 4
partIndex E.researcherPositionality = 5
partIndex E.autonomyAndFlexibility = 6
partIndex E.accessibleResources = 7
partIndex E.communityAndInteraction = 8
partIndex E.scaffoldingAndGuidance = 9
partIndex E.selfOrganisation = 10
partIndex E.negativeAndOutlierResponses = 11
partIndex E.boundedOriginalInterpretation = 12
partIndex E.unobservedAndExcludedPositions = 13
partIndex E.researcherRecomposition = 14

partFromIndex : Nat → Part
partFromIndex 0 = E.originalQuestions
partFromIndex 1 = E.socialConstructivistTheory
partFromIndex 2 = E.eligiblePopulationAndSampling
partFromIndex 3 = E.openResponseInstrument
partFromIndex 4 = E.codingAndThematicMethod
partFromIndex 5 = E.researcherPositionality
partFromIndex 6 = E.autonomyAndFlexibility
partFromIndex 7 = E.accessibleResources
partFromIndex 8 = E.communityAndInteraction
partFromIndex 9 = E.scaffoldingAndGuidance
partFromIndex 10 = E.selfOrganisation
partFromIndex 11 = E.negativeAndOutlierResponses
partFromIndex 12 = E.boundedOriginalInterpretation
partFromIndex 13 = E.unobservedAndExcludedPositions
partFromIndex 14 = E.researcherRecomposition
partFromIndex _ = E.originalQuestions

partRoundTrip : (p : Part) → partFromIndex (partIndex p) ≡ p
partRoundTrip E.originalQuestions = refl
partRoundTrip E.socialConstructivistTheory = refl
partRoundTrip E.eligiblePopulationAndSampling = refl
partRoundTrip E.openResponseInstrument = refl
partRoundTrip E.codingAndThematicMethod = refl
partRoundTrip E.researcherPositionality = refl
partRoundTrip E.autonomyAndFlexibility = refl
partRoundTrip E.accessibleResources = refl
partRoundTrip E.communityAndInteraction = refl
partRoundTrip E.scaffoldingAndGuidance = refl
partRoundTrip E.selfOrganisation = refl
partRoundTrip E.negativeAndOutlierResponses = refl
partRoundTrip E.boundedOriginalInterpretation = refl
partRoundTrip E.unobservedAndExcludedPositions = refl
partRoundTrip E.researcherRecomposition = refl

partEq : (p q : Part) → Dec (p ≡ q)
partEq p q with NatP._≟_ (partIndex p) (partIndex q)
... | yes eq = yes (trans (sym (partRoundTrip p))
  (trans (cong partFromIndex eq) (partRoundTrip q)))
... | no ne = no (λ eq → ne (cong partIndex eq))

axisIndex : Axis → Nat
axisIndex E.pedagogyAndLearning = 0
axisIndex E.participantVoice = 1
axisIndex E.effectiveDisabilityAccess = 2
axisIndex E.consequentialDecisionAuthority = 3
axisIndex E.materialEcologicalBurden = 4
axisIndex E.temporalInstitutionalDurability = 5
axisIndex E.researcherEpistemicPosition = 6

axisFromIndex : Nat → Axis
axisFromIndex 0 = E.pedagogyAndLearning
axisFromIndex 1 = E.participantVoice
axisFromIndex 2 = E.effectiveDisabilityAccess
axisFromIndex 3 = E.consequentialDecisionAuthority
axisFromIndex 4 = E.materialEcologicalBurden
axisFromIndex 5 = E.temporalInstitutionalDurability
axisFromIndex 6 = E.researcherEpistemicPosition
axisFromIndex _ = E.pedagogyAndLearning

axisRoundTrip : (p : Axis) → axisFromIndex (axisIndex p) ≡ p
axisRoundTrip E.pedagogyAndLearning = refl
axisRoundTrip E.participantVoice = refl
axisRoundTrip E.effectiveDisabilityAccess = refl
axisRoundTrip E.consequentialDecisionAuthority = refl
axisRoundTrip E.materialEcologicalBurden = refl
axisRoundTrip E.temporalInstitutionalDurability = refl
axisRoundTrip E.researcherEpistemicPosition = refl

axisEq : (p q : Axis) → Dec (p ≡ q)
axisEq p q with NatP._≟_ (axisIndex p) (axisIndex q)
... | yes eq = yes (trans (sym (axisRoundTrip p))
  (trans (cong axisFromIndex eq) (axisRoundTrip q)))
... | no ne = no (λ eq → ne (cong axisIndex eq))

replaceAt : (p : Part) (a : Axis) → ExactArtifactAdmission p a →
  W.AccountedStudyWorld scope → (q : Part) (b : Axis) →
  W.PartAxisAccounting scope E.getenetStudy q b
replaceAt p a receipt before q b with partEq q p | axisEq b a
... | yes refl | yes refl = admitExact receipt
... | yes _ | no _ = W.accounting before E.getenetStudy q b
... | no _ | _ = W.accounting before E.getenetStudy q b

replaceWorld : (p : Part) (a : Axis) → ExactArtifactAdmission p a →
  W.AccountedStudyWorld scope → W.AccountedStudyWorld scope
replaceWorld p a receipt before = W.accounted-study-world
  (λ { E.getenetStudy q b → replaceAt p a receipt before q b })

targetInstalled : (p : Part) (a : Axis) (receipt : ExactArtifactAdmission p a)
  (before : W.AccountedStudyWorld scope) →
  W.accounting (replaceWorld p a receipt before) E.getenetStudy p a ≡ admitExact receipt
targetInstalled p a receipt before with partEq p p | axisEq a a
... | yes refl | yes refl = refl
... | yes refl | no ne = ⊥-elim (ne refl)
... | no ne | _ = ⊥-elim (ne refl)

otherPartRetained : (p q : Part) (a b : Axis)
  (receipt : ExactArtifactAdmission p a) (before : W.AccountedStudyWorld scope) →
  (q ≡ p → ⊥) → replaceAt p a receipt before q b ≡ W.accounting before E.getenetStudy q b
otherPartRetained p q a b receipt before different with partEq q p | axisEq b a
... | yes eq | _ = ⊥-elim (different eq)
... | no _ | _ = refl

otherAxisRetained : (p q : Part) (a b : Axis)
  (receipt : ExactArtifactAdmission p a) (before : W.AccountedStudyWorld scope) →
  (b ≡ a → ⊥) → replaceAt p a receipt before q b ≡ W.accounting before E.getenetStudy q b
otherAxisRetained p q a b receipt before different with partEq q p | axisEq b a
... | yes _ | yes eq = ⊥-elim (different eq)
... | yes _ | no _ = refl
... | no _ | _ = refl

-- Physical point-write isolation is weaker than dependency isolation.
-- A governed committed revision must additionally pay the original
-- dependency-closure contract. Fix ownership/Depends before the receipt;
-- actual dependent cells may need revalidation or reopening.
record GovernedReviewCommit
  (Artifact : Set) (Depends : Artifact → Artifact → Set)
  (owner : Part → Axis → Artifact)
  (before : W.AccountedStudyWorld scope) (p : Part) (a : Axis) : Set₂ where
  field
    exactReview : ExactArtifactAdmission p a
    after : W.AccountedStudyWorld scope
    reviewedAtTarget :
      W.accounting after E.getenetStudy p a ≡ admitExact exactReview
    revisionReceipt : Rev.DependencyGovernedResearchWorldRevision
      scope Artifact Depends before after
    changedIsTarget : Rev.changed revisionReceipt ≡ owner p a
    fixedOwner : (q : Part) (b : Axis) →
      Rev.addressOwner revisionReceipt E.getenetStudy q b ≡ owner q b

-- Neither exact source coordinates nor point-update code supplies an
-- independent reviewed receipt or the actual dependency relation.
