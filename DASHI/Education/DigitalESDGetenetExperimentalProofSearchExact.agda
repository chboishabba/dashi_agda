module DASHI.Education.DigitalESDGetenetExperimentalProofSearchExact where

-- Getenet, Seyum; Burke, Katie; Fanshawe, Melissa; Brown, Alice (2026).
-- Supporting online learning in teacher education: student-identified
-- strategies and social constructivist implications. Distance Education.
-- DOI 10.1080/01587919.2026.2669288. Methods pp6-8, Table 2 p9,
-- Discussion p15, Conclusion p18 (printed article page numbers).
-- Existing exact artifact and source-specific relevance owner retained.
-- Johl Brown / DASHI: design profile, backwards acquisition and finite
-- completion discrimination. Neither observed co-coding data nor a new
-- empirical effect is asserted. Source attribution policy applies.

open import DASHI.Core.Prelude
import DASHI.Education.DigitalESDGetenetSourcePartCandidateExact as Source
import DASHI.Education.DigitalESDGetenetArtifactRelevanceExact as Artifact
import DASHI.Education.DigitalESDStudyClaimCeilingExact as Ceiling
import DASHI.Education.IntersectionalPublishedAggregateObstructionExact as Aggregate
import DASHI.Biology.StudentIdentifiedSupportStrategiesBridge as Strategies
import DASHI.Biology.AliceBrownDiagnosisRepairSchedulerBidiExact as Diagnosis
import DASHI.Governance.AliceBrownInstitutionalAgencyChoiceBridgeExact as Agency
import DASHI.Reasoning.EvidenceDesignAdmissibilityExact as Design
import DASHI.Reasoning.PredicateNormalFormEvidenceAuditExact as PNF
import DASHI.Reasoning.ExperimentalAssertionPNFImplicationConeExact as Cone
import DASHI.Reasoning.BlockedImplicationExperimentBackpropExact as Backprop
import DASHI.Reasoning.LogicalPromotionExperimentBackpropExact as Promotion
import DASHI.Education.DigitalESDStudyResultPNFProofSearchExact as ResultSearch
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.AttributedSourceCore as Attr
import DASHI.Core.PredictionEnvelopeExact as Envelope
import DASHI.Core.DiscriminatorSynthesisExact as Discriminator
import DASHI.Core.SequentialConsumerExperimentPlannerExact as Sequential

-- No new design ontology. The source's qualitative open survey does not
-- have an exact design constructor in the existing vocabulary.
profile : Ceiling.StudyClaimProfile
profile = Ceiling.study-claim-profile
  "getenet-burke-fanshawe-brown-2026"
  Source.getenetSource
  "source-anchored candidate qualitative lived-experience and implementation context"
  "DOI 10.1080/01587919.2026.2669288; Methods pp6-8; Table 2 p9; Conclusion p18"
  "Descriptive and interpretive qualitative open-response study using inductive thematic analysis"
  (Ceiling.sourceReportedDesignUnmapped
    "qualitative single-question survey"
    "not an interview, randomized intervention or causal comparison")
  "PSTs in a compulsory third-year mathematics education course at one regional Australian university"
  (Ceiling.explicitlyReportedNat 885 "survey invitation denominator; 12 offerings; not a verified unique-person count")
  (Ceiling.explicitlyReportedNat 584 "responses analysed; 45 assigned two themes; Table 2")
  "No assigned treatment comparator in this study"
  "No intervention-effect comparator; positive and negative themes are not causal treatment arms"
  "Single open helpful-idea prompt; descriptive and interpretive coding; source-reported reflexive procedures"
  "301 invitation-minus-response units; no missing experience imputed; cohort-specific demographics not collected"
  "No causal confounding adjustment established"
  "Published descriptions of teaching practice; no independent intervention-fidelity estimate"
  "629 thematic assignments across 584 responses; descriptive counts, not independent outcome tests"
  (Ceiling.reported-surface Ceiling.notReported "No causal or population effect estimate" "Methods and Results" "Theme frequencies are not effect sizes")
  (Ceiling.reported-surface Ceiling.notReported "No inferential interval used for the qualitative claim" "Methods and Results" "Do not invent precision or rank qualitative depth by absent CI")
  "Course offerings 2019-2024; not within-person follow-up"
  "Context-bounded reported experiences; wider applicability requires separate transport evidence"
  (Ceiling.reportedEpistemicRole Design.respondent "Survey respondents; no governing decision role established")
  Ceiling.livedExperienceClaim
  "Supports sampled respondent accounts of helpful strategies and contrasting challenges, plus context-bound interpretive implications"
  "Single positive-framed question; self-report recall; demographics not collected; no exhaustive coverage or causal identification"

-- Reuse the exact already-existing two-completion collision. This is a
-- candidate public aggregate query, not a request for individual records.
compatible : Envelope.Compatible Aggregate.Report Aggregate.Completion
compatible report state = Aggregate.observe state ≡ report

jointCount : Aggregate.Completion → Nat
jointCount = Aggregate.jointResourceCommunityCount

aggregateNotPointIdentified :
  Envelope.PointIdentifiable compatible jointCount Aggregate.publishedTable → ⊥
aggregateNotPointIdentified identified =
  Aggregate.differentJoint
    (identified Aggregate.disjoint Aggregate.overlap Aggregate.leftMatches Aggregate.rightMatches)

-- Cost is a caller-supplied planning parameter, not a measured cost.
jointCountBundle : Nat → Discriminator.ExperimentBundle Aggregate.Completion
jointCountBundle cost = Discriminator.experimentBundle Nat jointCount cost
  "Request only exact aggregate resource/interaction double-code count from authorized custodian"
  "Same Table 2 coding revision, denominator and pair identity; disclosure review required"

bundleCloses : (cost : Nat) →
  Discriminator.ProspectivelyClosesConsumer compatible jointCount (jointCountBundle cost)
bundleCloses cost evidence witness witnessCompatible left right l r =
  trans (proj₂ l) (sym (proj₂ r))

oneQueryPlan : (cost : Nat) →
  Sequential.SequentialConsumerPlan jointCount (compatible Aggregate.publishedTable)
oneQueryPlan cost = Sequential.oneShotConsumerClosingPlan compatible jointCount
  Aggregate.publishedTable (jointCountBundle cost) (bundleCloses cost)

-- The count query closes this consumer in ANY carrier on which the count
-- is defined. It does not identify the complete state or authorize release.
module ExactCountClosure {Hidden Evidence : Set}
  (fits : Envelope.Compatible Evidence Hidden)
  (count : Hidden → Nat) where

  bundle : Nat → Discriminator.ExperimentBundle Hidden
  bundle cost = Discriminator.experimentBundle Nat count cost
    "Exact named aggregate count" "Independent provenance and authorization remain necessary"

  closes : (cost : Nat) → Discriminator.ProspectivelyClosesConsumer fits count (bundle cost)
  closes cost evidence witness h left right l r = trans (proj₂ l) (sym (proj₂ r))

  plan : (evidence : Evidence) (cost : Nat) →
    Sequential.SequentialConsumerPlan count (fits evidence)
  plan evidence cost = Sequential.oneShotConsumerClosingPlan fits count evidence (bundle cost) (closes cost)

-- Existing blocked-implication cone: the desired joint descriptive claim
-- is not an established finding. A precise missing design slot is paid
-- by a same-revision co-coding aggregate, not another marginal or survey.
jointAssertion : PNF.PredicateNormalAssertion
jointAssertion = PNF.predicateNormalAssertion
  "getenet-resource-community-joint-count-request"
  "Determine the number of responses coded in both the resource and interaction themes."
  PNF.studyPopulationQ PNF.descriptiveF
  (PNF.assertionScope "584 analysed PST responses" "original course offerings"
    "original thematic coding" "none; descriptive joint count" "resource and interaction co-coding" "2019-2024 offerings")
  (PNF.predicateAtom "resource-and-interaction" PNF.outcomePredicate
    "response × resource-theme × interaction-theme"
    "One response assigned both named themes" ∷ [])
  "Original Table 2 and double-coding statement; exact joint count not reported there"

jointNode : Cone.ImplicationNode
jointNode = Cone.implicationNode "joint-count" jointAssertion "Exact descriptive co-coding consumer"

jointEdge : Cone.ImplicationEdge
jointEdge = Cone.implicationEdge "published-marginals" "joint-count"
  Cone.derivesBoundedContrast Cone.blockedEdge
  "Existing Aggregate.publishedTableCollision; same margins, different joint count"
  "Actual pair count is not identified by the published table"

jointTarget : Backprop.BlockedImplicationTarget
jointTarget = Backprop.blockedImplicationTarget jointNode jointEdge
  "jointEdge targets jointNode" refl
  "Consumer-specific acquisition; not a new causal or authority claim"

jointRequirement : Backprop.MissingDesignRequirement jointTarget
jointRequirement = Backprop.missingDesignRequirement
  (PNF.assertionObligation "getenet-resource-community-joint-count-request"
    PNF.predicateContentObligation "Exact pair intersection on original coded responses")
  Cone.endpointMeasurementSlot
  "Aggregate completion collision and source-revision anchor"
  "Authorized exact aggregate count, original coding categories, denominator and revision; no individual records required"
  "Coding identity, suppressed or unavailable cells, disclosure and audit constraints"
  "Same-source verified count point-identifies this one consumer; re-audit before promotion"

-- Different residual: a survey/assessment context does not establish
-- authority. Reuse the existing Alice diagnosis and governance boundaries.
authorityBoundary = Agency.canonicalAliceInstitutionalChoiceBoundary


-- A full pair-count consumer differs from the targeted single count.
-- The total 45 provides one conservation equation. This arithmetic
-- lemma recovers a last unknown coordinate given the other sum.
cancelPrefix : (prefix x y : Nat) → prefix + x ≡ prefix + y → x ≡ y
cancelPrefix zero x y eq = eq
cancelPrefix (suc prefix) x y eq = cancelPrefix prefix x y (cong predecessor eq)
  where
  predecessor : Nat → Nat
  predecessor zero = zero
  predecessor (suc n) = n

module LastCount {Hidden : Set}
  (knownSum missingCount : Hidden → Nat)
  (total : Nat)
  (conservation : (x : Hidden) → knownSum x + missingCount x ≡ total) where

  knownSumDeterminesLast : D.ConsumerSufficient knownSum missingCount
  knownSumDeterminesLast x y equal =
    cancelPrefix (knownSum x) (missingCount x) (missingCount y)
      (trans (conservation x)
        (trans (sym (conservation y))
          (cong (λ s → s + missingCount y) (sym equal))))

-- Conditional panel obstruction: a transfer between two unqueried pair
-- coordinates preserves the reported table and all queried coordinates
-- but changes the declared pair consumer. The application provides its
-- actual compatible completion pair, not an assumed arbitrary product.
module OmittedPair {Hidden Panel : Set}
  (observePanel : Hidden → Panel)
  (pairCount : Hidden → Nat)
  (x y : Hidden)
  (samePanel : observePanel x ≡ observePanel y)
  (differentPair : pairCount x ≡ pairCount y → ⊥) where

  collision : D.ConsumerNonDescentWitness observePanel pairCount
  collision = D.consumerNonDescentWitness x y samePanel differentPair

  incomplete : D.ConsumerSufficient observePanel pairCount → ⊥
  incomplete = D.nonDescentWitnessBlocksSufficiency collision

-- Exact finite source-table construction checked by the Python oracle:
-- 7 categories -> 21 unordered distinct pairs. Under the reported
-- one-or-two-distinct-codes interpretation, 45 double-coded responses,
-- 539 single-coded responses. Base: 2 on all pairs plus 3 on A-B;
-- endpoint incidences 15,15,12,12,12,12,12, within all seven marginals.
-- For any two different pair coordinates add 1 to one, subtract 1
-- from the other; reconstruct singleton counts from the marginals.
-- All 210 such unordered perturbations are feasible. At this base
-- table every direct-count panel missing two pairs is insufficient.
-- The last coordinate follows from the known total, so 20 is exact
-- worst-case query count for deterministic exact direct-coordinate
-- queries, NOT for arbitrary encodings, weighted queries or cost.
-- Full finite certificate remains executable Python, not a kernel proof.


-- Actual citation re-entry calibration; new source readings, not independent
-- human review or SourceAuditAdmission. All offsets below are page-local
-- Unicode scalar ranges in the retained PDF's PyMuPDF page.get_text output.
-- The canonical UTF-8 text carrier is a distinct derived manifestation.
eadySource : Attr.AttributedSource
eadySource = Attr.mkDOISource
  "Michelle J. Eady; Corinne A. Green; Holly Capocchiano"
  "Shifting the Delivery but Keeping the Focus: A Reflection on Ensuring Quality Teacher Preparation during a Pandemic"
  "Education Sciences 11(8), 401" "2021" "10.3390/educsci11080401"
  "https://doi.org/10.3390/educsci11080401" Attr.academicArticleSource
  "Getenet et al. citation uses; abstract, sections 2, 4, 6, 7; author reflection and feedback, not population-wide causal proof"
  Attr.publicAttribution

pelliccioneSource : Attr.AttributedSource
pelliccioneSource = Attr.mkDOISource
  "Lina Pelliccione; Valerie Morey; Rebecca Walker; Chad Morrison"
  "An evidence-based case for quality online initial teacher education"
  "Australasian Journal of Educational Technology 35(6), 64-79" "2019"
  "10.14742/ajet.5513" "https://doi.org/10.14742/ajet.5513"
  Attr.academicArticleSource
  "Publisher abstract reviewed; cohort demographics and achievement, full-method extraction still open"
  Attr.publicAttribution

eadyAnalyticsSource : Attr.AttributedSource
eadyAnalyticsSource = Attr.mkDOISource
  "Michelle J. Eady; Corinne A. Green; David Fulcher; Tim Boniface"
  "Using learning analytics to redesign core pedagogy subjects: a case in point"
  "Journal of Further and Higher Education 46(2), 246-257"
  "2021 online / 2022 issue" "10.1080/0309877X.2021.1905156"
  "https://doi.org/10.1080/0309877X.2021.1905156" Attr.academicArticleSource
  "Reference 17 in Eady et al. 2021 sections 4 and 6; abstract/identity only, related project, not assumed independent"
  Attr.publicAttribution

eadyDesign : Design.StudyDesignReceipt
eadyDesign = Design.studyDesignReceipt
  "Eady-Green-Capocchiano-2021-reflection" Design.practitionerSynthesis
  "One second-year ITE core subject at UOW; regular anonymous evaluation; 14 volunteer interviews from distinct 2020 project"
  "Course adaptation across cohorts, not randomized allocation"
  "Previous and revised delivery modes described; no controlled comparator estimate extracted"
  "Student feedback, course design, reported learning experiences; staff confidence discussed in abstract"
  "No complete participant-flow or nonresponse audit performed"
  "No controlled adjustment established"
  "Reported work-integrated learning tasks and online module changes"
  "No multiplicity audit performed"
  "Qualitative reported feedback; not a single causal effect estimate"
  "Uncertainty remains contextual; no fabricated confidence interval"
  "One subject and pandemic-related context; wider claims require additional sources"
  Design.respondent Design.validityUnassessed Design.validityUnassessed
  "DOI 10.3390/educsci11080401, abstract, sections 3-6, 6.2-6.3"

eadyEvidence : Design.EvidenceReceipt
eadyEvidence = Design.evidenceReceipt
  "eady-2021-source-reentry-preliminary" eadyDesign
  (Attr.canonicalURL eadySource)
  "Discussion of challenges and adaptations; anonymous evaluations and fourteen volunteer interviews; both positive and negative feedback; not a survey of teacher educator competence."
  "Public PDF text inspected; screenshot of target feedback pages unavailable"
  "Getenet occurrence -> exact bibliography entry PDF p22 chars 254-495 -> Eady source -> methods/results -> reference 17"
  "DASHI preliminary source-specific coding, not independent reviewer"
  "Keep actual scope, outcome, time and source lineage; raw analysis not reproduced."

pelliccioneDesign : Design.StudyDesignReceipt
pelliccioneDesign = Design.studyDesignReceipt
  "Pelliccione-Morey-Walker-Morrison-2019-abstract" Design.observationalQuantitative
  "2008 graduate teachers in fully online ITE cohorts 2012-2018 at one Australian university"
  "No randomized assignment established by abstract"
  "No controlled comparative design established by abstract"
  "Reported demographic and academic achievement data"
  "Graduate cohort selection; attrition/retention details not extracted"
  "No confounding adjustment established by abstract"
  "Not independently audited"
  "Not extracted"
  "No effect estimate extracted from abstract"
  "Uncertainty not extracted"
  "Represented graduate cohorts, not all online learners"
  Design.measuredSubject Design.validityUnassessed Design.validityUnassessed
  "DOI 10.14742/ajet.5513, publisher abstract only"

pelliccioneEvidence : Design.EvidenceReceipt
pelliccioneEvidence = Design.evidenceReceipt
  "pelliccione-2019-abstract-reentry-preliminary" pelliccioneDesign
  (Attr.canonicalURL pelliccioneSource)
  "Graduate cohort demographic/achievement evidence; access barriers and digital equity discussed"
  "Publisher abstract and bibliographic identity inspected"
  "Getenet three occurrences -> bibliography entry PDF p22 chars 4050-4281 -> publisher abstract"
  "DASHI preliminary source-specific coding, not independent reviewer"
  "Retention, access to digital resources, institutional support and causal claims need full methods/results, not abstract substitution."

-- One occurrence, one declared audit question. A compound claim may have
-- other citations; these are individual conditional findings, not verdicts
-- on the whole assertion or authors. All are candidate audit records.
eadyUse : String → PNF.ObligationKind → String → Design.AdmissibilityFinding → String → Design.EvidenceForObligation
eadyUse key kind question code reason =
  Design.evidenceForObligation eadyEvidence (PNF.assertionObligation key kind question) code reason

pelliccioneUse : String → PNF.ObligationKind → String → Design.AdmissibilityFinding → String → Design.EvidenceForObligation
pelliccioneUse key kind question code reason =
  Design.evidenceForObligation pelliccioneEvidence (PNF.assertionObligation key kind question) code reason

actualCitationFindings : List Design.EvidenceForObligation
actualCitationFindings =
  eadyUse "getenet-pdf3:793-811" PNF.outcomeObligation
    "What supports concern over practice-based professional development online?"
    Design.partiallyAdmissible
    "Pandemic disruption and adaptation support bounded concern; professional identity and interpersonal skill outcomes are not identified by this source alone; co-citation Nazari remains distinct."
  ∷ eadyUse "getenet-pdf4:913-931" PNF.contextScopeObligation
    "What supports concern about theory-practice integration?"
    Design.partiallyAdmissible
    "Loss of classroom placement in COVID context is directly relevant; positive adapted WIL feedback also retained; broader online ITE scope not established."
  ∷ eadyUse "getenet-pdf4:1407-1425" PNF.populationScopeObligation
    "What supports lack of teacher educator confidence and competence?"
    Design.partiallyAdmissible
    "Abstract reports underprepared academics and confidence during abrupt transition; this course reflection does not independently measure prevalence or competence."
  ∷ eadyUse "getenet-pdf16:1461-1478" PNF.outcomeObligation
    "What supports teacher educators reporting diminished online learner engagement?"
    Design.unresolvedFinding
    "Source reports lecture attendance decline and positive online module feedback; exact online engagement-decline proposition requires further targeted review, not negative promotion."
  ∷ eadyUse "getenet-pdf17:1195-1212" PNF.predicateContentObligation
    "What supports confidence, competence and institutional support together?"
    Design.partiallyAdmissible
    "Confidence in sudden transition addressed; joint competence and institutional support claim needs distinct source obligations."
  ∷ pelliccioneUse "getenet-pdf3:273-298" PNF.populationScopeObligation
    "What supports flexibility and access for students facing barriers?"
    Design.partiallyAdmissible
    "Abstract supports represented graduate cohorts and access-barrier context; cannot infer causal access for everyone excluded before online provision."
  ∷ pelliccioneUse "getenet-pdf4:492-517" PNF.outcomeObligation
    "What supports variable retention and uneven access to digital resources?"
    Design.unresolvedFinding
    "Abstract does not resolve these exact outcomes; acquire full paper, keep Seery co-citation distinct."
  ∷ pelliccioneUse "getenet-pdf17:1862-1887" PNF.contextScopeObligation
    "What supports wider concerns about technology equity and institutional support?"
    Design.partiallyAdmissible
    "Digital equity and traditional access barriers are discussed; precise institutional support and technology-resource measures need full-text review."
  ∷ []
