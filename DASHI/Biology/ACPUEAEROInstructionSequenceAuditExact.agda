module DASHI.Biology.ACPUEAEROInstructionSequenceAuditExact where

-- Johl Brown / DASHI. Public-source, assistant-assisted claim audit,
-- not ACPUE's row coding, independent human dual coding or raw-data replay.
-- Reuse #650 PNF and experimental-design owners. No new generic calculus.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Nat using (Nat)
open import Data.Empty using (⊥)
import DASHI.Reasoning.PredicateNormalFormEvidenceAuditExact as PNF
import DASHI.Reasoning.EvidenceDesignAdmissibilityExact as D
import DASHI.Reasoning.ClaimAuditManifestExact as M
import DASHI.Biology.ACPUEAEROClaimAuditProtocolExact as Protocol
import DASHI.Biology.ACPUEAEROClaimAuditTrancheExact as Prior
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent

-- 2023 report p.23: explicit instruction and problem solving order.
-- The normalized text is a paraphrase, not an exact ACPUE sentence key.
sequenceClaim : PNF.PredicateNormalAssertion
sequenceClaim = PNF.predicateNormalAssertion
  "DASHI-AERO-HSLB-P23-SEQUENCE"
  "Independent problem solving and structured inquiry are generally best placed after initial knowledge acquisition."
  PNF.boundedUniversalQ PNF.comparativeF
  (PNF.assertionScope "school learners encountering new material"
    "school instruction" "instruction followed by inquiry/problem solving"
    "inquiry/problem solving before instruction"
    "learning effectiveness including application and transfer" "instruction sequence")
  (PNF.predicateAtom "best-order" PNF.comparatorPredicate
    "sequence × outcome × prior knowledge"
    "later inquiry is more effective than introductory inquiry" ∷ [])
  "AERO September 2023 How students learn best p.23; nearby citations Kalyuga 2007, Kirschner et al. 2006, Martin & Evans 2018, Brown et al. 1989, Kirschner & Hendrick 2020. https://www.edresearch.edu.au/sites/default/files/2023-09/how-students-learn-best-aa_0.pdf"

sequenceObligation : PNF.AssertionObligation
sequenceObligation = PNF.assertionObligation
  (PNF.assertionKey sequenceClaim) PNF.comparatorObligation
  "Compare order of both components, not presence versus absence of instruction; retain task and outcomes."

martinDesign : D.StudyDesignReceipt
martinDesign = D.studyDesignReceipt
  "Martin-Evans-2018-LRIS" D.observationalQuantitative
  "393 secondary students, 40 classrooms; student ratings"
  "observed classroom survey, not randomized allocation of order"
  "factor structure and multilevel instrument validity, not instruction-order treatment arms"
  "confirmatory factor analysis of LRIS"
  "full participant flow not recovered in this pass"
  "no randomized order contrast"
  "student report of practices, not manipulated fidelity"
  "first-order and higher-order factor structures"
  "instrument validity, not causal sequence effect"
  "full estimates not extracted"
  "sampled secondary classrooms"
  D.respondent D.validityUnassessed D.validityUnassessed
  "Martin & Evans 2018 Teaching and Teacher Education 73:203-214 DOI 10.1016/j.tate.2018.03.018; publisher abstract and authors' AARE conference summary."

martinEvidence : D.EvidenceReceipt
martinEvidence = D.evidenceReceipt
  "Martin-Evans-LRIS-abstract"
  martinDesign
  "https://doi.org/10.1016/j.tate.2018.03.018"
  "Authors report support for the validity of the LRIS framework/instrument."
  "Publisher abstract and authors' conference summary; complete paper not recovered"
  "AERO p.23 -> cited LRIS framework study"
  "DASHI preliminary audit"
  "Instrument validation supports studying the construct; no randomized comparison of instructional sequences in this study."

martinCannotPayOptimalSequence : D.EvidenceForObligation
martinCannotPayOptimalSequence = D.evidenceForObligation
  martinEvidence sequenceObligation D.designMismatch
  "The cited study's reported factor validation is not a head-to-head experimental identification of optimal order; its relevance to the guided-inquiry framework is retained."

-- Independent counterevidence, not presented as a citation by AERO.
-- Kapur 2014 Cognitive Science 38:1008-1022 DOI 10.1111/cogs.12107.
-- Study 1 pp.1010-1013, Table 1; exact scaled reported means, not raw data.
record ReportedMeans100 : Set where
  constructor means100
  field
    procedural conceptual transfer : Nat

problemFirstMeans : ReportedMeans100
problemFirstMeans = means100 924 633 537

instructionFirstMeans : ReportedMeans100
instructionFirstMeans = means100 947 384 311

kapurDesign : D.StudyDesignReceipt
kapurDesign = D.studyDesignReceipt
  "Kapur-2014-study1" D.randomisedControlledTrial
  "75 grade-nine students, ages 14-15, private school in India's capital region; new standard deviation concept"
  "random assignment PF 37 DI 38"
  "problem solving then instruction versus instruction then problem solving"
  "immediate 40-minute posttest, separate procedural/conceptual/transfer scores, reported alpha .84"
  "full raw participant-flow audit not executed"
  "pretest and math ability recorded; adjusted and sensitivity analyses reported"
  "same teacher, materials, time on task and number of problems; both arms receive instruction"
  "MANCOVA then univariate ANCOVAs; no independent multiplicity audit"
  "conceptual d=2.00, transfer d=1.52; procedural p=.896; authors' estimates"
  "conceptual and transfer p<.001; equivalence of procedural scores not established"
  "one school and topic, immediate outcomes, no universal transport or longitudinal result"
  D.measuredSubject D.validityUnassessed D.validityUnassessed
  "https://doi.org/10.1111/cogs.12107 pp.1010-1013 Table 1"

kapurEvidence : D.EvidenceReceipt
kapurEvidence = D.evidenceReceipt
  "Kapur-2014-study1-table1" kapurDesign
  "https://www.cse.iitk.ac.in/users/se367/14/Readings/papers/kapur-14_productive-failure-in-learning-math.pdf"
  "The author reports larger conceptual and transfer posttest scores in PF; procedure scores did not differ significantly."
  "Source full text pp.1010-1013, visual Table 1 check"
  "Independent comparison to AERO p.23, not an asserted AERO citation"
  "DASHI preliminary audit; original research Manu Kapur"
  "One study contrast; both treatments include expert instruction; immediate posttest; no raw-data reanalysis."

sequenceChallenge : D.EvidenceForObligation
sequenceChallenge = D.evidenceForObligation
  kapurEvidence sequenceObligation D.scopeOverreach
  "The broad sequencing recommendation cannot be promoted as invariant across outcomes and tasks. A bounded interpretation remains plausible; this is not negation of all explicit teaching."

sequenceOpposition : D.EvidenceOpposition
sequenceOpposition = D.scopeQualifiedDisagreement

-- Later AERO method disclosure cites only the first contrast when discussing
-- Alfieri at p.12. Recover the second contrast from the same original paper.
-- 2011 J Educ Psychol 103:1-18 DOI 10.1037/a0021017.
alfieriDesign : D.StudyDesignReceipt
alfieriDesign = D.studyDesignReceipt
  "Alfieri-2011-two-meta-analyses" D.metaAnalysis
  "164 studies; 580 comparisons unassisted, 360 enhanced"
  "varies by source study"
  "unassisted discovery vs explicit; enhanced discovery vs mixed comparison methods"
  "varied educational measures; distinct contrasts"
  "primary flow not independently audited"
  "random-effects synthesis, moderators"
  "heterogeneous interventions and comparators"
  "two analyses, multiple domains and comparisons"
  "unassisted minus explicit d=-.38; enhanced minus mixed d=.30"
  "95% CI [-.44,-.31] and [.23,.36] respectively, comparison-level estimates"
  "represented tasks and populations, not all classroom methods"
  D.measuredSubject D.validityUnassessed D.validityUnassessed
  "https://doi.org/10.1037/a0021017 abstract and comparison definitions"

alfieriEvidence : D.EvidenceReceipt
alfieriEvidence = D.evidenceReceipt
  "Alfieri-2011-both-contrasts" alfieriDesign
  "https://www.fisme.science.uu.nl/publicaties/literatuur/2011_alfieri_discovery_learning.pdf"
  "Unassisted discovery disadvantaged relative to explicit; enhanced discovery favored over a mixed comparator set."
  "Original paper abstract visually checked and comparison definitions"
  "AERO 2024 context review pp.11-12 -> Alfieri 2011; later method disclosure for earlier Gonsalkorale context claim"
  "DASHI preliminary audit"
  "Enhanced estimate is not an estimate against explicit teaching alone. No primary-data meta-analysis replay."

alfieriComparatorObligation : PNF.AssertionObligation
alfieriComparatorObligation = PNF.assertionObligation
  (PNF.assertionKey Prior.claim001Assertion) PNF.comparatorObligation
  "Does favorable comparison to unassisted discovery establish superiority to assisted discovery, instruction-plus-inquiry and alternative sequences?"

alfieriComparatorAudit : D.EvidenceForObligation
alfieriComparatorAudit = D.evidenceForObligation
  alfieriEvidence alfieriComparatorObligation D.scopeOverreach
  "Different comparator sets; preserve positive contrast, cannot silently substitute a stronger comparator."

-- P7 comparative outcome scope. Preserve AERO's declared public purposes
-- rather than silently replacing them by immediate subject achievement.
broaderGoalsObligation : PNF.AssertionObligation
broaderGoalsObligation = PNF.assertionObligation
  "DASHI-AERO-HSLB-P7-GOALS" PNF.outcomeObligation
  "Does comparative evidence cover creativity, lifelong learning and active citizenship, in addition to curriculum attainment?"

broaderGoalsAudit : D.EvidenceForObligation
broaderGoalsAudit = D.evidenceForObligation
  kapurEvidence broaderGoalsObligation D.designMismatch
  "Even a randomized comparison measuring math procedure, concept and immediate transfer does not measure the whole Mparntwe outcome vector. This independent experiment illustrates the design debt, not proof of absence of other evidence."

-- Existing admission gate blocks promotion of these specific audit findings;
-- it does not by itself establish the factual findings.
martinOrderGate :
  D.AdmissibleForPromotion (D.finding martinCannotPayOptimalSequence) → ⊥
martinOrderGate = D.designMismatchNotPromotionAdmissible

alfieriComparatorGate :
  D.AdmissibleForPromotion (D.finding alfieriComparatorAudit) → ⊥
alfieriComparatorGate = D.scopeOverreachNotPromotionAdmissible

sourceSpecificAudits : List D.EvidenceForObligation
sourceSpecificAudits =
  martinCannotPayOptimalSequence ∷ sequenceChallenge ∷
  alfieriComparatorAudit ∷ broaderGoalsAudit ∷ []

-- This is an addition to the existing purposive audit, not four completed
-- ACPUE claim rows. ACPUE interactive row codes remain unavailable.
acpueRowCode : Protocol.ACPUESourceCode
acpueRowCode = Protocol.acpueCodeNotYetRecovered


------------------------------------------------------------------------
-- 2026-12-13 source-specific follow-up, Johl Brown / DASHI.
-- Tanmay Sinha and Manu Kapur (2021), When Problem Solving Followed by
-- Instruction Works: Evidence for Productive Failure, Review of
-- Educational Research 91(5), 761–798. DOI 10.3102/00346543211019105.
-- Publisher abstract and RQ1 indexed results verified; not raw reanalysis.
-- 53 studies, 166 comparisons; 81 experimental and 85 quasi-experimental
-- comparisons, not 166 independently randomized trials.
-- AERO 2023 p23 visually rechecked: prior knowledge qualification retained;
-- Martin & Evans is attached to preceding guided-inquiry clause, not
-- directly to the subsequent most-effective order sentence.
------------------------------------------------------------------------

sinhaKapurDesign : D.StudyDesignReceipt
sinhaKapurDesign = D.studyDesignReceipt
  "Sinha-Kapur-2021-PSI-IPS" D.metaAnalysis
  "53 studies, 166 comparisons; 51 comparisons assessing procedural knowledge"
  "81 experimental and 85 quasi-experimental comparisons, per authors"
  "problem solving then instruction versus instruction then problem solving"
  "conceptual knowledge and transfer versus separately analysed procedural knowledge"
  "primary participant flow not independently extracted"
  "mixed allocation designs; no independent causal risk-of-bias audit"
  "design features vary; productive failure fidelity considered by authors"
  "multiple endpoints and moderators; independent analysis not reproduced"
  "conceptual/transfer g=0.36; procedure g=-0.03"
  "95% CI [0.20,0.51] and [-0.20,0.15], respectively; procedure p=.7384"
  "represented studies; not all subjects, learners, outcomes or implementation designs"
  D.measuredSubject D.validityUnassessed D.validityUnassessed
  "https://doi.org/10.3102/00346543211019105; abstract and RQ1 results"

sinhaKapurEvidence : D.EvidenceReceipt
sinhaKapurEvidence = D.evidenceReceipt
  "Sinha-Kapur-2021-outcome-indexed"
  sinhaKapurDesign
  "Tanmay Sinha and Manu Kapur, Review of Educational Research 2021"
  "Reported conceptual and transfer synthesis favours PS-I; procedural estimate is uncertain around zero."
  "Publisher indexed abstract and results checked, not full supplementary extraction"
  "Independent challenge to AERO p23; not attributed as an AERO citation"
  "DASHI preliminary source comparison, original results attributed to authors"
  "Neither a universal ordering theorem nor a direct interaction test between outcomes; procedural nonsignificance is not equivalence."

sinhaSequenceAudit : D.EvidenceForObligation
sinhaSequenceAudit = D.evidenceForObligation
  sinhaKapurEvidence sequenceObligation D.scopeOverreach
  "Direct order comparisons challenge broad outcome-invariant superiority. Compare prior knowledge, support, task and outcome before transport; no logical negation of all instruction-first practice."

sinhaProcedureOpposition : D.EvidenceOpposition
sinhaProcedureOpposition = D.nullEvidence

-- Exact representation of the REPORTED interval classification, not
-- truth of a causal claim. An outcome-erasing projection cannot recover it.
data OutcomeEndpoint : Set where
  conceptualTransfer proceduralKnowledge : OutcomeEndpoint

data ReportedIntervalReading : Set where
  strictlyPositiveInterval includesZeroInterval : ReportedIntervalReading

intervalReading : OutcomeEndpoint → ReportedIntervalReading
intervalReading conceptualTransfer = strictlyPositiveInterval
intervalReading proceduralKnowledge = includesZeroInterval

outcomeErased : OutcomeEndpoint → Nat
outcomeErased _ = 0

outcomeErasureCollision : Descent.ConsumerNonDescentWitness outcomeErased intervalReading
outcomeErasureCollision = Descent.consumerNonDescentWitness
  conceptualTransfer proceduralKnowledge refl (λ ())

outcomeErasureInsufficient :
  Descent.ConsumerSufficient outcomeErased intervalReading → ⊥
outcomeErasureInsufficient = Descent.nonDescentWitnessBlocksSufficiency outcomeErasureCollision
