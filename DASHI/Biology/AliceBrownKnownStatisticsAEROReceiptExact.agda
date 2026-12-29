module DASHI.Biology.AliceBrownKnownStatisticsAEROReceiptExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownCorpusStatisticsReceiptExact as Known
import DASHI.Education.DigitalESDStudyClaimCeilingExact as Ceiling
import DASHI.Reasoning.EvidenceDesignAdmissibilityExact as Design
import DASHI.Reasoning.PredicateNormalFormEvidenceAuditExact as PNF

------------------------------------------------------------------------
-- The seven values are source-specific AERO receipts, not a seven-paper
-- universe.  The receipt class records what each number can support.
------------------------------------------------------------------------

data AEROReceiptClass : Set where
  qualitativeSampleReceipt : AEROReceiptClass
  descriptiveResponseReceipt : AEROReceiptClass
  professionalReachReceipt : AEROReceiptClass
  modelPerformanceReceipt : AEROReceiptClass
  contextualStructureReceipt : AEROReceiptClass

record KnownAEROReceipt : Set₁ where
  constructor known-aero-receipt
  field
    statistic : Known.KnownStatistic
    receiptClass : AEROReceiptClass
    claimCeilingBoundary : Ceiling.StudyClaimCeilingBoundary
    designBoundary : Design.EvidenceDesignBoundary
    predicateNormalFormBoundary : PNF.PredicateNormalFormBoundary
    admissibleUse : String
    prohibitedUse : String

onlineSupport584AERO : KnownAEROReceipt
onlineSupport584AERO =
  known-aero-receipt
    Known.onlineSupport584
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Descriptive response denominator for the source-reported five support themes."
    "Not an intervention effect, population prevalence estimate, or causal transport receipt."

parentalFear24AERO : KnownAEROReceipt
parentalFear24AERO =
  known-aero-receipt
    Known.parentalFear24
    qualitativeSampleReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Situated qualitative parent-interview sample for context-bounded interpretation."
    "Not prevalence, a universal fear model, child voice, or causal population estimate."

advocacyAllyship10AERO : KnownAEROReceipt
advocacyAllyship10AERO =
  known-aero-receipt
    Known.advocacyAllyship10
    qualitativeSampleReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Situated qualitative parent-interview sample supporting the source's conceptual distinction."
    "Not prevalence, universal parent experience, or a substitute for child testimony."

healthyKidsAttendance538AERO : KnownAEROReceipt
healthyKidsAttendance538AERO =
  known-aero-receipt
    Known.healthyKidsAttendance538
    professionalReachReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Professional-development audience reach."
    "Not a research sample, changed-practice estimate, learning effect, or causal implementation result."

aiFeedbackTraining383AERO : KnownAEROReceipt
aiFeedbackTraining383AERO =
  known-aero-receipt
    Known.aiFeedbackTraining383
    modelPerformanceReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Model-training record count for the reported AJET classifier."
    "Not participant enrolment, an educational outcome, or population transport."

aiFeedbackEvaluation311AERO : KnownAEROReceipt
aiFeedbackEvaluation311AERO =
  known-aero-receipt
    Known.aiFeedbackEvaluation311
    modelPerformanceReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Model-evaluation record count for the reported AJET classifier."
    "Not an independent participant sample, causal comparison, or learning effect."

aiFeedbackAccuracy76AERO : KnownAEROReceipt
aiFeedbackAccuracy76AERO =
  known-aero-receipt
    Known.aiFeedbackAccuracy76
    modelPerformanceReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Reported overall classification accuracy."
    "Not accuracy of student-meaning interpretation, pedagogical effectiveness, or universal AI performance."

nudgeEffectivenessNoNudge109AERO : KnownAEROReceipt
nudgeEffectivenessNoNudge109AERO =
  known-aero-receipt
    Known.nudgeEffectivenessNoNudge109
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Reported non-nudged course-iteration comparison count."
    "Not a randomized control-group estimate or universal nudge effect."

nudgeEffectivenessNudged116AERO : KnownAEROReceipt
nudgeEffectivenessNudged116AERO =
  known-aero-receipt
    Known.nudgeEffectivenessNudged116
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Reported nudged course-iteration comparison count."
    "Not a randomized control-group estimate or universal nudge effect."

studentPerceptionsSurvey611AERO : KnownAEROReceipt
studentPerceptionsSurvey611AERO =
  known-aero-receipt
    Known.studentPerceptionsSurvey611
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Mixed-methods survey participant count across the reported courses and semesters."
    "Not a representative population estimate or proof that reported preferences cause engagement."

studentPerceptionsInterviews17AERO : KnownAEROReceipt
studentPerceptionsInterviews17AERO =
  known-aero-receipt
    Known.studentPerceptionsInterviews17
    qualitativeSampleReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Situated student-interview sample."
    "Not interchangeable with the survey count or a population prevalence estimate."

engagementFatigueStudents18AERO : KnownAEROReceipt
engagementFatigueStudents18AERO =
  known-aero-receipt
    Known.engagementFatigueStudents18
    qualitativeSampleReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Situated student-interview sample for concept development."
    "Not prevalence or a general causal fatigue estimate."

engagementFatigueEducators10AERO : KnownAEROReceipt
engagementFatigueEducators10AERO =
  known-aero-receipt
    Known.engagementFatigueEducators10
    qualitativeSampleReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Situated educator-interview sample for concept development."
    "Not representative of educators or evidence of causal fatigue effects."

conceptualFrameworkParticipants892AERO : KnownAEROReceipt
conceptualFrameworkParticipants892AERO =
  known-aero-receipt
    Known.conceptualFrameworkParticipants892
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Reported project participant denominator across three courses."
    "Not a standalone causal effect estimate for the conceptual framework."

conceptualFrameworkSurveyEDE18AERO : KnownAEROReceipt
conceptualFrameworkSurveyEDE18AERO =
  known-aero-receipt
    Known.conceptualFrameworkSurveyEDE18
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Course-specific voluntary survey-response count."
    "Not the full project denominator or a representative population estimate."

conceptualFrameworkSurveyNUR129AERO : KnownAEROReceipt
conceptualFrameworkSurveyNUR129AERO =
  known-aero-receipt
    Known.conceptualFrameworkSurveyNUR129
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Course-specific voluntary survey-response count."
    "Not the full project denominator or a representative population estimate."

conceptualFrameworkSurveyURP12AERO : KnownAEROReceipt
conceptualFrameworkSurveyURP12AERO =
  known-aero-receipt
    Known.conceptualFrameworkSurveyURP12
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Course-specific voluntary survey-response count."
    "Not the full project denominator or a representative population estimate."

nudgeProtocolCourses19AERO : KnownAEROReceipt
nudgeProtocolCourses19AERO =
  known-aero-receipt
    Known.nudgeProtocolCourses19
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Course-count context for the staged nudge protocol."
    "Not a participant n or an intervention-effect estimate."

nudgeProtocolDisciplines6AERO : KnownAEROReceipt
nudgeProtocolDisciplines6AERO =
  known-aero-receipt
    Known.nudgeProtocolDisciplines6
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Discipline-count context for the staged nudge protocol."
    "Not a participant n or an intervention-effect estimate."

onlineStrategiesInstructors115AERO : KnownAEROReceipt
onlineStrategiesInstructors115AERO =
  known-aero-receipt
    Known.onlineStrategiesInstructors115
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "International survey sample for mapping instructor strategy use."
    "Not an evaluation sample proving causal effectiveness of individual strategies."

knownAEROReceipts : List KnownAEROReceipt
knownAEROReceipts =
  onlineSupport584AERO
  ∷ parentalFear24AERO
  ∷ advocacyAllyship10AERO
  ∷ healthyKidsAttendance538AERO
  ∷ aiFeedbackTraining383AERO ∷ aiFeedbackEvaluation311AERO ∷ aiFeedbackAccuracy76AERO
  ∷ nudgeEffectivenessNoNudge109AERO ∷ nudgeEffectivenessNudged116AERO
  ∷ studentPerceptionsSurvey611AERO ∷ studentPerceptionsInterviews17AERO
  ∷ engagementFatigueStudents18AERO ∷ engagementFatigueEducators10AERO
  ∷ conceptualFrameworkParticipants892AERO
  ∷ conceptualFrameworkSurveyEDE18AERO ∷ conceptualFrameworkSurveyNUR129AERO ∷ conceptualFrameworkSurveyURP12AERO
  ∷ nudgeProtocolCourses19AERO ∷ nudgeProtocolDisciplines6AERO
  ∷ onlineStrategiesInstructors115AERO
  ∷ []

knownAEROReceiptCount : Nat
knownAEROReceiptCount = 20

knownAEROReceiptCountIsTwenty : knownAEROReceiptCount ≡ 20
knownAEROReceiptCountIsTwenty = refl

sevenIsNotPaperUniverse : Bool
sevenIsNotPaperUniverse = true

sevenIsNotPaperUniverseIsTrue : sevenIsNotPaperUniverse ≡ true
sevenIsNotPaperUniverseIsTrue = refl

underlyingPaperStatisticsFullyChecked : Bool
underlyingPaperStatisticsFullyChecked = false

underlyingPaperStatisticsFullyCheckedIsFalse :
  underlyingPaperStatisticsFullyChecked ≡ false
underlyingPaperStatisticsFullyCheckedIsFalse = refl

knownStatisticsBoundary : String
knownStatisticsBoundary =
  "These twenty are the explicit repository numerical/model/reach/context receipts after checking the AJET AI paper and scanning the Alice source-local tranche modules. The scan does not establish that no other source paper contains statistics; primary full-text extraction remains required for pending records."
