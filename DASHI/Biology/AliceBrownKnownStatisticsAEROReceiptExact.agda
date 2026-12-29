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
-- The receipt list is source-specific AERO evidence, not a paper universe.
-- Numeric values and structural counts retain their source-local claim ceilings.  The receipt class records what each number can support.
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


aeroClassFor : Known.StatisticKind → AEROReceiptClass
aeroClassFor Known.participantSample = qualitativeSampleReceipt
aeroClassFor Known.interviewSample = qualitativeSampleReceipt
aeroClassFor Known.presentationAttendance = professionalReachReceipt
aeroClassFor Known.modelRecordCount = modelPerformanceReceipt
aeroClassFor Known.modelPerformanceMetric = modelPerformanceReceipt
aeroClassFor Known.percentageMetric = descriptiveResponseReceipt
aeroClassFor Known.contextualCount = contextualStructureReceipt
aeroClassFor Known.referenceCount = contextualStructureReceipt
aeroClassFor Known.reviewedStudyCount = contextualStructureReceipt
aeroClassFor Known.outcomeCount = descriptiveResponseReceipt
aeroClassFor Known.instrumentItemCount = contextualStructureReceipt
aeroClassFor Known.analyticCategoryCount = contextualStructureReceipt
aeroClassFor Known.effectCount = descriptiveResponseReceipt
aeroClassFor Known.studyPhaseCount = contextualStructureReceipt

additionalAEROFor : Known.KnownStatistic → KnownAEROReceipt
additionalAEROFor s =
  known-aero-receipt
    s
    (aeroClassFor (Known.kind s))
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    (Known.interpretationBoundary s)
    "Not a pooled cross-paper estimate, causal effect, population prevalence, or promotion claim."

mapAdditionalAERO : List Known.KnownStatistic → List KnownAEROReceipt
mapAdditionalAERO [] = []
mapAdditionalAERO (x ∷ xs) = additionalAEROFor x ∷ mapAdditionalAERO xs

additionalKnownAEROReceipts : List KnownAEROReceipt
additionalKnownAEROReceipts = mapAdditionalAERO Known.additionalKnownStatistics

_++_aero : List KnownAEROReceipt → List KnownAEROReceipt → List KnownAEROReceipt
[] ++_aero ys = ys
(x ∷ xs) ++_aero ys = x ∷ (xs ++_aero ys)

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

onlineRedesignCourseOfferings24AERO : KnownAEROReceipt
onlineRedesignCourseOfferings24AERO =
  known-aero-receipt
    Known.onlineRedesignCourseOfferings24
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for onlineRedesignCourseOfferings24."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

knowledgeTransferInvited10AERO : KnownAEROReceipt
knowledgeTransferInvited10AERO =
  known-aero-receipt
    Known.knowledgeTransferInvited10
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for knowledgeTransferInvited10."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

knowledgeTransferServices4AERO : KnownAEROReceipt
knowledgeTransferServices4AERO =
  known-aero-receipt
    Known.knowledgeTransferServices4
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for knowledgeTransferServices4."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

knowledgeTransferEducators12AERO : KnownAEROReceipt
knowledgeTransferEducators12AERO =
  known-aero-receipt
    Known.knowledgeTransferEducators12
    qualitativeSampleReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for knowledgeTransferEducators12."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

knowledgeTransferInterviews12AERO : KnownAEROReceipt
knowledgeTransferInterviews12AERO =
  known-aero-receipt
    Known.knowledgeTransferInterviews12
    qualitativeSampleReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for knowledgeTransferInterviews12."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

partnershipServices3AERO : KnownAEROReceipt
partnershipServices3AERO =
  known-aero-receipt
    Known.partnershipServices3
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for partnershipServices3."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

satisfactionObservations165AERO : KnownAEROReceipt
satisfactionObservations165AERO =
  known-aero-receipt
    Known.satisfactionObservations165
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for satisfactionObservations165."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

satisfactionUniversities3AERO : KnownAEROReceipt
satisfactionUniversities3AERO =
  known-aero-receipt
    Known.satisfactionUniversities3
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for satisfactionUniversities3."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

rapportChildren10AERO : KnownAEROReceipt
rapportChildren10AERO =
  known-aero-receipt
    Known.rapportChildren10
    qualitativeSampleReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for rapportChildren10."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

rapportParents10AERO : KnownAEROReceipt
rapportParents10AERO =
  known-aero-receipt
    Known.rapportParents10
    qualitativeSampleReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for rapportParents10."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

healthyKidsAdvisory16AERO : KnownAEROReceipt
healthyKidsAdvisory16AERO =
  known-aero-receipt
    Known.healthyKidsAdvisory16
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for healthyKidsAdvisory16."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

healthyKidsSurvey201AERO : KnownAEROReceipt
healthyKidsSurvey201AERO =
  known-aero-receipt
    Known.healthyKidsSurvey201
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for healthyKidsSurvey201."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

healthyKidsCommunities10AERO : KnownAEROReceipt
healthyKidsCommunities10AERO =
  known-aero-receipt
    Known.healthyKidsCommunities10
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for healthyKidsCommunities10."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

lmsStudentsSemesterOne1176AERO : KnownAEROReceipt
lmsStudentsSemesterOne1176AERO =
  known-aero-receipt
    Known.lmsStudentsSemesterOne1176
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for lmsStudentsSemesterOne1176."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

lmsStudentsSemesterTwo690AERO : KnownAEROReceipt
lmsStudentsSemesterTwo690AERO =
  known-aero-receipt
    Known.lmsStudentsSemesterTwo690
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for lmsStudentsSemesterTwo690."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

lmsVideos77AERO : KnownAEROReceipt
lmsVideos77AERO =
  known-aero-receipt
    Known.lmsVideos77
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for lmsVideos77."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

lmsCourses8AERO : KnownAEROReceipt
lmsCourses8AERO =
  known-aero-receipt
    Known.lmsCourses8
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for lmsCourses8."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

empiricalNudgeEnrolments187AERO : KnownAEROReceipt
empiricalNudgeEnrolments187AERO =
  known-aero-receipt
    Known.empiricalNudgeEnrolments187
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for empiricalNudgeEnrolments187."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

empiricalNudgeEducation86AERO : KnownAEROReceipt
empiricalNudgeEducation86AERO =
  known-aero-receipt
    Known.empiricalNudgeEducation86
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for empiricalNudgeEducation86."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

empiricalNudgePlanning101AERO : KnownAEROReceipt
empiricalNudgePlanning101AERO =
  known-aero-receipt
    Known.empiricalNudgePlanning101
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for empiricalNudgePlanning101."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

empiricalNudgeSurvey33AERO : KnownAEROReceipt
empiricalNudgeSurvey33AERO =
  known-aero-receipt
    Known.empiricalNudgeSurvey33
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for empiricalNudgeSurvey33."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

empiricalNudgePrompted14AERO : KnownAEROReceipt
empiricalNudgePrompted14AERO =
  known-aero-receipt
    Known.empiricalNudgePrompted14
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for empiricalNudgePrompted14."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

empiricalNudgeDropped9AERO : KnownAEROReceipt
empiricalNudgeDropped9AERO =
  known-aero-receipt
    Known.empiricalNudgeDropped9
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for empiricalNudgeDropped9."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

empiricalNudgeIncrease21AERO : KnownAEROReceipt
empiricalNudgeIncrease21AERO =
  known-aero-receipt
    Known.empiricalNudgeIncrease21
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for empiricalNudgeIncrease21."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

empiricalNudgeIncrease50AERO : KnownAEROReceipt
empiricalNudgeIncrease50AERO =
  known-aero-receipt
    Known.empiricalNudgeIncrease50
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for empiricalNudgeIncrease50."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

empiricalNudgeEngagement37BeforeAERO : KnownAEROReceipt
empiricalNudgeEngagement37BeforeAERO =
  known-aero-receipt
    Known.empiricalNudgeEngagement37Before
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for empiricalNudgeEngagement37Before."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

empiricalNudgeEngagement74AfterAERO : KnownAEROReceipt
empiricalNudgeEngagement74AfterAERO =
  known-aero-receipt
    Known.empiricalNudgeEngagement74After
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for empiricalNudgeEngagement74After."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

empiricalNudgeModule45BeforeAERO : KnownAEROReceipt
empiricalNudgeModule45BeforeAERO =
  known-aero-receipt
    Known.empiricalNudgeModule45Before
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for empiricalNudgeModule45Before."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

empiricalNudgeModule70AfterAERO : KnownAEROReceipt
empiricalNudgeModule70AfterAERO =
  known-aero-receipt
    Known.empiricalNudgeModule70After
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for empiricalNudgeModule70After."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

courseNudgeSurvey58AERO : KnownAEROReceipt
courseNudgeSurvey58AERO =
  known-aero-receipt
    Known.courseNudgeSurvey58
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for courseNudgeSurvey58."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

courseNudgeInterviewsApprox39AERO : KnownAEROReceipt
courseNudgeInterviewsApprox39AERO =
  known-aero-receipt
    Known.courseNudgeInterviewsApprox39
    qualitativeSampleReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for courseNudgeInterviewsApprox39."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

courseNudgeTargetedCourses13AERO : KnownAEROReceipt
courseNudgeTargetedCourses13AERO =
  known-aero-receipt
    Known.courseNudgeTargetedCourses13
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for courseNudgeTargetedCourses13."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

courseNudgeCourses19AERO : KnownAEROReceipt
courseNudgeCourses19AERO =
  known-aero-receipt
    Known.courseNudgeCourses19
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for courseNudgeCourses19."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

courseNudgeDisciplines6AERO : KnownAEROReceipt
courseNudgeDisciplines6AERO =
  known-aero-receipt
    Known.courseNudgeDisciplines6
    contextualStructureReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for courseNudgeDisciplines6."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

disengagedStudents892AERO : KnownAEROReceipt
disengagedStudents892AERO =
  known-aero-receipt
    Known.disengagedStudents892
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for disengagedStudents892."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

disengagedEDE18AERO : KnownAEROReceipt
disengagedEDE18AERO =
  known-aero-receipt
    Known.disengagedEDE18
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for disengagedEDE18."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

disengagedNUR129AERO : KnownAEROReceipt
disengagedNUR129AERO =
  known-aero-receipt
    Known.disengagedNUR129
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for disengagedNUR129."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

disengagedURP12AERO : KnownAEROReceipt
disengagedURP12AERO =
  known-aero-receipt
    Known.disengagedURP12
    descriptiveResponseReceipt
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Source-specific receipt for disengagedURP12."
    "Not a universal population estimate, causal effect, or transport claim beyond the source design."

knownAEROReceipts : List KnownAEROReceipt
knownAEROReceipts =
  onlineRedesignCourseOfferings24AERO ∷
  knowledgeTransferInvited10AERO ∷
  knowledgeTransferServices4AERO ∷
  knowledgeTransferEducators12AERO ∷
  knowledgeTransferInterviews12AERO ∷
  partnershipServices3AERO ∷
  satisfactionObservations165AERO ∷
  satisfactionUniversities3AERO ∷
  rapportChildren10AERO ∷
  rapportParents10AERO ∷
  healthyKidsAdvisory16AERO ∷
  healthyKidsSurvey201AERO ∷
  healthyKidsCommunities10AERO ∷
  lmsStudentsSemesterOne1176AERO ∷
  lmsStudentsSemesterTwo690AERO ∷
  lmsVideos77AERO ∷
  lmsCourses8AERO ∷
  empiricalNudgeEnrolments187AERO ∷
  empiricalNudgeEducation86AERO ∷
  empiricalNudgePlanning101AERO ∷
  empiricalNudgeSurvey33AERO ∷
  empiricalNudgePrompted14AERO ∷
  empiricalNudgeDropped9AERO ∷
  empiricalNudgeIncrease21AERO ∷
  empiricalNudgeIncrease50AERO ∷
  empiricalNudgeEngagement37BeforeAERO ∷
  empiricalNudgeEngagement74AfterAERO ∷
  empiricalNudgeModule45BeforeAERO ∷
  empiricalNudgeModule70AfterAERO ∷
  courseNudgeSurvey58AERO ∷
  courseNudgeInterviewsApprox39AERO ∷
  courseNudgeTargetedCourses13AERO ∷
  courseNudgeCourses19AERO ∷
  courseNudgeDisciplines6AERO ∷
  disengagedStudents892AERO ∷
  disengagedEDE18AERO ∷
  disengagedNUR129AERO ∷
  disengagedURP12AERO ∷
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
  ∷ ([] ++_aero additionalKnownAEROReceipts)

knownAEROReceiptCount : Nat
knownAEROReceiptCount = 118

knownAEROReceiptCountIsOneHundredEighteen : knownAEROReceiptCount ≡ 118
knownAEROReceiptCountIsOneHundredEighteen = refl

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
  "These one hundred and eighteen are explicit repository numerical/model/reach/reference/structure receipts after widening the audit to cited-literature counts, reviewed-project counts, instrument structure, analytic categories and process phases, while retaining the source-local claim ceiling. Pending source-local surfaces remain explicit; no absent statistic is inferred and no values are pooled across papers."
