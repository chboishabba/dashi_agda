module DASHI.Biology.AliceBrownCorpusStatisticsReceiptExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownCorpusLoom as Loom

data StatisticKind : Set where
  participantSample : StatisticKind
  interviewSample : StatisticKind
  presentationAttendance : StatisticKind
  modelRecordCount : StatisticKind
  modelPerformanceMetric : StatisticKind
  percentageMetric : StatisticKind
  contextualCount : StatisticKind

record KnownStatistic : Set₁ where
  constructor known-statistic
  field
    sourceKey : String
    kind : StatisticKind
    n : Nat
    unit : String
    sourceLocation : String
    interpretationBoundary : String

open KnownStatistic public

onlineSupport584 : KnownStatistic
onlineSupport584 = known-statistic
  "teacher-education-online-strategies-2026"
  participantSample
  584
  "pre-service-teacher responses"
  "EducationCorpusSourceRegistry.onlineSupportStrategiesPaper"
  "Five support themes are source-reported; n=584 is not an intervention effect estimate."

parentalFear24 : KnownStatistic
parentalFear24 = known-statistic
  "fear-independent-physical-activity-2013"
  interviewSample
  24
  "parent interviews"
  "EducationCorpusSourceRegistry.parentalFearIndependentMobilityPaper"
  "Qualitative situated sample; not prevalence or a causal population estimate."

advocacyAllyship10 : KnownStatistic
advocacyAllyship10 = known-statistic
  "advocacy-allyship-dyslexia-2024"
  interviewSample
  10
  "Australian parent interviews"
  "AliceBrownTranche2TenSourcesExact.advocacyAllyship2024"
  "Situated qualitative sample; not prevalence or a universal parent experience."

healthyKidsAttendance538 : KnownStatistic
healthyKidsAttendance538 = known-statistic
  "trauma-brain-2021"
  presentationAttendance
  538
  "early-childhood educators attending online professional development"
  "AliceBrownTranche9PresentationsExact.traumaBrain2021"
  "Attendance is reach; it is not a participant research sample or evidence of changed practice."

aiFeedbackTraining383 : KnownStatistic
aiFeedbackTraining383 = known-statistic
  "ajet-oef-ai-feedback-2024"
  modelRecordCount
  383
  "manually labelled student-feedback records used for model training"
  "Dann et al. 2024, Methods/Discussion; AJET 40(3), pp. 6, 14"
  "Model-training records; not a participant enrolment count or educational outcome."

aiFeedbackEvaluation311 : KnownStatistic
aiFeedbackEvaluation311 = known-statistic
  "ajet-oef-ai-feedback-2024"
  modelRecordCount
  311
  "unlabelled student-feedback records used for model evaluation"
  "Dann et al. 2024, Results; AJET 40(3), p. 7"
  "Model-evaluation records; not an independent participant sample or causal comparison."

aiFeedbackAccuracy76 : KnownStatistic
aiFeedbackAccuracy76 = known-statistic
  "ajet-oef-ai-feedback-2024"
  modelPerformanceMetric
  76
  "percent overall classification accuracy"
  "Dann et al. 2024, Results; AJET 40(3), p. 7"
  "Classification performance in the reported evaluation; not student-learning effectiveness, validity of student meaning, or population transport."

nudgeEffectivenessNoNudge109 : KnownStatistic
nudgeEffectivenessNoNudge109 = known-statistic
  "nudge-effectiveness-2024"
  participantSample
  109
  "students in the non-nudged first course iteration"
  "Brown et al. 2024, Figure 3; Distance Education"
  "Course-iteration comparison unit; not a randomized participant-level control group."

nudgeEffectivenessNudged116 : KnownStatistic
nudgeEffectivenessNudged116 = known-statistic
  "nudge-effectiveness-2024"
  participantSample
  116
  "students in the nudged second course iteration"
  "Brown et al. 2024, Figure 3; Distance Education"
  "Course-iteration comparison unit; not a universal intervention effect or independently randomized sample."

studentPerceptionsSurvey611 : KnownStatistic
studentPerceptionsSurvey611 = known-statistic
  "student-perceptions-online-engagement-2023"
  participantSample
  611
  "student survey participants"
  "Redmond et al. 2023, Research Participants, p. 388"
  "Mixed-methods survey sample across 12 courses and four semesters at one regional university."

studentPerceptionsInterviews17 : KnownStatistic
studentPerceptionsInterviews17 = known-statistic
  "student-perceptions-online-engagement-2023"
  interviewSample
  17
  "semi-structured student interviews"
  "Redmond et al. 2023, Research Participants, p. 388"
  "Qualitative interview sample; not interchangeable with the 611 survey participants."

engagementFatigueStudents18 : KnownStatistic
engagementFatigueStudents18 = known-statistic
  "online-engagement-fatigue-2023"
  interviewSample
  18
  "student interviews"
  "Maloney et al. 2023, Abstract/Method, pp. 1-3"
  "Convenience qualitative sample; not prevalence or a population estimate."

engagementFatigueEducators10 : KnownStatistic
engagementFatigueEducators10 = known-statistic
  "online-engagement-fatigue-2023"
  interviewSample
  10
  "educator interviews"
  "Maloney et al. 2023, Abstract/Method, p. 3"
  "Situated educator sample; not representative of all educators or evidence of causal fatigue effects."

conceptualFrameworkParticipants892 : KnownStatistic
conceptualFrameworkParticipants892 = known-statistic
  "oef-conceptual-framework-2022"
  participantSample
  892
  "students across three intervention courses"
  "Brown et al. 2022, research project methodology; conceptual-framework article"
  "Project participant denominator reported in the source reconstruction; the framework itself is not an independently tested effect estimate."

conceptualFrameworkSurveyEDE18 : KnownStatistic
conceptualFrameworkSurveyEDE18 = known-statistic
  "oef-conceptual-framework-2022"
  participantSample
  18
  "EDE survey respondents"
  "Brown et al. 2022, project survey data"
  "Course-specific voluntary survey count; not the full project participant denominator."

conceptualFrameworkSurveyNUR129 : KnownStatistic
conceptualFrameworkSurveyNUR129 = known-statistic
  "oef-conceptual-framework-2022"
  participantSample
  129
  "NUR survey respondents"
  "Brown et al. 2022, project survey data"
  "Course-specific voluntary survey count; not the full project participant denominator."

conceptualFrameworkSurveyURP12 : KnownStatistic
conceptualFrameworkSurveyURP12 = known-statistic
  "oef-conceptual-framework-2022"
  participantSample
  12
  "URP survey respondents"
  "Brown et al. 2022, project survey data"
  "Course-specific voluntary survey count; not the full project participant denominator."

nudgeProtocolCourses19 : KnownStatistic
nudgeProtocolCourses19 = known-statistic
  "nudge-protocol-2023"
  contextualCount
  19
  "courses in the staged intervention protocol"
  "Brown et al. 2023, protocol article; methodology summary"
  "Course count, not participant n; the participant denominator remains pending full-text/results extraction."

nudgeProtocolDisciplines6 : KnownStatistic
nudgeProtocolDisciplines6 = known-statistic
  "nudge-protocol-2023"
  contextualCount
  6
  "disciplines represented in the staged intervention"
  "Brown et al. 2023, protocol article; methodology summary"
  "Discipline count, not participant n or an effectiveness estimate."

onlineStrategiesInstructors115 : KnownStatistic
onlineStrategiesInstructors115 = known-statistic
  "online-strategies-instructors-2026"
  participantSample
  115
  "international online instructors and learning designers"
  "Brown et al. 2026, Abstract and Methods"
  "Survey sample for mapping strategy use; the paper does not evaluate causal effectiveness of individual strategies."

onlineRedesignCourseOfferings24 : KnownStatistic
onlineRedesignCourseOfferings24 = known-statistic
  "oef-redesign-design-experiment-2025"
  contextualCount
  24
  "course offerings analysed with student feedback and course analytics"
  "Fanshawe, Brown & Redmond 2025, Methods/Results; Online Learning 29(2), DOI 10.24059/olj.v29i2.4447"
  "Course-offering count; not a participant denominator or causal effect size."

knowledgeTransferInvited10 : KnownStatistic
knowledgeTransferInvited10 = known-statistic
  "successful-knowledge-transfer-ecec-2025"
  contextualCount
  10
  "excellent-rated ECEC centres invited"
  "Brown et al. 2025, Research Design; Journal of Early Childhood Research, DOI 10.1177/18369391251367835"
  "Invitation frame; not the participating sample or a general ECEC population."

knowledgeTransferServices4 : KnownStatistic
knowledgeTransferServices4 = known-statistic
  "successful-knowledge-transfer-ecec-2025"
  contextualCount
  4
  "Long Day Care centres agreeing to participate"
  "Brown et al. 2025, Research Design; DOI 10.1177/18369391251367835"
  "Participating-site count; not a national or sector-wide estimate."

knowledgeTransferEducators12 : KnownStatistic
knowledgeTransferEducators12 = known-statistic
  "successful-knowledge-transfer-ecec-2025"
  participantSample
  12
  "ECEC educators participating"
  "Brown et al. 2025, Participant Selection; DOI 10.1177/18369391251367835"
  "Purposeful multi-site qualitative sample; not prevalence or causal implementation evidence."

knowledgeTransferInterviews12 : KnownStatistic
knowledgeTransferInterviews12 = known-statistic
  "successful-knowledge-transfer-ecec-2025"
  interviewSample
  12
  "semi-structured educator interviews"
  "Brown et al. 2025, Data Collection; DOI 10.1177/18369391251367835"
  "Interview count; not interchangeable with the site count or a population denominator."

partnershipServices3 : KnownStatistic
partnershipServices3 = known-statistic
  "ecec-collaborative-partnerships-2025"
  contextualCount
  3
  "exceeding-level ECEC services"
  "Mason, Brown & Carter 2025, Abstract; Early Childhood Education Journal, DOI 10.1007/s10643-024-01802-w"
  "Case-site count; participant denominator is not reported in the accessible source record."

satisfactionObservations165 : KnownStatistic
satisfactionObservations165 = known-statistic
  "satisfaction-enrolment-location-2024"
  contextualCount
  165
  "university-year observations"
  "Biswas et al. 2024, Sample Selection; American Business Review 27(2), DOI 10.37625/abr.27.2.798-818"
  "Longitudinal observation count after exclusions; not 165 universities or students."

satisfactionUniversities3 : KnownStatistic
satisfactionUniversities3 = known-statistic
  "satisfaction-enrolment-location-2024"
  contextualCount
  3
  "unique Australian universities"
  "Biswas et al. 2024, Sample Selection; DOI 10.37625/abr.27.2.798-818"
  "Institution count in the final panel; not a national university sample."

rapportChildren10 : KnownStatistic
rapportChildren10 = known-statistic
  "rapport-sensitive-interviews-2024"
  interviewSample
  10
  "children with dyslexia interviewed online"
  "Leslie & Brown 2024, Research Design; DOI 10.1080/1743727X.2023.2294781"
  "Sensitive-topic qualitative child sample; not a prevalence or general vulnerability estimate."

rapportParents10 : KnownStatistic
rapportParents10 = known-statistic
  "rapport-sensitive-interviews-2024"
  interviewSample
  10
  "parents of children with dyslexia in the underlying inquiry"
  "Leslie & Brown 2024, Research Design; DOI 10.1080/1743727X.2023.2294781"
  "Parent context is source-reported; parent and child perspectives are not interchangeable."

healthyKidsAdvisory16 : KnownStatistic
healthyKidsAdvisory16 = known-statistic
  "healthy-kids-capacity-building-2023"
  participantSample
  16
  "Healthy Kids Advisory Group health and early-education professionals"
  "Brown et al. 2023, Advisory Group; Health Promotion Journal of Australia, DOI 10.1002/hpja.694"
  "Advisory membership; not the ECEC sector sample or an outcome estimate."

healthyKidsSurvey201 : KnownStatistic
healthyKidsSurvey201 = known-statistic
  "healthy-kids-capacity-building-2023"
  participantSample
  201
  "educator survey responses"
  "Brown et al. 2023, Sector Engagement; DOI 10.1002/hpja.694"
  "Sector consultation responses; not a randomized evaluation or changed-practice denominator."

healthyKidsCommunities10 : KnownStatistic
healthyKidsCommunities10 = known-statistic
  "healthy-kids-capacity-building-2023"
  contextualCount
  10
  "target communities"
  "Brown et al. 2023, Sector Engagement; DOI 10.1002/hpja.694"
  "Geographic/program scope; not a participant count."

lmsStudentsSemesterOne1176 : KnownStatistic
lmsStudentsSemesterOne1176 = known-statistic
  "lms-video-log-engagement-2022"
  modelRecordCount
  1176
  "course enrolments represented in semester-one video-log panels"
  "Maloney et al. 2022, Table 1; Online Learning 26(4), DOI 10.24059/olj.v26i4.2998"
  "Log-panel enrolment count across courses; not necessarily unique people across the whole study."

lmsStudentsSemesterTwo690 : KnownStatistic
lmsStudentsSemesterTwo690 = known-statistic
  "lms-video-log-engagement-2022"
  modelRecordCount
  690
  "course enrolments represented in semester-two video-log panels"
  "Maloney et al. 2022, Table 1; DOI 10.24059/olj.v26i4.2998"
  "Log-panel enrolment count across courses; not necessarily unique people across the whole study."

lmsVideos77 : KnownStatistic
lmsVideos77 = known-statistic
  "lms-video-log-engagement-2022"
  contextualCount
  77
  "coursework videos across the listed courses"
  "Maloney et al. 2022, Table 1; DOI 10.24059/olj.v26i4.2998"
  "Video-resource count; not a student sample or independent engagement measure."

lmsCourses8 : KnownStatistic
lmsCourses8 = known-statistic
  "lms-video-log-engagement-2022"
  contextualCount
  8
  "courses in the LMS/video comparison"
  "Maloney et al. 2022, Table 1; DOI 10.24059/olj.v26i4.2998"
  "Course count; LMS clicks, Vimeo plays and finishes are distinct measures."

empiricalNudgeEnrolments187 : KnownStatistic
empiricalNudgeEnrolments187 = known-statistic
  "empirical-nudge-intervention-2023"
  participantSample
  187
  "students enrolled across the two intervention courses"
  "Brown et al. 2023, Materials and Methods; Education Sciences 13(2), DOI 10.3390/educsci13020145"
  "Course enrolment denominator; not a randomized participant-level treatment estimate."

empiricalNudgeEducation86 : KnownStatistic
empiricalNudgeEducation86 = known-statistic
  "empirical-nudge-intervention-2023"
  participantSample
  86
  "students enrolled in the Education course"
  "Brown et al. 2023, Materials and Methods; DOI 10.3390/educsci13020145"
  "Course-specific enrolment count; not a separate randomized sample."

empiricalNudgePlanning101 : KnownStatistic
empiricalNudgePlanning101 = known-statistic
  "empirical-nudge-intervention-2023"
  participantSample
  101
  "students enrolled in the Planning course"
  "Brown et al. 2023, Materials and Methods; DOI 10.3390/educsci13020145"
  "Course-specific enrolment count; not a separate randomized sample."

empiricalNudgeSurvey33 : KnownStatistic
empiricalNudgeSurvey33 = known-statistic
  "empirical-nudge-intervention-2023"
  participantSample
  33
  "post-intervention survey responses"
  "Brown et al. 2023, Materials and Methods; DOI 10.3390/educsci13020145"
  "Voluntary post-intervention response count; not the full enrolment denominator."

empiricalNudgePrompted14 : KnownStatistic
empiricalNudgePrompted14 = known-statistic
  "empirical-nudge-intervention-2023"
  contextualCount
  14
  "Planning students regularly requiring prompts"
  "Brown et al. 2023, Results; DOI 10.3390/educsci13020145"
  "Course-specific operational subgroup; not a prevalence estimate."

empiricalNudgeDropped9 : KnownStatistic
empiricalNudgeDropped9 = known-statistic
  "empirical-nudge-intervention-2023"
  contextualCount
  9
  "prompted Planning students who dropped early"
  "Brown et al. 2023, Results; DOI 10.3390/educsci13020145"
  "Observed course outcome count; not evidence that nudging caused withdrawal or benefit."

empiricalNudgeIncrease21 : KnownStatistic
empiricalNudgeIncrease21 = known-statistic
  "empirical-nudge-intervention-2023"
  percentageMetric
  21
  "percent increase in orientation-recording access after a nudge"
  "Brown et al. 2023, Results; DOI 10.3390/educsci13020145"
  "Source-reported descriptive change; no causal or transport claim."

empiricalNudgeIncrease50 : KnownStatistic
empiricalNudgeIncrease50 = known-statistic
  "empirical-nudge-intervention-2023"
  percentageMetric
  50
  "percent improvement in next-day access to a Planning resource"
  "Brown et al. 2023, Results; DOI 10.3390/educsci13020145"
  "Source-reported descriptive change; no causal or transport claim."

empiricalNudgeEngagement37Before : KnownStatistic
empiricalNudgeEngagement37Before = known-statistic
  "empirical-nudge-intervention-2023"
  percentageMetric
  37
  "percent accessing Winning Formula before nudge"
  "Brown et al. 2023, Results; DOI 10.3390/educsci13020145"
  "Source-reported resource-access percentage; access is the paper's proxy, not learning."

empiricalNudgeEngagement74After : KnownStatistic
empiricalNudgeEngagement74After = known-statistic
  "empirical-nudge-intervention-2023"
  percentageMetric
  74
  "percent accessing Winning Formula after nudge"
  "Brown et al. 2023, Results; DOI 10.3390/educsci13020145"
  "Source-reported resource-access percentage; not an effect estimate beyond the reported comparison."

empiricalNudgeModule45Before : KnownStatistic
empiricalNudgeModule45Before = known-statistic
  "empirical-nudge-intervention-2023"
  percentageMetric
  45
  "percent accessing Module 1 before nudge"
  "Brown et al. 2023, Results; DOI 10.3390/educsci13020145"
  "Source-reported resource-access percentage; access is not learning."

empiricalNudgeModule70After : KnownStatistic
empiricalNudgeModule70After = known-statistic
  "empirical-nudge-intervention-2023"
  percentageMetric
  70
  "percent accessing Module 1 after nudge"
  "Brown et al. 2023, Results; DOI 10.3390/educsci13020145"
  "Source-reported resource-access percentage; no universal causal effect."

courseNudgeSurvey58 : KnownStatistic
courseNudgeSurvey58 = known-statistic
  "course-specific-nudging-2021"
  participantSample
  58
  "post-intervention survey responses across cohorts"
  "Maloney et al. 2021, Data Collection; Student Success, DOI 10.5204/SSJ.1914"
  "Voluntary response count; not the full 19-course enrolment denominator."

courseNudgeInterviewsApprox39 : KnownStatistic
courseNudgeInterviewsApprox39 = known-statistic
  "course-specific-nudging-2021"
  interviewSample
  39
  "approximately three student interviews across each of 13 targeted courses"
  "Maloney et al. 2021, Methods; DOI 10.5204/SSJ.1914"
  "Approximate qualitative interview count inferred from the paper's stated recruitment pattern; retained as approximate, not exact."

courseNudgeTargetedCourses13 : KnownStatistic
courseNudgeTargetedCourses13 = known-statistic
  "course-specific-nudging-2021"
  contextualCount
  13
  "courses targeted for the interview component"
  "Maloney et al. 2021, Methods; DOI 10.5204/SSJ.1914"
  "Interview-target scope; distinct from the 19-course intervention scope."

courseNudgeCourses19 : KnownStatistic
courseNudgeCourses19 = known-statistic
  "course-specific-nudging-2021"
  contextualCount
  19
  "courses in the staged intervention"
  "Maloney et al. 2021, Abstract; DOI 10.5204/SSJ.1914"
  "Intervention scope; not a student denominator."

courseNudgeDisciplines6 : KnownStatistic
courseNudgeDisciplines6 = known-statistic
  "course-specific-nudging-2021"
  contextualCount
  6
  "disciplines represented in the staged intervention"
  "Maloney et al. 2021, Abstract; DOI 10.5204/SSJ.1914"
  "Discipline scope; not a participant or effectiveness measure."

disengagedStudents892 : KnownStatistic
disengagedStudents892 = known-statistic
  "disengaged-learning-analytics-nudging-2019"
  participantSample
  892
  "students across three intervention courses"
  "Lawrence et al. 2019, Project Description; Student Success, ERIC EJ1463937"
  "Project enrolment denominator; not a randomized treatment estimate."

disengagedEDE18 : KnownStatistic
disengagedEDE18 = known-statistic
  "disengaged-learning-analytics-nudging-2019"
  participantSample
  18
  "EDE survey respondents"
  "Lawrence et al. 2019, project survey data; ERIC EJ1463937"
  "Course-specific voluntary survey count; not the full project denominator."

disengagedNUR129 : KnownStatistic
disengagedNUR129 = known-statistic
  "disengaged-learning-analytics-nudging-2019"
  participantSample
  129
  "NUR survey respondents"
  "Lawrence et al. 2019, project survey data; ERIC EJ1463937"
  "Course-specific voluntary survey count; not the full project denominator."

disengagedURP12 : KnownStatistic
disengagedURP12 = known-statistic
  "disengaged-learning-analytics-nudging-2019"
  participantSample
  12
  "URP survey respondents"
  "Lawrence et al. 2019, project survey data; ERIC EJ1463937"
  "Course-specific voluntary survey count; not the full project denominator."

knownStatistics : List KnownStatistic
knownStatistics =
  onlineRedesignCourseOfferings24 ∷
  knowledgeTransferInvited10 ∷
  knowledgeTransferServices4 ∷
  knowledgeTransferEducators12 ∷
  knowledgeTransferInterviews12 ∷
  partnershipServices3 ∷
  satisfactionObservations165 ∷
  satisfactionUniversities3 ∷
  rapportChildren10 ∷
  rapportParents10 ∷
  healthyKidsAdvisory16 ∷
  healthyKidsSurvey201 ∷
  healthyKidsCommunities10 ∷
  lmsStudentsSemesterOne1176 ∷
  lmsStudentsSemesterTwo690 ∷
  lmsVideos77 ∷
  lmsCourses8 ∷
  empiricalNudgeEnrolments187 ∷
  empiricalNudgeEducation86 ∷
  empiricalNudgePlanning101 ∷
  empiricalNudgeSurvey33 ∷
  empiricalNudgePrompted14 ∷
  empiricalNudgeDropped9 ∷
  empiricalNudgeIncrease21 ∷
  empiricalNudgeIncrease50 ∷
  empiricalNudgeEngagement37Before ∷
  empiricalNudgeEngagement74After ∷
  empiricalNudgeModule45Before ∷
  empiricalNudgeModule70After ∷
  courseNudgeSurvey58 ∷
  courseNudgeInterviewsApprox39 ∷
  courseNudgeTargetedCourses13 ∷
  courseNudgeCourses19 ∷
  courseNudgeDisciplines6 ∷
  disengagedStudents892 ∷
  disengagedEDE18 ∷
  disengagedNUR129 ∷
  disengagedURP12 ∷
  onlineSupport584 ∷ parentalFear24 ∷ advocacyAllyship10
  ∷ healthyKidsAttendance538
  ∷ aiFeedbackTraining383 ∷ aiFeedbackEvaluation311 ∷ aiFeedbackAccuracy76
  ∷ nudgeEffectivenessNoNudge109 ∷ nudgeEffectivenessNudged116
  ∷ studentPerceptionsSurvey611 ∷ studentPerceptionsInterviews17
  ∷ engagementFatigueStudents18 ∷ engagementFatigueEducators10
  ∷ conceptualFrameworkParticipants892
  ∷ conceptualFrameworkSurveyEDE18 ∷ conceptualFrameworkSurveyNUR129 ∷ conceptualFrameworkSurveyURP12
  ∷ nudgeProtocolCourses19 ∷ nudgeProtocolDisciplines6
  ∷ onlineStrategiesInstructors115
  ∷ []

knownStatisticCount : Nat
knownStatisticCount = 58

knownStatisticCountIsFiftyEight : knownStatisticCount ≡ 58
knownStatisticCountIsFiftyEight = refl

sourceStatisticsFullyIngested : Bool
sourceStatisticsFullyIngested = false

sourceStatisticsFullyIngestedIsFalse :
  sourceStatisticsFullyIngested ≡ false
sourceStatisticsFullyIngestedIsFalse = refl

aliceCorpusSourceCount : Nat
aliceCorpusSourceCount = Loom.identifiedOutputCount Loom.canonicalAliceBrownCorpusLoom

aliceCorpusSourceCountIs87 : aliceCorpusSourceCount ≡ 87
aliceCorpusSourceCountIs87 = refl

statisticsBoundary : String
statisticsBoundary =
  "Fifty-eight explicit numerical/model/reach/context receipts are now present in the repository after checking four additional empirical papers. These receipts span the second and third 20-source tranches. They include course/site scope, qualitative interviews, survey responses, LMS analytic panels, and source-reported descriptive percentages. Conceptual and methodological sources remain non-statistical or extraction-pending where their own primary sample is not established. This is not a count of papers with statistics; no missing values, effects, intervals, p-values, denominators or model parameters are inferred for the remaining corpus."
