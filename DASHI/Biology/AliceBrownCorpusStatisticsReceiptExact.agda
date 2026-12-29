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
  referenceCount : StatisticKind
  reviewedStudyCount : StatisticKind
  outcomeCount : StatisticKind
  instrumentItemCount : StatisticKind
  analyticCategoryCount : StatisticKind
  effectCount : StatisticKind
  studyPhaseCount : StatisticKind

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


additionalKnownStatistics : List KnownStatistic
additionalKnownStatistics =
  known-statistic
    "fear-independent-physical-activity-2013"
    referenceCount
    30
    "listed references"
    "O'Connor & Brown 2013, reference list"
    "Reference denominator for the paper's cited literature; not a participant or effect denominator."
  ∷
  known-statistic
    "fear-independent-physical-activity-2013"
    participantSample
    182
    "primary-school student survey responses"
    "O'Connor & Brown 2013, introductory survey"
    "Initial student survey denominator; distinct from the 24 parent qualitative interviews."
  ∷
  known-statistic
    "fear-independent-physical-activity-2013"
    percentageMetric
    48
    "percent student survey response rate"
    "O'Connor & Brown 2013, introductory survey"
    "Reported response rate; not prevalence of fear or independent activity."
  ∷
  known-statistic
    "fear-independent-physical-activity-2013"
    analyticCategoryCount
    5
    "practice/research learnings"
    "O'Connor & Brown 2013, conclusion"
    "Five source-reported learnings; analytic synthesis, not five measured effects."
  ∷
  known-statistic
    "professional-development-realisation-2013"
    participantSample
    4
    "early-childhood teachers in the case study"
    "Inglis & Brown 2013, case-study method"
    "Situated case-study participant count; not a sector-wide transfer estimate."
  ∷
  known-statistic
    "professional-development-realisation-2013"
    studyPhaseCount
    3
    "capacity-building phases"
    "Inglis & Brown 2013, professional-development pathway"
    "Three source-described phases; phases are process structure, not three effects."
  ∷
  known-statistic
    "people-pedagogy-connection-2010"
    referenceCount
    39
    "listed references"
    "Brown & Reushle 2010, reference list"
    "Reference denominator for the paper; not a participant or learning-effect denominator."
  ∷
  known-statistic
    "people-pedagogy-connection-2010"
    analyticCategoryCount
    6
    "shared learning/teaching principles"
    "Brown & Reushle 2010, findings"
    "Six source-identified principles/codes; not a scalar connection score."
  ∷
  known-statistic
    "student-perspectives-scholarship-2009"
    referenceCount
    26
    "listed references"
    "Dashwood et al. 2009, reference list"
    "Reference denominator for the paper; not the survey sample."
  ∷
  known-statistic
    "student-perspectives-scholarship-2009"
    modelRecordCount
    91
    "qualitative data sets"
    "Dashwood et al. 2009, methodology"
    "Qualitative analytic-unit count; not necessarily 91 unique participants."
  ∷
  known-statistic
    "student-perspectives-scholarship-2009"
    percentageMetric
    81
    "percent reliability index"
    "Dashwood et al. 2009, methodology"
    "Reported reliability index; not agreement with a universal theory."
  ∷
  known-statistic
    "student-perspectives-scholarship-2009"
    instrumentItemCount
    44
    "survey questions"
    "Dashwood et al. 2009, survey instrument"
    "Question count across the source instrument; not 44 independent outcomes."
  ∷
  known-statistic
    "student-perspectives-scholarship-2009"
    contextualCount
    9
    "survey background variables"
    "Dashwood et al. 2009, survey instrument"
    "Instrument structure; not nine participant groups."
  ∷
  known-statistic
    "student-perspectives-scholarship-2009"
    analyticCategoryCount
    5
    "pedagogical principles"
    "Dashwood et al. 2009, survey design"
    "Five principles organising the analysis; not five causal predictors."
  ∷
  known-statistic
    "transnational-pedagogy-policy-practice-2008"
    contextualCount
    2
    "online survey versions"
    "Dashwood et al. 2008, research design"
    "Student and academic-staff survey versions; not two samples or effects."
  ∷
  known-statistic
    "transnational-pedagogy-policy-practice-2008"
    studyPhaseCount
    6
    "project stages"
    "Dashwood et al. 2008, project process"
    "Six source-described stages; process structure, not six evaluated interventions."
  ∷
  known-statistic
    "transnational-pedagogy-policy-practice-2008"
    analyticCategoryCount
    5
    "pedagogical principles"
    "Dashwood et al. 2008, framework"
    "Five principles; organising categories, not measured outcomes."
  ∷
  known-statistic
    "transnational-pedagogy-policy-practice-2008"
    contextualCount
    7
    "strategies after consolidation"
    "Dashwood et al. 2008, strategy synthesis"
    "Seven consolidated strategies; not seven effect sizes."
  ∷
  known-statistic
    "collaborative-professional-learning-practicum-2008"
    referenceCount
    18
    "listed references"
    "Brown & Danaher 2008, reference list"
    "Reference denominator for the paper; not a participant or effect denominator."
  ∷
  known-statistic
    "collaborative-professional-learning-practicum-2008"
    participantSample
    100
    "pre-service students in the 2005 feedback cycle"
    "Brown & Danaher 2008, practicum feedback"
    "Feedback-cycle denominator; not a randomized intervention sample."
  ∷
  known-statistic
    "collaborative-professional-learning-practicum-2008"
    interviewSample
    55
    "pre-service teacher interviews"
    "Brown & Danaher 2008, formal project"
    "Interview count; not interchangeable with the 100-student feedback cycle."
  ∷
  known-statistic
    "collaborative-professional-learning-practicum-2008"
    interviewSample
    9
    "centre director/staff interviews"
    "Brown & Danaher 2008, formal project"
    "Stakeholder interview count; not a population estimate."
  ∷
  known-statistic
    "collaborative-professional-learning-practicum-2008"
    contextualCount
    15
    "days professional experience for first-year students"
    "Brown & Danaher 2008, practicum design"
    "Placement duration; not a participant or exposure-effect estimate."
  ∷
  known-statistic
    "collaborative-professional-learning-practicum-2008"
    analyticCategoryCount
    4
    "main analytic issues"
    "Brown & Danaher 2008, findings"
    "Four selected analytic issues; not four independent outcomes."
  ∷
  known-statistic
    "collaborative-professional-learning-practicum-2008"
    analyticCategoryCount
    5
    "strategies emerging from findings"
    "Brown & Danaher 2008, findings"
    "Five practice strategies; not five tested effects."
  ∷
  known-statistic
    "collaborative-professional-learning-practicum-2008"
    percentageMetric
    25
    "percent requiring serious debriefing in 2005"
    "Brown & Danaher 2008, course comparison"
    "Source-reported descriptive course percentage; not a causal effect."
  ∷
  known-statistic
    "collaborative-professional-learning-practicum-2008"
    percentageMetric
    6
    "percent at risk or failed in 2005"
    "Brown & Danaher 2008, course comparison"
    "Source-reported descriptive course percentage; denominator and category are source-specific."
  ∷
  known-statistic
    "collaborative-professional-learning-practicum-2008"
    percentageMetric
    10
    "percent requiring debriefing after revision"
    "Brown & Danaher 2008, revised course comparison"
    "Source-reported descriptive course percentage; not a transportable implementation effect."
  ∷
  known-statistic
    "collaborative-professional-learning-practicum-2008"
    percentageMetric
    1
    "percent failed after revision"
    "Brown & Danaher 2008, revised course comparison"
    "Source-reported descriptive course percentage; not evidence of causation."
  ∷
  known-statistic
    "collaborative-professional-learning-practicum-2008"
    percentageMetric
    3
    "percent at risk after revision"
    "Brown & Danaher 2008, revised course comparison"
    "Source-reported descriptive course percentage; not a universal risk estimate."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    participantSample
    84
    "final-year pre-service teachers"
    "Brown 2008, method"
    "Overall questionnaire sample; source-specific and not a measure of child-protection outcomes."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    percentageMetric
    76
    "percent Bachelor of Education participants"
    "Brown 2008, participant profile"
    "Composition percentage; not an outcome."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    percentageMetric
    24
    "percent Early Childhood participants"
    "Brown 2008, participant profile"
    "Composition percentage; not an outcome."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    percentageMetric
    85
    "percent female participants"
    "Brown 2008, participant profile"
    "Composition percentage; not an outcome or gender generalisation."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    instrumentItemCount
    5
    "forced-choice reporting-responsibility questions"
    "Brown 2008, questionnaire"
    "Instrument item count; not five independent effects."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    instrumentItemCount
    3
    "questionnaire sections"
    "Brown 2008, questionnaire"
    "Three sections: knowledge, perceived responsibility and reporting responsibility."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    analyticCategoryCount
    4
    "abuse types represented"
    "Brown 2008, questionnaire"
    "Physical, emotional, sexual and neglect categories; not prevalence estimates."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    contextualCount
    5
    "Likert response points"
    "Brown 2008, questionnaire"
    "Scale structure; not five levels of protection competence."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    percentageMetric
    87
    "percent defining abuse as behaviour"
    "Brown 2008, results"
    "Reported response percentage; rounded source value, not a population estimate."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    percentageMetric
    29
    "percent identifying all four abuse types"
    "Brown 2008, results"
    "Reported response percentage; not demonstrated professional competence."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    percentageMetric
    67
    "percent knowing reporting obligations"
    "Brown 2008, results"
    "Reported response percentage; knowledge is not enacted protection performance."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    percentageMetric
    96
    "percent willing to involve others"
    "Brown 2008, results"
    "Reported response percentage; willingness is not observed action."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    percentageMetric
    88
    "percent identifying barriers"
    "Brown 2008, results"
    "Reported response percentage; source-specific perception measure."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    percentageMetric
    58
    "percent unsure or needing verification"
    "Brown 2008, results"
    "Reported response percentage; not an institutional competence estimate."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    percentageMetric
    40
    "percent moderately confident"
    "Brown 2008, results"
    "Reported confidence percentage; confidence is not demonstrated knowledge."
  ∷
  known-statistic
    "pre-service-child-protection-understandings-2008"
    percentageMetric
    15
    "percent saying degree prepared them"
    "Brown 2008, results"
    "Reported preparation perception; not evidence of actual preparedness."
  ∷
  known-statistic
    "institutional-pedagogy-journey-2013"
    contextualCount
    7
    "years covered by the institutional journey"
    "Producing Pedagogy 2013, chapter framing"
    "Longitudinal scope; not seven participants or seven effects."
  ∷
  known-statistic
    "institutional-pedagogy-journey-2013"
    reviewedStudyCount
    3
    "research projects contributing to the journey"
    "Producing Pedagogy 2013, chapter framing"
    "Book-level project count explicitly used to structure the journey; not three independent causal tests."
  ∷
  known-statistic
    "institutional-pedagogy-journey-2013"
    analyticCategoryCount
    5
    "pedagogical principles"
    "Producing Pedagogy 2013, framework"
    "Five principles organising the institutional pedagogy."
  ∷
  known-statistic
    "five-principles-pedagogy-review-2013"
    analyticCategoryCount
    5
    "pedagogical principles reviewed"
    "Producing Pedagogy 2013, chapter framing"
    "Five reviewed principles; not five measured outcomes."
  ∷
  known-statistic
    "principles-to-practice-learning-2013"
    analyticCategoryCount
    5
    "pedagogical principles examined"
    "Producing Pedagogy 2013, chapter framing"
    "Five principles used as the source's analytic frame; not five causal predictors."
  ∷
  known-statistic
    "student-learning-experiences-five-principles-2013"
    analyticCategoryCount
    5
    "pedagogical principles examined"
    "Producing Pedagogy 2013, chapter framing"
    "Five principles used to organise student-experience analysis; not five effects."
  ∷
  known-statistic
    "student-context-pedagogy-2013"
    analyticCategoryCount
    5
    "pedagogical principles in the student-context analysis"
    "Producing Pedagogy 2013, chapter framing"
    "Five principles provide the source frame; context remains non-reducible to the categories."
  ∷
  known-statistic
    "staff-perspectives-five-principles-2013"
    analyticCategoryCount
    5
    "pedagogical principles rated"
    "Producing Pedagogy 2013, chapter framing"
    "Five principles in the staff perspective instrument; not five causal effects."
  ∷
  known-statistic
    "staff-perspectives-five-principles-2013"
    contextualCount
    3
    "staff rating dimensions"
    "Producing Pedagogy 2013, staff survey description"
    "Importance, frequency of use and perceived value are analytic dimensions, not outcomes."
  ∷
  known-statistic
    "salt-fellowship-learning-2013"
    studyPhaseCount
    1
    "SALT fellowship phase"
    "Producing Pedagogy 2013, chapter framing"
    "One fellowship phase; developmental learning is not a measured institutional effect."
  ∷
  known-statistic
    "sustainability-flexibility-pedagogy-2013"
    analyticCategoryCount
    2
    "pedagogical principles interpreted"
    "Producing Pedagogy 2013, chapter framing"
    "Sustainability and flexibility are two distinct principles, not interchangeable labels."
  ∷
  known-statistic
    "sustainability-flexibility-pedagogy-2013"
    contextualCount
    2
    "data channels used"
    "Producing Pedagogy 2013, chapter framing"
    "Staff survey and international-academic focus-group data channels; not two participant samples."
  ∷
  known-statistic
    "responsive-agile-institutional-pedagogy-2013"
    analyticCategoryCount
    5
    "pedagogical principles revisited"
    "Producing Pedagogy 2013, chapter framing"
    "Five principles are revisited theoretically; anticipation is not realised-effect evidence."
  ∷
  known-statistic
    "responsive-agile-institutional-pedagogy-2013"
    contextualCount
    2
    "survey cohorts considered"
    "Producing Pedagogy 2013, chapter framing"
    "Student and staff survey cohorts; participant denominators remain source-extraction pending."
  ∷ []

_++_ : List KnownStatistic → List KnownStatistic → List KnownStatistic
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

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
  ++ additionalKnownStatistics

knownStatisticCount : Nat
knownStatisticCount = 118

knownStatisticCountIsOneHundredEighteen : knownStatisticCount ≡ 118
knownStatisticCountIsOneHundredEighteen = refl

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
  "One hundred and eighteen explicit numerical/model/reach/context/reference/structure receipts are now present in the repository after checking four additional empirical papers. These receipts span the earlier tranches plus the fourth and fifth 20-source tranches. They include course/site scope, qualitative interviews, survey responses, LMS analytic panels, and source-reported descriptive percentages. Conceptual, methodological and synthesis sources are represented by verified structural counts where available and by explicit extraction-pending surfaces otherwise. This is not a paper count, and no missing values, effects, intervals, p-values, denominators or model parameters are inferred."
