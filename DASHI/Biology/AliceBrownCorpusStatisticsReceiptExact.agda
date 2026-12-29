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
  "online-teacher-education-support-strategies-2026"
  participantSample
  584
  "pre-service-teacher responses"
  "EducationCorpusSourceRegistry.onlineSupportStrategiesPaper"
  "Five support themes are source-reported; n=584 is not an intervention effect estimate."

parentalFear24 : KnownStatistic
parentalFear24 = known-statistic
  "parental-fear-independent-mobility-2013"
  interviewSample
  24
  "parent interviews"
  "EducationCorpusSourceRegistry.parentalFearIndependentMobilityPaper"
  "Qualitative situated sample; not prevalence or a causal population estimate."

advocacyAllyship10 : KnownStatistic
advocacyAllyship10 = known-statistic
  "advocacy-allyship-distinction-2024"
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

knownStatistics : List KnownStatistic
knownStatistics =
  onlineSupport584 ∷ parentalFear24 ∷ advocacyAllyship10
  ∷ healthyKidsAttendance538
  ∷ aiFeedbackTraining383 ∷ aiFeedbackEvaluation311 ∷ aiFeedbackAccuracy76
  ∷ []

knownStatisticCount : Nat
knownStatisticCount = 7

knownStatisticCountIsSeven : knownStatisticCount ≡ 7
knownStatisticCountIsSeven = refl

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
  "Seven explicit numerical/model/reach receipts are now present in the repository after checking the AJET AI paper. This is not a count of papers with statistics; no missing values, effects, intervals, p-values, denominators or model parameters are inferred for the remaining corpus."
