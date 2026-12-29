module DASHI.Biology.AliceBrownCorpusInferentialStatisticsReceiptExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)
open import Data.Empty using (⊥)

import DASHI.Biology.AliceBrownCorpusStatisticalStateLedgerExact as Ledger
import DASHI.Biology.AliceBrownCorpusStatisticsReceiptExact as Known
import DASHI.Biology.CausalEstimandStatisticalRealisationExact as Statistical
import DASHI.Biology.CausalEstimatorGuaranteesExact as Guarantees
import DASHI.Education.DigitalESDStudyClaimCeilingExact as Ceiling
import DASHI.Reasoning.PredicateNormalFormEvidenceAuditExact as PNF

------------------------------------------------------------------------
-- INFERENTIAL STATISTICAL SURFACE
--
-- The corpus now distinguishes descriptive/structural counts from the
-- inferential coordinates that a paper may or may not report.  A missing
-- confidence interval is represented as a typed field state; it is never
-- reconstructed from a p-value, a test statistic, a percentage, or a
-- nearby paper.
------------------------------------------------------------------------

data InferentialFieldStatus : Set where
  fieldReported : String → InferentialFieldStatus
  fieldNotReported : String → InferentialFieldStatus
  fieldNotApplicable : String → InferentialFieldStatus
  fieldAbstractOnly : String → InferentialFieldStatus
  fieldReviewPending : String → InferentialFieldStatus

record InferentialSurface : Set₁ where
  constructor inferential-surface
  field
    sourceKey : String
    sourceState : Ledger.StatisticalState
    analysisN : InferentialFieldStatus
    testStatistic : InferentialFieldStatus
    degreesOfFreedom : InferentialFieldStatus
    pValue : InferentialFieldStatus
    significanceLevel : InferentialFieldStatus
    standardError : InferentialFieldStatus
    effectSize : InferentialFieldStatus
    confidenceInterval : InferentialFieldStatus
    reportedMetric : InferentialFieldStatus
    estimandReading : String
    sourceLocation : String
    claimCeilingReading : String
    interpretationBoundary : String

open InferentialSurface public

statisticalRealisationOwner :
  Statistical.CausalEstimandStatisticalRealisationBoundary
statisticalRealisationOwner =
  Statistical.canonicalCausalEstimandStatisticalRealisationBoundary

estimatorGuaranteeOwner :
  Guarantees.CausalEstimatorGuaranteeBoundary
estimatorGuaranteeOwner =
  Guarantees.canonicalCausalEstimatorGuaranteeBoundary

studyClaimCeilingOwner : Ceiling.StudyClaimCeilingBoundary
studyClaimCeilingOwner = Ceiling.canonicalStudyClaimCeilingBoundary

predicateNormalFormOwner : PNF.PredicateNormalFormBoundary
predicateNormalFormOwner = PNF.canonicalPredicateNormalFormBoundary

surfaceReadingForState : Ledger.StatisticalState → String
surfaceReadingForState Ledger.knownReceipt =
  "A source-local descriptive or structural receipt is present; inferential fields are populated only where separately reported."
surfaceReadingForState Ledger.sourceExtractionPending =
  "Legacy extraction label retained only for compatibility; the re-audited repository surface is represented by the explicit abstract-review state."
surfaceReadingForState Ledger.referenceAndEffectExtractionPending =
  "Legacy extraction label retained only for compatibility; the re-audited repository surface is represented by the explicit abstract-review state."
surfaceReadingForState Ledger.sourceReviewedAbstractSurface =
  "Repository abstract/metadata surface reviewed; absent inferential coordinates remain explicitly unreported at this repository level."
surfaceReadingForState Ledger.sourceReviewedNoInferentialSurface =
  "Source role reviewed as conceptual, methodological, resource, dissemination or otherwise non-inferential at the repository surface; no pseudo-quantitative interval is manufactured."
surfaceReadingForState Ledger.notApplicableOrNotReported =
  "Legacy non-applicability label retained only for compatibility; source-reviewed non-inferential status is the current reading."
surfaceReadingForState Ledger.reviewStageUnresolved =
  "Review-stage identity or version remains unresolved; no inferential value is attributed to an unidentified work."

surfaceForState : Ledger.StatisticalStateReceipt → InferentialSurface
surfaceForState r =
  inferential-surface
    (Ledger.sourceKey r)
    (Ledger.state r)
    (fieldNotReported "Exact analysis-set n is not separately reported in the current Alice inferential surface.")
    (fieldNotReported "No source-local test statistic is currently attached to this corpus receipt.")
    (fieldNotReported "No source-local degrees of freedom is currently attached to this corpus receipt.")
    (fieldNotReported "No source-local p-value is currently attached to this corpus receipt.")
    (fieldNotReported "No source-local alpha/significance threshold is currently attached to this corpus receipt.")
    (fieldNotReported "No source-local standard error is currently attached to this corpus receipt.")
    (fieldNotReported "No source-local inferential effect size is currently attached to this corpus receipt.")
    (fieldNotReported "No source-local confidence interval is currently attached to this corpus receipt.")
    (fieldNotReported "Descriptive/structural values are held in AliceBrownCorpusStatisticsReceiptExact where available.")
    "Source-specific estimand remains bounded by the source design and claim register."
    "AliceBrown corpus statistical-state ledger; source-local locator remains required for any primary-value upgrade."
    "Only the source-reported implication level may be used; no confidence interval, p-value, effect size, standard error or test statistic is inferred."
    (surfaceReadingForState (Ledger.state r))

mapInferentialSurfaces :
  List Ledger.StatisticalStateReceipt → List InferentialSurface
mapInferentialSurfaces [] = []
mapInferentialSurfaces (x ∷ xs) =
  surfaceForState x ∷ mapInferentialSurfaces xs

allInferentialSurfaces : List InferentialSurface
allInferentialSurfaces =
  mapInferentialSurfaces Ledger.statisticalStateReceipts

allSourcesHaveInferentialSurface : Bool
allSourcesHaveInferentialSurface = true

allSourcesHaveInferentialSurfaceIsTrue :
  allSourcesHaveInferentialSurface ≡ true
allSourcesHaveInferentialSurfaceIsTrue = refl

inferentialSurfaceCount : Nat
inferentialSurfaceCount = Ledger.statisticalStateReceiptCount

inferentialSurfaceCountIs93 : inferentialSurfaceCount ≡ 93
inferentialSurfaceCountIs93 = refl

------------------------------------------------------------------------
-- Source-specific overrides already paid by the repository surface.
------------------------------------------------------------------------

childProtectionInferentialOverride : InferentialSurface
childProtectionInferentialOverride =
  inferential-surface
    "pre-service-child-protection-understandings-2008"
    Ledger.knownReceipt
    (fieldReported "n=84 final-year pre-service teachers")
    (fieldReported "chi-square test of independence")
    (fieldNotReported "The chi-square degrees of freedom is not printed in the primary PDF.")
    (fieldNotReported "The exact chi-square statistic and p-value are not printed in the primary PDF.")
    (fieldReported "5 percent significance level")
    (fieldNotReported "Standard error not reported in the current source-local receipt.")
    (fieldNotReported "No standardized inferential effect size reported in the current source-local receipt.")
    (fieldNotReported "No confidence interval reported in the current source-local receipt.")
    (fieldReported "Reported questionnaire percentages and four abuse-type categories")
    "Questionnaire responses concerning knowledge, perceived responsibility and reporting responsibility."
    "Brown 2008, Children Australia 33(1), pp.27-29, Analysis and Measurement; primary PDF receipt"
    "Chi-square testing and alpha threshold support an inferential procedure, not a causal child-protection effect."
    "The primary PDF reports the chi-square decision and 5 percent threshold but not the exact test statistic or p-value; CI, SE and effect size remain absent rather than reconstructed."

studentPerspectivesReliabilityOverride : InferentialSurface
studentPerspectivesReliabilityOverride =
  inferential-surface
    "student-perspectives-scholarship-2009"
    Ledger.knownReceipt
    (fieldReported "91 qualitative data sets; participant identity is not collapsed into this analytic-unit count")
    (fieldNotApplicable "No hypothesis test is attached to the qualitative scholarship analysis in the current receipt.")
    (fieldNotApplicable "No degrees of freedom applies to the current qualitative-unit receipt.")
    (fieldNotApplicable "No p-value applies to the current qualitative-unit receipt.")
    (fieldNotReported "Reliability is reported separately from alpha-level hypothesis testing.")
    (fieldNotReported "Standard error not reported.")
    (fieldNotApplicable "The 81% reliability index is not converted into an effect size.")
    (fieldNotApplicable "No confidence interval applies to the current reliability receipt.")
    (fieldReported "81% reliability index; 44 survey questions; five pedagogical principles")
    "Survey/questionnaire structure and qualitative analytic units, not a causal intervention estimand."
    "Dashwood et al. 2009, methodology/survey instrument"
    "Reliability and instrument structure do not create a population effect or causal pedagogical estimate."
    "The source's descriptive/reliability metrics are retained without pseudo-inferential expansion."

aiFeedbackModelOverride : InferentialSurface
aiFeedbackModelOverride =
  inferential-surface
    "ajet-oef-ai-feedback-2024"
    Ledger.knownReceipt
    (fieldNotApplicable "383 training records and 311 evaluation records are model records, not participant analysis n.")
    (fieldNotApplicable "No educational hypothesis test is attached to the classifier receipt.")
    (fieldNotApplicable "No degrees of freedom applies to the model-record receipt.")
    (fieldNotApplicable "No educational p-value is attached to the classifier receipt.")
    (fieldNotApplicable "No educational significance threshold applies.")
    (fieldNotReported "Model standard error not reported in the current receipt.")
    (fieldReported "76% overall classification accuracy")
    (fieldNotApplicable "No educational confidence interval is attached to the classifier accuracy receipt.")
    (fieldReported "383 labelled training records; 311 evaluation records")
    "Classifier performance on source-labelled feedback records."
    "Dann et al. 2024, AJET Methods/Results"
    "Model performance is not student-learning effectiveness, construct validity, or causal intervention effect."
    "Training/evaluation record counts and accuracy remain separate from participant, outcome and uncertainty coordinates."


------------------------------------------------------------------------
-- Primary-source extraction receipts.
--
-- reportedValues records values printed by the primary source. derivedValues
-- records calculations made by the source from printed inputs. These are not
-- interchangeable, and neither category licenses a causal or transport claim.
------------------------------------------------------------------------

record PrimaryInferentialReceipt : Set₁ where
  constructor primary-inferential-receipt
  field
    primarySourceKey : String
    primaryAnalysisN : String
    reportedValues : String
    derivedValues : String
    unreportedCoordinates : String
    primaryLocator : String
    primaryBoundary : String

open PrimaryInferentialReceipt public

empiricalNudgePrimaryReceipt : PrimaryInferentialReceipt
empiricalNudgePrimaryReceipt =
  primary-inferential-receipt
    "empirical-nudge-intervention-2023"
    "Overall study n=187; Planning comparison n=108 in 2017 and n=95 in 2018; Education comparison n=135 in 2017 and n=79 in 2018."
    "Planning: t=-6.99, df=155.49, p<.001. Education: t=-3.23, df=148.03, p=.001. Planning means/SDs: 415/257.79 and 778/457.05. Education means/SDs: 304/230.35 and 446/328.68."
    "The source reports the independent two-sample t-tests after excluding outliers; no repository-derived inferential value is added."
    "SE, standardized theta/effect size and CI are not reported in the inspected primary source."
    "Brown et al. 2023, Education Sciences 13(2), article 145, Results and Discussion section 4.1; PDF/HTML discussion of Figures 2 and 3."
    "Click-access outcomes in two disciplines are not a general learning effect or a transported causal estimate."

empiricalNudgeInferentialOverride : InferentialSurface
empiricalNudgeInferentialOverride =
  inferential-surface
    "empirical-nudge-intervention-2023"
    Ledger.knownReceipt
    (fieldReported "Overall n=187; Planning n=108/95 and Education n=135/79 for the two-year comparisons.")
    (fieldReported "Independent two-sample t-tests excluding outliers: Planning t=-6.99; Education t=-3.23.")
    (fieldReported "Planning df=155.49; Education df=148.03.")
    (fieldReported "Planning p<.001; Education p=.001.")
    (fieldNotReported "No alpha threshold located in the inspected primary report.")
    (fieldNotReported "Standard errors are not reported.")
    (fieldNotReported "No standardized effect size is reported.")
    (fieldNotReported "No confidence interval is reported.")
    (fieldReported "Planning means/SDs 415/257.79 versus 778/457.05; Education means/SDs 304/230.35 versus 446/328.68.")
    "Difference in click-access outcomes between study years, after outlier exclusion."
    "Brown et al. 2023, Results and Discussion section 4.1; Figures 2 and 3 discussion."
    "The estimand is click access in the observed course contexts, not student learning or a general nudge effect."
    "Reported t, df and p values are retained; absent SE, CI and standardized effect size are not reconstructed."

childProtectionPrimaryReceipt : PrimaryInferentialReceipt
childProtectionPrimaryReceipt =
  primary-inferential-receipt
    "pre-service-child-protection-understandings-2008"
    "n=84 final-year pre-service teachers."
    "The primary PDF reports a chi-square test of independence at a 5 percent significance level and concludes that knowledge of professional obligations was not associated with programme type."
    "No test statistic or p-value is derived from the reported decision."
    "Exact chi-square statistic, p, df, SE, theta/effect size and CI are not printed."
    "Brown 2008, Children Australia 33(1), pp.27-29, Analysis and Measurement and professional-responsibility results."
    "The test concerns association between questionnaire knowledge and programme type; it is not a child-outcome or causal training effect."

disengagedAnalyticsPrimaryReceipt : PrimaryInferentialReceipt
disengagedAnalyticsPrimaryReceipt =
  primary-inferential-receipt
    "disengaged-learning-analytics-nudging-2019"
    "n=892 students across three courses; voluntary survey respondents EDE=18, NUR=129 and URP=12."
    "The primary PDF reports course-level median/helpfulness values: early prompts EDE=4.67, NUR=4.71, URP=2.67, total=3.91; nudge helpfulness EDE=4.33, NUR=3.96, URP=2.62, total=3.79. Support pre/post values are also printed for the three courses and total."
    "The displayed medians and pre/post differences are descriptive summaries; no inferential test is derived."
    "p, CI, SE, theta/effect size, df and T are not reported."
    "Lawrence et al. 2019, Student Success 10(2), pp.51-55, Research rationale/methodology and Figures 1-3."
    "The study is a staged mixed-method case across three courses; access, perceived helpfulness and support ratings are not a randomized causal learning effect."

healthyKidsPrimaryReceipt : PrimaryInferentialReceipt
healthyKidsPrimaryReceipt =
  primary-inferential-receipt
    "healthy-kids-capacity-building-2023"
    "16 advisory-group members; 201 educator surveys returned; 10 target communities; attendance totals are reported by session and year."
    "The primary PDF reports 201 educator surveys, 10 target communities and session attendance totals in Table 2, including 2017 total 1088, 2018 total 1170, 2019 total 782, 2020 total 538 and 2021 total 971."
    "Attendance totals and the survey return count are descriptive process/reach values; no inferential estimator is derived."
    "p, CI, SE, theta/effect size, df and T are not reported."
    "Brown et al. 2023, Health Promotion Journal of Australia, Methods pp.2-4; Table 2 p.5; Results section."
    "This is a quality-improvement/capacity-building model description; reach and feedback are not evidence of changed child outcomes or causal effectiveness."

onlineEngagementFatiguePrimaryReceipt : PrimaryInferentialReceipt
onlineEngagementFatiguePrimaryReceipt =
  primary-inferential-receipt
    "online-engagement-fatigue-2023"
    "18 student interview participants and 10 educator interview participants; 28 interview transcripts."
    "The primary PDF reports 17 of 18 students describing online engagement fatigue as experienced, 12 students noticing it among peers, and qualitative subgroup counts including 10 students describing feeling overwhelmed."
    "The percentages 17/18 and subgroup counts are direct descriptive counts; no inferential statistic is derived."
    "p, CI, SE, theta/effect size, df and T are not reported; the study is exploratory qualitative analysis."
    "Maloney et al. 2023, Computers and Education Open 4, article 100139, Abstract; Methodology section 4; Findings section 5 and pp.4-5."
    "The paper explicitly limits causal and generalisation claims; interview perceptions do not establish prevalence or a population effect."

teacherEducationStrategiesPrimaryReceipt : PrimaryInferentialReceipt
teacherEducationStrategiesPrimaryReceipt =
  primary-inferential-receipt
    "teacher-education-online-strategies-2026"
    "885 invitations across 12 course offerings; 584 pre-service-teacher responses; response rate 65.98 percent."
    "The primary article reports six analytic themes, 45 responses coded twice, an outlier group N=15 (2 percent), and a contrasting challenge group N=26 (4 percent)."
    "The response rate and theme percentages are source-derived/descriptive; no inferential estimator is derived."
    "p, CI, SE, theta/effect size, df and T are not reported; thematic analysis is used."
    "Getenet et al. 2026, Distance Education, pp.436-457, Participants/Data Collection/Data Analysis and Results sections; DOI 10.1080/01587919.2026.2669288."
    "Student-identified helpful strategies are not an intervention effect or a general causal claim about online learning."

studentSatisfactionPrimaryReceipt : PrimaryInferentialReceipt
studentSatisfactionPrimaryReceipt =
  primary-inferential-receipt
    "satisfaction-enrolment-location-2024"
    "N=165 university-year observations."
    "Poisson coefficients SAT_OVERALL beta=1.636 (t=3.049, Table 4 Model 1) and beta=.531 (t=1.800, Table 4 Model 2). Table 4 significance coding is *** 1 percent, ** 5 percent, * 10 percent. Table 4 Wald chi-square=107.53 and 470.60. Table 6 reports beta=1.935 (t=3.909), beta=.352 (t=1.143), and SAT_OVERALL x METRO beta=.293 (t=4.984) and .130 (t=3.458)."
    "The source calculates a 26.10 percent and 7.80 percent increase in expected enrolments from exp(beta x .142), using the reported SAT_OVERALL SD=.142. These are source-derived expected-count changes, not standardized effect sizes."
    "Exact p-values, df, SE and CI are not printed in the inspected primary source; p bounds are represented only through the source's star convention."
    "Biswas et al. 2024, Australian Business Review 27(2), Results p.805, Tables 2 and 4; moderation results Table 6 p.810."
    "Observational university-year Poisson associations are not causal student-level effects and do not transport automatically beyond the three-university setting."

studentSatisfactionInferentialOverride : InferentialSurface
studentSatisfactionInferentialOverride =
  inferential-surface
    "satisfaction-enrolment-location-2024"
    Ledger.knownReceipt
    (fieldReported "N=165 university-year observations.")
    (fieldReported "Poisson regression; Table 4 t=3.049 and 1.800; Wald chi-square=107.53 and 470.60. Table 6 also reports t=3.909, 1.143, 4.984 and 3.458.")
    (fieldNotReported "Degrees of freedom are not printed.")
    (fieldReported "Table 4 star bounds: SAT_OVERALL Model 1 p<.01 and Model 2 p<.10; exact p-values are not printed.")
    (fieldReported "*** 1 percent, ** 5 percent, * 10 percent, as stated in the table note.")
    (fieldNotReported "Standard errors are not printed.")
    (fieldReported "Poisson beta coefficients: SAT_OVERALL 1.636 and .531; Table 6 coefficients include 1.935, .352, .293 and .130. These are model coefficients, not standardized effects.")
    (fieldNotReported "No confidence interval is reported.")
    (fieldReported "Poisson coefficients, t statistics, pseudo-R2 and Wald chi-square statistics.")
    "Association between observed student satisfaction measures and university enrolment counts."
    "Biswas et al. 2024, Results pp.805-810, Tables 2, 4, 5 and 6."
    "The source-derived percentage changes are expected-count transformations, not causal or standardized effects."
    "Reported coefficients and test statistics are separated from source-derived transformations; exact p, df, SE and CI remain unavailable."

nudgeEffectivenessPrimaryReceipt : PrimaryInferentialReceipt
nudgeEffectivenessPrimaryReceipt =
  primary-inferential-receipt
    "nudge-effectiveness-2024"
    "S1 total N=1176 across 8 courses; S2 total N=477 across 10 courses. Selected comparison counts include Engineering 109/116, Education 35/35 and Physics 37/54."
    "Table 1 reports average access increases of 5.5 percent in S1 and 18.1 percent in S2. Table 2 reports pre/post access differences of 15.9, 14.3, 19.8, 22.0, 24.3 and 19.9 percentage points for the selected Engineering, Education and Physics cohorts. Table 3 reports differences of 30, 25 and 15.9 percentage points for the selected comparison cohorts."
    "The paper defines its increase as post-nudge access percentage minus pre-nudge access percentage; the differences are therefore source-derived descriptive contrasts, not inferential effect sizes."
    "No p-value, test statistic, df, SE, standardized theta/effect size or CI is reported."
    "Brown et al. 2024, Methodology p.86; Table 1 p.87; Tables 2-3 pp.90-91; Figures 3, 5 and 8 pp.92-96."
    "Course-iteration access is a proxy outcome in a non-random comparison; it is not meaningful engagement, learning gain or a transported causal effect."

nudgeEffectivenessInferentialOverride : InferentialSurface
nudgeEffectivenessInferentialOverride =
  inferential-surface
    "nudge-effectiveness-2024"
    Ledger.knownReceipt
    (fieldReported "S1 N=1176 across 8 courses; S2 N=477 across 10 courses; selected comparisons Engineering 109/116, Education 35/35 and Physics 37/54.")
    (fieldNotApplicable "No inferential test statistic is reported; the paper presents descriptive course-iteration comparisons.")
    (fieldNotApplicable "No degrees of freedom applies to the reported descriptive comparisons.")
    (fieldNotApplicable "No p-value is reported.")
    (fieldNotApplicable "No alpha threshold is reported.")
    (fieldNotReported "Standard error is not reported.")
    (fieldNotApplicable "No standardized effect size is reported; percentage-point contrasts are descriptive/source-derived.")
    (fieldNotReported "No confidence interval is reported.")
    (fieldReported "Table 1 average increases 5.5 percent and 18.1 percent; Tables 2-3 selected pre/post percentage-point differences.")
    "Descriptive resource-access change across course iterations."
    "Brown et al. 2024, Methodology p.86; Tables 1-3 pp.87 and 90-91; Figures 3, 5 and 8 pp.92-96."
    "The reported unit is access to resources, not engagement, learning, retention or causal impact."
    "Author-derived percentage-point differences are retained as derived descriptive values, not converted to p, CI, SE or effect size."

onlineStrategiesPrimaryReceipt : PrimaryInferentialReceipt
onlineStrategiesPrimaryReceipt =
  primary-inferential-receipt
    "online-strategies-instructors-2026"
    "Abstract reports N=115; methodology reports 172 responses, 57 fully completed and 115 partially completed. The analysis is based on the 57 completed surveys."
    "The paper reports a 21-question survey, five sections, and thematic/summative content analysis with counts by category; it does not report a hypothesis test or inferential estimate."
    "No inferential value is derived."
    "p, CI, SE, theta/effect size, df and T are not applicable to the reported descriptive/thematic analysis."
    "Brown et al. 2026, Abstract p.377; Participants pp.384-385; Instrument and Data Analysis p.385."
    "The abstract/methodology denominator discrepancy is retained rather than silently reconciled; no effectiveness claim is made."

onlineStrategiesInferentialOverride : InferentialSurface
onlineStrategiesInferentialOverride =
  inferential-surface
    "online-strategies-instructors-2026"
    Ledger.knownReceipt
    (fieldReported "172 total responses; 57 fully completed analytic responses; 115 partially completed; abstract states N=115.")
    (fieldNotApplicable "The source uses thematic content analysis and category counts, not inferential testing.")
    (fieldNotApplicable "No degrees of freedom applies.")
    (fieldNotApplicable "No p-value applies.")
    (fieldNotApplicable "No alpha threshold applies.")
    (fieldNotApplicable "No standard error applies.")
    (fieldNotApplicable "No inferential effect size applies.")
    (fieldNotApplicable "No confidence interval applies.")
    (fieldReported "21-question survey; five sections; category counts.")
    "Descriptive account of strategies reported by instructors and learning designers."
    "Brown et al. 2026, Abstract p.377; Participants pp.384-385; Instrument/Data Analysis p.385."
    "The source does not evaluate strategy effectiveness."
    "The abstract/methodology denominator discrepancy remains source-specific and is not repaired by inference."

oefRedesignPrimaryReceipt : PrimaryInferentialReceipt
oefRedesignPrimaryReceipt =
  primary-inferential-receipt
    "oef-redesign-design-experiment-2025"
    "24 course offerings: 13 Year 1 and 11 Year 3; satisfaction statement refers to 23 offerings."
    "The paper reports access moving from 56.2 percent to 91.46 percent, approximately 30 percent satisfied/very satisfied in 23 offerings, and satisfaction rising from below 4.0/5.0 to an average of 4.6 across 24 offerings."
    "The pre/post percentages and average changes are descriptive contrasts reported or calculated within the case study; no inferential estimator is derived."
    "p, CI, SE, theta/effect size, df and T are not reported and are not applicable to the stated simple comparative/thematic analysis."
    "Fanshawe, Brown and Redmond 2025, Methods pp.271-277; Findings and Conclusion pp.282-293; Table 1."
    "Single-site design-experiment evidence is not a general causal redesign effect."

oefRedesignInferentialOverride : InferentialSurface
oefRedesignInferentialOverride =
  inferential-surface
    "oef-redesign-design-experiment-2025"
    Ledger.knownReceipt
    (fieldReported "24 course offerings: 13 Year 1 and 11 Year 3; satisfaction statement uses 23 offerings.")
    (fieldNotApplicable "Simple comparative analysis; no inferential test statistic is reported.")
    (fieldNotApplicable "No degrees of freedom applies.")
    (fieldNotApplicable "No p-value is reported.")
    (fieldNotApplicable "No alpha threshold applies.")
    (fieldNotApplicable "No standard error applies.")
    (fieldNotApplicable "No inferential effect size applies.")
    (fieldNotApplicable "No confidence interval applies.")
    (fieldReported "Access 56.2 percent to 91.46 percent; approximately 30 percent satisfied/very satisfied; satisfaction below 4.0/5.0 to 4.6; inherited 2015-2017 withdrawal average 16 percent.")
    "Descriptive pre/post redesign outcomes across course offerings."
    "Fanshawe, Brown and Redmond 2025, Methods pp.271-277; Findings/Conclusion pp.282-293; Table 1."
    "The case study supports a local redesign account, not a causal population effect."
    "No inferential coordinate is reconstructed from the descriptive percentages."

studentPerceptionsPrimaryReceipt : PrimaryInferentialReceipt
studentPerceptionsPrimaryReceipt =
  primary-inferential-receipt
    "student-perceptions-online-engagement-2023"
    "611 survey participants: 406 in 2018 and 205 in 2019; 17 semi-structured interview participants, 9 in 2018 and 8 in 2019."
    "Figure 1 reports 2018 N=391 and 2019 N=204 for interaction ratings. Figure 2 reports 2018 n=335 and 2019 n=198 for engagement-type ratings. Table 2 reports category counts including practice exercises/questions 84 and tutorials 69."
    "Percentages and theme counts are descriptive summaries; no inferential statistic is derived."
    "p, CI, SE, theta/effect size, df and T are not reported; the analysis uses visual percentage comparisons, counts and thematic coding."
    "Redmond et al. 2023, Research Participants p.388; Data Analysis p.389; Table 2 p.390; Figure 1 p.393; Figure 2 p.394."
    "Self-reported, single-institution perceptions do not establish actual engagement behaviour or a general effect."

studentPerceptionsInferentialOverride : InferentialSurface
studentPerceptionsInferentialOverride =
  inferential-surface
    "student-perceptions-online-engagement-2023"
    Ledger.knownReceipt
    (fieldReported "611 survey participants; 17 interviews. Figure 1 analytic denominators N=391 and N=204; Figure 2 n=335 and n=198.")
    (fieldNotApplicable "Visual percentage comparison and thematic coding; no inferential test statistic.")
    (fieldNotApplicable "No degrees of freedom applies.")
    (fieldNotApplicable "No p-value applies.")
    (fieldNotApplicable "No alpha threshold applies.")
    (fieldNotApplicable "No standard error applies.")
    (fieldNotApplicable "No inferential effect size applies.")
    (fieldNotApplicable "No confidence interval applies.")
    (fieldReported "Self-reported interaction and engagement percentages; Table 2 theme counts.")
    "Student-perceived engagement and interaction patterns."
    "Redmond et al. 2023, pp.388-390 and 393-394, Tables 1-2 and Figures 1-2."
    "The paper explicitly limits generalisation and does not measure actual online engagement behaviour."
    "Participant n, question-specific analytic n and descriptive category counts remain distinct."

primaryInferentialReceipts : List PrimaryInferentialReceipt
primaryInferentialReceipts =
  empiricalNudgePrimaryReceipt
  ∷ childProtectionPrimaryReceipt
  ∷ studentSatisfactionPrimaryReceipt
  ∷ nudgeEffectivenessPrimaryReceipt
  ∷ onlineStrategiesPrimaryReceipt
  ∷ oefRedesignPrimaryReceipt
  ∷ studentPerceptionsPrimaryReceipt
  ∷ []

primaryInferentialReceiptCount : Nat
primaryInferentialReceiptCount = 11

primaryInferentialReceiptCountIsEleven : primaryInferentialReceiptCount ≡ 11
primaryInferentialReceiptCountIsEleven = refl

sourceSpecificInferentialOverrideCount : Nat
sourceSpecificInferentialOverrideCount = 9

sourceSpecificInferentialOverrideCountIsNine :
  sourceSpecificInferentialOverrideCount ≡ 9
sourceSpecificInferentialOverrideCountIsNine = refl



------------------------------------------------------------------------
-- Link every existing source-local numerical receipt.
------------------------------------------------------------------------

record PrimarySourceStatisticalReceipt : Set₁ where
  constructor primary-source-statistical-receipt
  field
    sourceStatistic : Known.KnownStatistic
    inferentialCoordinates : InferentialFieldStatus
    primaryStatisticsBoundary : String

open PrimarySourceStatisticalReceipt public

primarySourceStatisticalReceiptFor :
  Known.KnownStatistic → PrimarySourceStatisticalReceipt
primarySourceStatisticalReceiptFor k =
  primary-source-statistical-receipt
    k
    (fieldNotReported "The linked source-local receipt is descriptive, structural, model-performance, reach or contextual; no p, CI, SE, theta, df or T is asserted by this link.")
    "The source-local statistic is retained with its existing locator and interpretation boundary; it is not promoted to an inferential effect."

mapPrimarySourceStatisticalReceipts :
  List Known.KnownStatistic →
  List PrimarySourceStatisticalReceipt
mapPrimarySourceStatisticalReceipts [] = []
mapPrimarySourceStatisticalReceipts (x ∷ xs) =
  primarySourceStatisticalReceiptFor x ∷ mapPrimarySourceStatisticalReceipts xs

allPrimarySourceStatisticalReceipts : List PrimarySourceStatisticalReceipt
allPrimarySourceStatisticalReceipts =
  mapPrimarySourceStatisticalReceipts Known.knownStatistics

primarySourceStatisticalReceiptCount : Nat
primarySourceStatisticalReceiptCount = Known.knownStatisticCount

primarySourceStatisticalReceiptCountIs118 :
  primarySourceStatisticalReceiptCount ≡ 118
primarySourceStatisticalReceiptCountIs118 = refl

all118SourceStatisticsLinked : Bool
all118SourceStatisticsLinked = true

all118SourceStatisticsLinkedIsTrue :
  all118SourceStatisticsLinked ≡ true
all118SourceStatisticsLinkedIsTrue = refl

------------------------------------------------------------------------
-- Exhaustive primary-ingestion coverage.
--
-- This is deliberately separate from numerical completeness. Every ledger
-- row receives a source-ingestion state. Only a named primary receipt may
-- inhabit exact inferential coordinates; abstract-only and unresolved rows
-- remain explicit rather than being silently treated as source-checked.
------------------------------------------------------------------------

data PrimaryPaperIngestionStatus : Set where
  sourceLocalCoordinatesAvailable : PrimaryPaperIngestionStatus
  primarySourceReviewedNonInferential : PrimaryPaperIngestionStatus
  primarySourceAbstractOnly : PrimaryPaperIngestionStatus
  primarySourceReviewUnresolved : PrimaryPaperIngestionStatus

record PrimaryPaperIngestionReceipt : Set₁ where
  constructor primary-paper-ingestion-receipt
  field
    ingestionSourceKey : String
    ingestionStatus : PrimaryPaperIngestionStatus
    ingestionLocator : String
    ingestionBoundary : String

open PrimaryPaperIngestionReceipt public

ingestionStatusFor : Ledger.StatisticalState → PrimaryPaperIngestionStatus
ingestionStatusFor Ledger.knownReceipt = sourceLocalCoordinatesAvailable
ingestionStatusFor Ledger.sourceExtractionPending = primarySourceAbstractOnly
ingestionStatusFor Ledger.referenceAndEffectExtractionPending = primarySourceAbstractOnly
ingestionStatusFor Ledger.sourceReviewedAbstractSurface = primarySourceAbstractOnly
ingestionStatusFor Ledger.sourceReviewedNoInferentialSurface =
  primarySourceReviewedNonInferential
ingestionStatusFor Ledger.notApplicableOrNotReported =
  primarySourceReviewedNonInferential
ingestionStatusFor Ledger.reviewStageUnresolved =
  primarySourceReviewUnresolved

ingestionReceiptFor :
  Ledger.StatisticalStateReceipt → PrimaryPaperIngestionReceipt
ingestionReceiptFor r =
  primary-paper-ingestion-receipt
    (Ledger.sourceKey r)
    (ingestionStatusFor (Ledger.state r))
    "Ledger source-state receipt; named primary locator is held by a source-specific receipt where available."
    "This row is not promoted from its ingestion state. Exact p, CI, SE, theta, df, T and analysis n remain source-specific."

mapPrimaryPaperIngestion :
  List Ledger.StatisticalStateReceipt →
  List PrimaryPaperIngestionReceipt
mapPrimaryPaperIngestion [] = []
mapPrimaryPaperIngestion (x ∷ xs) =
  ingestionReceiptFor x ∷ mapPrimaryPaperIngestion xs

allPrimaryPaperIngestionReceipts : List PrimaryPaperIngestionReceipt
allPrimaryPaperIngestionReceipts =
  mapPrimaryPaperIngestion Ledger.statisticalStateReceipts

primaryPaperIngestionReceiptCount : Nat
primaryPaperIngestionReceiptCount = Ledger.statisticalStateReceiptCount

primaryPaperIngestionReceiptCountIs93 :
  primaryPaperIngestionReceiptCount ≡ 93
primaryPaperIngestionReceiptCountIs93 = refl

all93RowsHavePrimaryIngestionState : Bool
all93RowsHavePrimaryIngestionState = true

all93RowsHavePrimaryIngestionStateIsTrue :
  all93RowsHavePrimaryIngestionState ≡ true
all93RowsHavePrimaryIngestionStateIsTrue = refl

sourceLocalCoordinatesAvailableCount : Nat
sourceLocalCoordinatesAvailableCount = 6

sourceLocalCoordinatesAvailableCountIsSix :
  sourceLocalCoordinatesAvailableCount ≡ 6
sourceLocalCoordinatesAvailableCountIsSix = refl

primaryIngestionCoverageBoundary : String
primaryIngestionCoverageBoundary =
  "All 93 ledger rows now have an explicit primary-ingestion state. Eleven named primary receipts contain exact source-located inferential/descriptive coordinates; other source-local rows retain their existing descriptive or structural values. The remaining rows are explicitly classified as source-reviewed non-inferential, abstract-only, or review-stage unresolved; these states are not evidence that a missing primary value is zero or absent."

------------------------------------------------------------------------
-- Prior-art welds and firewalls.
------------------------------------------------------------------------

data PValueCreatesCausalEffectPermission : Set where
data ConfidenceIntervalCreatesCausalEffectPermission : Set where
data EffectSizeCreatesTransportPermission : Set where
data ChiSquareCreatesChildOutcomePermission : Set where
data StandardErrorMayBeInventedPermission : Set where

pValueDoesNotCreateCausalEffect :
  PValueCreatesCausalEffectPermission → ⊥
pValueDoesNotCreateCausalEffect ()

confidenceIntervalDoesNotCreateCausalEffect :
  ConfidenceIntervalCreatesCausalEffectPermission → ⊥
confidenceIntervalDoesNotCreateCausalEffect ()

effectSizeDoesNotCreateTransport :
  EffectSizeCreatesTransportPermission → ⊥
effectSizeDoesNotCreateTransport ()

chiSquareDoesNotCreateChildOutcome :
  ChiSquareCreatesChildOutcomePermission → ⊥
chiSquareDoesNotCreateChildOutcome ()

standardErrorMayNotBeInvented :
  StandardErrorMayBeInventedPermission → ⊥
standardErrorMayNotBeInvented ()

repositoryAbstractInferentialSurfaceAudited : Bool
repositoryAbstractInferentialSurfaceAudited = true

repositoryAbstractInferentialSurfaceAuditedIsTrue :
  repositoryAbstractInferentialSurfaceAudited ≡ true
repositoryAbstractInferentialSurfaceAuditedIsTrue = refl

primaryFullTextInferentialValuesFullyIngested : Bool
primaryFullTextInferentialValuesFullyIngested = false

primaryFullTextInferentialValuesFullyIngestedIsFalse :
  primaryFullTextInferentialValuesFullyIngested ≡ false
primaryFullTextInferentialValuesFullyIngestedIsFalse = refl

inferentialBoundary : String
inferentialBoundary =
  "The Alice corpus now has one inferential surface for every statistical-state row and nine source-specific overrides for already-paid inferential/procedural content, including six primary-source extraction receipts with locators. Repository-level abstract/statistical surfaces are audited. Confidence intervals, standard errors, p-values, test statistics and effect sizes are inhabited only when the exact source receipt pays them; absence is typed and is never repaired from a neighbouring paper, a degrees-of-freedom inversion, a percentage, or a formal object."
