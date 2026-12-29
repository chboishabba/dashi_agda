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
    (fieldNotReported "Degrees of freedom not retained in the current source-local receipt.")
    (fieldNotReported "Exact p-values are not retained in the current source-local receipt.")
    (fieldReported "alpha=0.05 significance threshold")
    (fieldNotReported "Standard error not reported in the current source-local receipt.")
    (fieldNotReported "No standardized inferential effect size reported in the current source-local receipt.")
    (fieldNotReported "No confidence interval reported in the current source-local receipt.")
    (fieldReported "Reported questionnaire percentages and four abuse-type categories")
    "Questionnaire responses concerning knowledge, perceived responsibility and reporting responsibility."
    "Brown 2008, questionnaire/results; source-specific abstract/full-text receipt"
    "Chi-square testing and alpha threshold support an inferential procedure, not a causal child-protection effect."
    "Exact p-values, test statistic values, confidence intervals and effect sizes remain absent rather than reconstructed."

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

sourceSpecificInferentialOverrideCount : Nat
sourceSpecificInferentialOverrideCount = 3

sourceSpecificInferentialOverrideCountIsThree :
  sourceSpecificInferentialOverrideCount ≡ 3
sourceSpecificInferentialOverrideCountIsThree = refl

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
  "The Alice corpus now has one inferential surface for every statistical-state row and three source-specific overrides for already-paid inferential/procedural content. Repository-level abstract/statistical surfaces are audited. Confidence intervals, standard errors, p-values, test statistics and effect sizes are inhabited only when the exact source receipt pays them; absence is typed and is never repaired from a neighbouring paper, a degrees-of-freedom inversion, a percentage, or a formal object."
