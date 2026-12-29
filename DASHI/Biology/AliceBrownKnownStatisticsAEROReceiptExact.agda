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

knownAEROReceipts : List KnownAEROReceipt
knownAEROReceipts =
  onlineSupport584AERO
  ∷ parentalFear24AERO
  ∷ advocacyAllyship10AERO
  ∷ healthyKidsAttendance538AERO
  ∷ aiFeedbackTraining383AERO ∷ aiFeedbackEvaluation311AERO ∷ aiFeedbackAccuracy76AERO
  ∷ []

knownAEROReceiptCount : Nat
knownAEROReceiptCount = 7

knownAEROReceiptCountIsSeven : knownAEROReceiptCount ≡ 7
knownAEROReceiptCountIsSeven = refl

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
  "These seven are the explicit repository numerical/model/reach receipts after checking the AJET AI paper and scanning the Alice source-local tranche modules. The scan does not establish that no other source paper contains statistics; primary full-text extraction remains required for pending records."
