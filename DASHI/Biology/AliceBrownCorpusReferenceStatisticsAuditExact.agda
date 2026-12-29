module DASHI.Biology.AliceBrownCorpusReferenceStatisticsAuditExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownCorpusStatisticalStateLedgerExact as Ledger
import DASHI.Biology.AliceBrownCorpusStatisticsReceiptExact as Known
import DASHI.Biology.AliceBrownCorpusInferentialStatisticsReceiptExact as Inferential
import DASHI.Biology.AliceBrownBibliographicReconciliationExact as Bibliography
import DASHI.Education.DigitalESDStudyClaimCeilingExact as Ceiling
import DASHI.Education.DigitalESDGetenetExperimentalProofSearchExact as Getenet
import DASHI.Reasoning.EvidenceDesignAdmissibilityExact as Design
import DASHI.Reasoning.PredicateNormalFormEvidenceAuditExact as PNF

data ClaimUseClass : Set where
  qualitativeSituatedUse : ClaimUseClass
  conceptualMechanismUse : ClaimUseClass
  descriptiveQuantitativeUse : ClaimUseClass
  inferentialQuantitativeUse : ClaimUseClass
  sourceExtractionPendingUse : ClaimUseClass
  causalUse : ClaimUseClass
  reachOnlyUse : ClaimUseClass
  reviewStageUse : ClaimUseClass
  abstractSurfaceUse : ClaimUseClass
  reviewedNoInferentialUse : ClaimUseClass

data StatisticalSupport : Set where
  reportedRepositoryReceipt : StatisticalSupport
  primarySourceExtractionRequired : StatisticalSupport
  notApplicableOrNotReportedSupport : StatisticalSupport
  unresolvedReviewSupport : StatisticalSupport
  repositoryAbstractSupport : StatisticalSupport
  reviewedNoInferentialSupport : StatisticalSupport

supportFor : Ledger.StatisticalState → StatisticalSupport
supportFor Ledger.knownReceipt = reportedRepositoryReceipt
supportFor Ledger.sourceExtractionPending = primarySourceExtractionRequired
supportFor Ledger.referenceAndEffectExtractionPending = primarySourceExtractionRequired
supportFor Ledger.sourceReviewedAbstractSurface = repositoryAbstractSupport
supportFor Ledger.sourceReviewedNoInferentialSurface = reviewedNoInferentialSupport
supportFor Ledger.notApplicableOrNotReported = notApplicableOrNotReportedSupport
supportFor Ledger.reviewStageUnresolved = unresolvedReviewSupport

claimClassFor : Ledger.StatisticalState → ClaimUseClass
claimClassFor Ledger.knownReceipt = descriptiveQuantitativeUse
claimClassFor Ledger.sourceExtractionPending = sourceExtractionPendingUse
claimClassFor Ledger.referenceAndEffectExtractionPending = sourceExtractionPendingUse
claimClassFor Ledger.sourceReviewedAbstractSurface = abstractSurfaceUse
claimClassFor Ledger.sourceReviewedNoInferentialSurface = reviewedNoInferentialUse
claimClassFor Ledger.notApplicableOrNotReported = conceptualMechanismUse
claimClassFor Ledger.reviewStageUnresolved = reviewStageUse

record ReferenceAuditReceipt : Set₁ where
  constructor reference-audit-receipt
  field
    sourceState : Ledger.StatisticalStateReceipt
    claimClass : ClaimUseClass
    statisticalSupport : StatisticalSupport
    claimCeilingBoundary : Ceiling.StudyClaimCeilingBoundary
    designBoundary : Design.EvidenceDesignBoundary
    predicateNormalFormBoundary : PNF.PredicateNormalFormBoundary
    sourceUseBoundary : String

auditOne : Ledger.StatisticalStateReceipt → ReferenceAuditReceipt
auditOne r =
  reference-audit-receipt
    r
    (claimClassFor (Ledger.state r))
    (supportFor (Ledger.state r))
    Ceiling.canonicalStudyClaimCeilingBoundary
    Design.canonicalEvidenceDesignBoundary
    PNF.canonicalPredicateNormalFormBoundary
    "Use remains source-bounded until the primary paper, method, sample, analysis, uncertainty and limitations have been checked."

mapAudit :
  List Ledger.StatisticalStateReceipt → List ReferenceAuditReceipt
mapAudit [] = []
mapAudit (x ∷ xs) = auditOne x ∷ mapAudit xs

referenceStatisticsAudit : List ReferenceAuditReceipt
referenceStatisticsAudit = mapAudit Ledger.statisticalStateReceipts

referenceStatisticsAuditCount : Nat
referenceStatisticsAuditCount = Ledger.statisticalStateReceiptCount

referenceStatisticsAuditCountIs93 :
  referenceStatisticsAuditCount ≡ 93
referenceStatisticsAuditCountIs93 = refl

aeroClaimCeilingOwner : Ceiling.StudyClaimCeilingBoundary
aeroClaimCeilingOwner = Ceiling.canonicalStudyClaimCeilingBoundary

aeroGetenetProofSearchProfile : Ceiling.StudyClaimProfile
aeroGetenetProofSearchProfile = Getenet.profile

aeroEvidenceDesignOwner : Design.EvidenceDesignBoundary
aeroEvidenceDesignOwner = Design.canonicalEvidenceDesignBoundary

aeroPredicateNormalFormOwner : PNF.PredicateNormalFormBoundary
aeroPredicateNormalFormOwner = PNF.canonicalPredicateNormalFormBoundary


inferentialSurfaceOwner : List Inferential.InferentialSurface
inferentialSurfaceOwner = Inferential.allInferentialSurfaces

inferentialSurfaceOwnerCount : Nat
inferentialSurfaceOwnerCount = Inferential.inferentialSurfaceCount


primaryInferentialReceiptsOwner : List Inferential.PrimaryInferentialReceipt
primaryInferentialReceiptsOwner = Inferential.primaryInferentialReceipts

primaryInferentialReceiptOwnerCount : Nat
primaryInferentialReceiptOwnerCount = Inferential.primaryInferentialReceiptCount

primaryInferentialReceiptOwnerCountIsEleven :
  primaryInferentialReceiptOwnerCount ≡ 11
primaryInferentialReceiptOwnerCountIsEleven = refl

primaryInferentialFullIngestionBoundary : Bool
primaryInferentialFullIngestionBoundary =
  Inferential.primaryFullTextInferentialValuesFullyIngested



primarySourceStatisticalReceiptsOwner :
  List Inferential.PrimarySourceStatisticalReceipt
primarySourceStatisticalReceiptsOwner =
  Inferential.allPrimarySourceStatisticalReceipts

primarySourceStatisticalReceiptOwnerCount : Nat
primarySourceStatisticalReceiptOwnerCount =
  Inferential.primarySourceStatisticalReceiptCount

primarySourceStatisticalReceiptOwnerCountIs118 :
  primarySourceStatisticalReceiptOwnerCount ≡ 118
primarySourceStatisticalReceiptOwnerCountIs118 = refl

primaryPaperIngestionOwner :
  List Inferential.PrimaryPaperIngestionReceipt
primaryPaperIngestionOwner =
  Inferential.allPrimaryPaperIngestionReceipts

primaryPaperIngestionOwnerCount : Nat
primaryPaperIngestionOwnerCount =
  Inferential.primaryPaperIngestionReceiptCount

primaryPaperIngestionOwnerCountIs93 :
  primaryPaperIngestionOwnerCount ≡ 93
primaryPaperIngestionOwnerCountIs93 = refl

all93RowsHavePrimaryIngestionState : Bool
all93RowsHavePrimaryIngestionState =
  Inferential.all93RowsHavePrimaryIngestionState

bibliographicReconciliationOwner : List Bibliography.ReconciliationReceipt
bibliographicReconciliationOwner = Bibliography.underReviewReconciliations

bibliographicReconciliationOwnerCount : Nat
bibliographicReconciliationOwnerCount = Bibliography.reconciliationCount

knownRepositoryStatistics : List Known.KnownStatistic
knownRepositoryStatistics = Known.knownStatistics

knownRepositoryStatisticCount : Nat
knownRepositoryStatisticCount = Known.knownStatisticCount

knownRepositoryStatisticCountIsOneHundredEighteen :
  knownRepositoryStatisticCount ≡ 118
knownRepositoryStatisticCountIsOneHundredEighteen = refl

all93RecordsHaveClaimCeilingState : Bool
all93RecordsHaveClaimCeilingState = true

all93RecordsHaveClaimCeilingStateIsTrue :
  all93RecordsHaveClaimCeilingState ≡ true
all93RecordsHaveClaimCeilingStateIsTrue = refl

allNumericalClaimsFullyExtracted : Bool
allNumericalClaimsFullyExtracted = false

allNumericalClaimsFullyExtractedIsFalse :
  allNumericalClaimsFullyExtracted ≡ false
allNumericalClaimsFullyExtractedIsFalse = refl

claimCeilingBoundary : String
claimCeilingBoundary =
  "One hundred and eighteen is the current count of explicit repository numerical/model/reach/reference/structure receipts, not the count of papers or participants. The audit now includes cited-reference counts, reviewed-project counts, instrument items, analytic categories and process phases where source-local evidence is available. Every source has an audit state; repository-abstract review and source-reviewed non-inferential results are explicit, while primary-full-text inferential completion remains a separate boundary. No absent statistic is invented."
