module DASHI.Biology.ACPUEAEROClaimAuditProtocolExact where

open import DASHI.Core.Prelude
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Reasoning.ClaimAuditManifestExact as Manifest
import DASHI.Reasoning.PredicateNormalFormEvidenceAuditExact as PNF

------------------------------------------------------------------------
-- ACPUE <-> AERO CLAIM-AUDIT PROTOCOL
--
-- This owner freezes the research design for the claim audit before results are
-- accumulated.  The first tranche is deliberately not selected only from
-- ACPUE adverse codings.  It must calibrate against Matches, Plausible and Does
-- not match, and against multiple logical/source/consequence strata.
------------------------------------------------------------------------

data ACPUESourceCode : Set where
  acpueMatches : ACPUESourceCode
  acpuePlausible : ACPUESourceCode
  acpueDoesNotMatch : ACPUESourceCode
  acpueCodeNotYetRecovered : ACPUESourceCode

data SourceTypeStratum : Set where
  primaryEmpiricalStudy : SourceTypeStratum
  systematicOrMetaSynthesis : SourceTypeStratum
  scholarlyReview : SourceTypeStratum
  practitionerOrAgencySynthesis : SourceTypeStratum
  popularLevelBook : SourceTypeStratum
  policyOrStandardsDocument : SourceTypeStratum
  sourceTypeUnresolved : SourceTypeStratum

data LogicalStrengthStratum : Set where
  boundedDescriptive : LogicalStrengthStratum
  associational : LogicalStrengthStratum
  boundedCausal : LogicalStrengthStratum
  transportClaim : LogicalStrengthStratum
  universalClaim : LogicalStrengthStratum
  comparativeBestClaim : LogicalStrengthStratum
  normativeOrPolicyClaim : LogicalStrengthStratum

data AuditPriority : Set where
  calibrationPriority : AuditPriority
  ordinaryPriority : AuditPriority
  highConsequencePriority : AuditPriority

record AuditCandidate : Set where
  constructor auditCandidate
  field
    candidateKey : String
    exactAEROText : String
    aeroLocator : String
    acpueCode : ACPUESourceCode
    sourceType : SourceTypeStratum
    logicalStrength : List LogicalStrengthStratum
    consequences : List Manifest.ClaimConsequence
    priority : AuditPriority
    selectionReason : String

open AuditCandidate public

------------------------------------------------------------------------
-- Precommitted coverage dimensions.
------------------------------------------------------------------------

record TrancheCoverageRequirement : Set where
  constructor trancheCoverageRequirement
  field
    includeACPUEMatches : Bool
    includeACPUEPlausible : Bool
    includeACPUEDoesNotMatch : Bool
    includePrimaryEvidence : Bool
    includeSecondarySynthesis : Bool
    includeUniversalOrTransportClaims : Bool
    includeCausalClaims : Bool
    includeComparativeOrBestClaims : Bool
    includeNormativeOrPolicyClaims : Bool
    includeHighConsequenceClaims : Bool
    includeCalibrationControls : Bool
    selectionFrozenBeforeIndependentCoding : Bool

open TrancheCoverageRequirement public

canonicalTrancheCoverageRequirement : TrancheCoverageRequirement
canonicalTrancheCoverageRequirement =
  trancheCoverageRequirement
    true true true true true true true true true true true true

------------------------------------------------------------------------
-- Audit stages.  ACPUE coding and DASHI independent coding remain separate;
-- the independent coder should not need an adverse ACPUE label to select a
-- claim for the tranche.
------------------------------------------------------------------------

record ClaimAuditWorkflow : Set where
  constructor claimAuditWorkflow
  field
    registerExactClaimText : Bool
    recoverEveryCitedSource : Bool
    normalizeToPNFBeforeVerdict : Bool
    auditEachCitationSeparately : Bool
    traceImportantSecondaryClaimsToPrimaryEvidence : Bool
    retainExperimentalDesign : Bool
    codeEveryPNFObligationSeparately : Bool
    reconstructBackwardSafeClaim : Bool
    recordCounterevidenceWithoutForcingNegation : Bool
    independentCodingSeparatedFromACPUECoding : Bool
    disagreementsRemainVisible : Bool

open ClaimAuditWorkflow public

canonicalClaimAuditWorkflow : ClaimAuditWorkflow
canonicalClaimAuditWorkflow =
  claimAuditWorkflow true true true true true true true true true true true

------------------------------------------------------------------------
-- Denominators matter.  A purposive high-consequence tranche is useful for
-- finding failure modes but cannot be re-read as the prevalence of mismatch in
-- all 106 claims.  A full census or an explicitly probability-based sample is
-- needed for population-rate inference.
------------------------------------------------------------------------

data SamplingFrame : Set where
  fullCensus106 : SamplingFrame
  stratifiedCalibrationTranche : SamplingFrame
  purposiveHighConsequenceTranche : SamplingFrame
  probabilitySample : SamplingFrame

data SupportsPrevalenceInference : SamplingFrame → Set where
  censusSupportsPrevalence : SupportsPrevalenceInference fullCensus106
  probabilitySampleSupportsPrevalence : SupportsPrevalenceInference probabilitySample

purposiveTrancheDoesNotSupportPrevalence :
  ¬ SupportsPrevalenceInference purposiveHighConsequenceTranche
purposiveTrancheDoesNotSupportPrevalence ()

calibrationTrancheDoesNotSupportPrevalence :
  ¬ SupportsPrevalenceInference stratifiedCalibrationTranche
calibrationTrancheDoesNotSupportPrevalence ()

------------------------------------------------------------------------
-- Planned first-pass strata.  Counts are targets, not empirical results.
------------------------------------------------------------------------

record InitialTranchePlan : Set where
  constructor initialTranchePlan
  field
    targetClaimCount : Nat
    sourceCodeCalibration : String
    logicalStrengthCalibration : String
    sourceTypeCalibration : String
    consequenceCalibration : String
    fullCensusRemainsDestination : Bool

canonicalInitialTranchePlan : InitialTranchePlan
canonicalInitialTranchePlan =
  initialTranchePlan
    18
    "target examples from ACPUE Matches, Plausible and Does not match; recover code from the interactive table before final coding"
    "include bounded/descriptive, causal, transport/universal, comparative-best and normative/policy forms"
    "include primary studies, reviews/meta-syntheses, agency/practitioner syntheses and popular-level sources where they occur"
    "oversample claims capable of downstream policy amplification, while retaining calibration controls"
    true

record ClaimAuditProtocolBoundary : Set where
  constructor claimAuditProtocolBoundary
  field
    selectOnlyAdverseACPUECases : Bool
    purposiveTrancheMismatchRateEqualsFullCensusRate : Bool
    acpueCodingEqualsIndependentCoding : Bool
    oneCitationCheckClosesCompoundClaim : Bool
    secondarySourceMatchClosesPrimaryEvidenceChain : Bool
    fullCensusStillPlanned : Bool

canonicalClaimAuditProtocolBoundary : ClaimAuditProtocolBoundary
canonicalClaimAuditProtocolBoundary =
  claimAuditProtocolBoundary false false false false false true


------------------------------------------------------------------------
-- 2026-12-13: audit the audit, retaining compound-claim incidence.
-- Greg Ashman, "Attacking AERO the pedantic way" (2026),
-- https://fillingthepail.substack.com/p/attacking-aero-the-pedantic-way
-- raises the possibility of legitimate partial citation support.
-- This is a structural conditional counterexample, not an ACPUE row.
-- ACPUE's own row classifications are not reproduced or redefined here.
------------------------------------------------------------------------

-- Each citation must be audited against the obligation it is intended to
-- support. Joint coverage is necessary for a conjunctive claim, but is
-- not a proof of joint admissibility, consistent scopes or joint effect.
module CompoundCoverage (Obligation Citation : Set)
  (supports : Citation → Obligation → Set) where

  WholeCitation : Citation → Set
  WholeCitation citation = (o : Obligation) → supports citation o

  JointCoverage : Set
  JointCoverage = (o : Obligation) → Σ Citation (λ c → supports c o)

  wholeImpliesJoint : (c : Citation) → WholeCitation c → JointCoverage
  wholeImpliesJoint c whole o = c , whole o

data Atom : Set where first second : Atom
data Ref : Set where leftRef rightRef : Ref

data Covered : Ref → Atom → Set where
  leftFirst : Covered leftRef first
  rightSecond : Covered rightRef second

data Repeated : Ref → Atom → Set where
  repeatLeft : Repeated leftRef first
  repeatRight : Repeated rightRef first

module Split = CompoundCoverage Atom Ref Covered
module Duplicate = CompoundCoverage Atom Ref Repeated

splitCoverage : Split.JointCoverage
splitCoverage first = leftRef , leftFirst
splitCoverage second = rightRef , rightSecond

splitNoWhole : (r : Ref) → Split.WholeCitation r → ⊥
splitNoWhole leftRef whole with whole second
... | ()
splitNoWhole rightRef whole with whole first
... | ()

duplicateNoWhole : (r : Ref) → Duplicate.WholeCitation r → ⊥
duplicateNoWhole leftRef whole with whole second
... | ()
duplicateNoWhole rightRef whole with whole second
... | ()

duplicateNoJoint : Duplicate.JointCoverage → ⊥
duplicateNoJoint joint with joint second
... | leftRef , ()
... | rightRef , ()

-- Both specimens have two citations, zero whole-claim citations, and
-- every citation supports one atom. Only Split covers both obligations.
-- Thus whole-claim mismatch counts alone cannot decide joint coverage.
-- This does not prove that any particular ACPUE mismatch is erroneous.
-- The missing actual data are claim/citation/obligation incidence,
-- intended attribution scope, and admissibility/compatibility receipts.
