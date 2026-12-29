module DASHI.Governance.ExternalityFormalisationCoreExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)
open import Data.Empty using (⊥)

------------------------------------------------------------------------
-- REPO-WIDE EXTERNALITY FORMALISATION CORE
--
-- This is a neutral DASHI object. It is not attributed to Alice Brown,
-- Marxism, intersectional feminism, or any other source tradition.
--
-- Later source adapters may instantiate this core, but an adapter does not
-- transfer the generic theorem to the source authors or make a source claim
-- empirical merely by importing it.
------------------------------------------------------------------------

data ExternalityDomain : Set where
  epistemic : ExternalityDomain
  ontological : ExternalityDomain
  cognitive : ExternalityDomain
  institutional : ExternalityDomain
  regulatory : ExternalityDomain
  financial : ExternalityDomain
  industrial : ExternalityDomain
  labour : ExternalityDomain
  material : ExternalityDomain
  ecological : ExternalityDomain
  traumatic : ExternalityDomain
  developmental : ExternalityDomain
  biological : ExternalityDomain
  chemical : ExternalityDomain
  informational : ExternalityDomain

data ExternalityMechanism : Set where
  formalisation : ExternalityMechanism
  classification : ExternalityMechanism
  extraction : ExternalityMechanism
  automation : ExternalityMechanism
  standardisation : ExternalityMechanism
  surveillance : ExternalityMechanism
  financing : ExternalityMechanism
  infrastructure : ExternalityMechanism
  labourSubstitution : ExternalityMechanism
  regulatoryCapture : ExternalityMechanism
  narrativeInfluence : ExternalityMechanism
  cognitiveWarfare : ExternalityMechanism
  materialAllocation : ExternalityMechanism
  institutionalisation : ExternalityMechanism

data AttributionRole : Set where
  originalSource : AttributionRole
  independentSOTA : AttributionRole
  repoFormalisation : AttributionRole
  crossCorpusInference : AttributionRole
  unresolvedAttribution : AttributionRole

data EvidenceStatus : Set where
  sourceBound : EvidenceStatus
  formalCandidate : EvidenceStatus
  empiricalPaid : EvidenceStatus
  hypothesisOnly : EvidenceStatus
  unresolvedEvidence : EvidenceStatus
  notApplicable : EvidenceStatus

data CoverageState : Set where
  completeCoverage : CoverageState
  partialCoverage : CoverageState
  unresolvedCoverage : CoverageState

data Reversibility : Set where
  reversible : Reversibility
  conditionallyReversible : Reversibility
  irreversible : Reversibility
  unknownReversibility : Reversibility

record ExternalityReceipt : Set₁ where
  constructor externality-receipt
  field
    domain : ExternalityDomain
    mechanism : ExternalityMechanism
    affectedParty : String
    beneficiary : String
    burdenBearer : String
    authorityHolder : String
    attribution : AttributionRole
    evidence : EvidenceStatus
    coverage : CoverageState
    reversibility : Reversibility
    boundary : String

open ExternalityReceipt public

------------------------------------------------------------------------
-- The repo-wide object:
--
--   Ext(x) =
--   (domain, mechanism, affected party, beneficiary, burden bearer,
--    authority holder, attribution, evidence, coverage, reversibility).
------------------------------------------------------------------------

record ExternalityAssessment : Set₁ where
  constructor externality-assessment
  field
    receipts : List ExternalityReceipt
    highConsequence : Bool
    highConsequenceIsDeclared : highConsequence ≡ true
    unresolvedDistributionBlocksIrreversibleExecution : Bool
    unresolvedDistributionBlocksIrreversibleExecutionIsDeclared :
      unresolvedDistributionBlocksIrreversibleExecution ≡ true
    sourceAttributionRetained : Bool
    sourceAttributionRetainedIsTrue : sourceAttributionRetained ≡ true
    genericTheoremIsNotSourceClaim : Bool
    genericTheoremIsNotSourceClaimIsTrue :
      genericTheoremIsNotSourceClaim ≡ true
    externalityBoundary : String

------------------------------------------------------------------------
-- Generic safety firewalls.
------------------------------------------------------------------------

data ContributorEqualsBeneficiary : Set where
data BeneficiaryEqualsBurdenBearer : Set where
data BurdenBearerEqualsAuthorityHolder : Set where
data FormalisationPreservesMeaning : Set where
data AIClassificationPreservesAgency : Set where
data EfficiencyImpliesJustice : Set where
data ScaleImpliesDesirability : Set where
data ComplianceImpliesNonCapture : Set where
data LowCostImpliesLowExternality : Set where
data DataAvailabilityImpliesContextPreservation : Set where
data InterventionAvailabilityImpliesOutcome : Set where
data SourceImportTransfersAuthority : Set where
data FormalObjectIsEmpiricalResult : Set where

contributorDoesNotEqualBeneficiary :
  ContributorEqualsBeneficiary → ⊥
contributorDoesNotEqualBeneficiary ()

beneficiaryDoesNotEqualBurdenBearer :
  BeneficiaryEqualsBurdenBearer → ⊥
beneficiaryDoesNotEqualBurdenBearer ()

burdenBearerDoesNotEqualAuthorityHolder :
  BurdenBearerEqualsAuthorityHolder → ⊥
burdenBearerDoesNotEqualAuthorityHolder ()

formalisationDoesNotPreserveMeaning :
  FormalisationPreservesMeaning → ⊥
formalisationDoesNotPreserveMeaning ()

aiClassificationDoesNotPreserveAgency :
  AIClassificationPreservesAgency → ⊥
aiClassificationDoesNotPreserveAgency ()

efficiencyDoesNotImplyJustice :
  EfficiencyImpliesJustice → ⊥
efficiencyDoesNotImplyJustice ()

scaleDoesNotImplyDesirability :
  ScaleImpliesDesirability → ⊥
scaleDoesNotImplyDesirability ()

complianceDoesNotImplyNonCapture :
  ComplianceImpliesNonCapture → ⊥
complianceDoesNotImplyNonCapture ()

lowCostDoesNotImplyLowExternality :
  LowCostImpliesLowExternality → ⊥
lowCostDoesNotImplyLowExternality ()

dataAvailabilityDoesNotImplyContextPreservation :
  DataAvailabilityImpliesContextPreservation → ⊥
dataAvailabilityDoesNotImplyContextPreservation ()

interventionAvailabilityDoesNotImplyOutcome :
  InterventionAvailabilityImpliesOutcome → ⊥
interventionAvailabilityDoesNotImplyOutcome ()

sourceImportDoesNotTransferAuthority :
  SourceImportTransfersAuthority → ⊥
sourceImportDoesNotTransferAuthority ()

formalObjectDoesNotBecomeEmpiricalResult :
  FormalObjectIsEmpiricalResult → ⊥
formalObjectDoesNotBecomeEmpiricalResult ()

------------------------------------------------------------------------
-- Generic high-consequence gate.
------------------------------------------------------------------------

data UnresolvedDistributionExecutedIrreversibly : Set where

unresolvedDistributionDoesNotPermitIrreversibleExecution :
  UnresolvedDistributionExecutedIrreversibly → ⊥
unresolvedDistributionDoesNotPermitIrreversibleExecution ()

record ExternalityGate : Set where
  constructor externality-gate
  field
    coverage : CoverageState
    reversibility : Reversibility
    executionPermitted : Bool
    unresolvedDistributionBlocksExecution : Bool
    unresolvedDistributionBlocksExecutionIsTrue :
      unresolvedDistributionBlocksExecution ≡ true

unresolvedGate : ExternalityGate
unresolvedGate =
  externality-gate
    unresolvedCoverage
    irreversible
    false
    true
    refl

completeReversibleGate : ExternalityGate
completeReversibleGate =
  externality-gate
    completeCoverage
    reversible
    true
    true
    refl

------------------------------------------------------------------------
-- Minimal repo-wide candidate receipts.
-- These are formalisation coordinates only, not empirical claims.
------------------------------------------------------------------------

formalisationExternality : ExternalityReceipt
formalisationExternality =
  externality-receipt
    epistemic
    formalisation
    "source participants and situated knowers"
    "formal system users"
    "unrepresented or misrepresented parties"
    "repository formaliser / downstream consumer"
    repoFormalisation
    formalCandidate
    partialCoverage
    conditionallyReversible
    "Formalisation can clarify distinctions while also reifying, excluding or laundering authority."

aiClassificationExternality : ExternalityReceipt
aiClassificationExternality =
  externality-receipt
    cognitive
    classification
    "students, workers or data subjects"
    "institutional decision-makers"
    "classified subjects and affected communities"
    "model owner / institution"
    repoFormalisation
    formalCandidate
    partialCoverage
    conditionallyReversible
    "Classification can support retrieval while displacing participant meaning or agency."

aiFinancingExternality : ExternalityReceipt
aiFinancingExternality =
  externality-receipt
    financial
    financing
    "users, workers and public infrastructure"
    "capital providers and infrastructure owners"
    "communities, labour and environmental systems"
    "financiers / firms / regulators"
    repoFormalisation
    formalCandidate
    partialCoverage
    conditionallyReversible
    "Financing can distribute returns and burdens across different parties and timescales."

cognitiveWarfareExternality : ExternalityReceipt
cognitiveWarfareExternality =
  externality-receipt
    informational
    cognitiveWarfare
    "targeted audiences"
    "actors controlling data, narrative or distribution"
    "audiences, institutions and public epistemic systems"
    "state, platform or campaign infrastructure"
    repoFormalisation
    formalCandidate
    partialCoverage
    conditionallyReversible
    "Interest, capability, deployment, measured effect and causal outcome remain separate coordinates."

regulatoryCaptureExternality : ExternalityReceipt
regulatoryCaptureExternality =
  externality-receipt
    regulatory
    regulatoryCapture
    "regulated publics and affected communities"
    "regulated firms or captured standard-setters"
    "public accountability and contestation"
    "regulators / firms / standards institutions"
    repoFormalisation
    formalCandidate
    unresolvedCoverage
    unknownReversibility
    "Compliance can coexist with capture, exclusion or standards feedback failure."

materialAIExternality : ExternalityReceipt
materialAIExternality =
  externality-receipt
    material
    materialAllocation
    "users and affected environments"
    "AI service providers and institutional adopters"
    "workers, communities and ecological systems"
    "infrastructure owners / allocators"
    repoFormalisation
    formalCandidate
    partialCoverage
    conditionallyReversible
    "Operational, embodied, training and lifecycle burdens require an explicit functional unit and allocation basis."

canonicalExternalityAssessment : ExternalityAssessment
canonicalExternalityAssessment =
  externality-assessment
    (formalisationExternality
    ∷ aiClassificationExternality
    ∷ aiFinancingExternality
    ∷ cognitiveWarfareExternality
    ∷ regulatoryCaptureExternality
    ∷ materialAIExternality
    ∷ [])
    true
    refl
    true
    refl
    true
    refl
    true
    refl
    "Repo-wide externality core. Source-specific adapters are required before any historical, empirical, philosophical or disciplinary attribution is made."
