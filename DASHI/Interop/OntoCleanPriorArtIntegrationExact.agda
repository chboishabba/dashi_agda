module DASHI.Interop.OntoCleanPriorArtIntegrationExact where

------------------------------------------------------------------------
-- OntoClean prior-art integration owner
--
-- This module does not recreate factorisation, reopening, repair governance,
-- or candidate-world machinery.  It composes the existing DASHI owners with
-- the OntoClean/BHF semantic bridge.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl; sym)
open import Agda.Builtin.String using (String)
open import Data.Empty using (⊥)

import DASHI.Interop.OntoCleanBHFGeometricCorrespondenceExact as Onto
import DASHI.Core.FormalClaimTransportGeometryExact as Claim
import DASHI.Core.ReopenableProjectionComposition as Reopenable
import DASHI.Cognition.PNF.WikidataRepairProposal as Repair
import DASHI.Ontology.OntologyRepairCompletionExact as Completion
import DASHI.Core.MinimalSufficientResidual as Minimal
import DASHI.Ontology.WikidataRepairReopeningExact as OntologyReopen
import DASHI.Interop.SLRWorldModelSuiteConvergenceRoadmapExact as SLR

------------------------------------------------------------------------
-- Existing claim-transport owner
------------------------------------------------------------------------

semanticVerdictTransport :
  Claim.ClaimTransport
    Onto.AnnotatedClaim
    Onto.WikidataReviewRow
    Onto.BackboneStatus
    Onto.projectClaim
    (λ c → Onto.claimBackboneStatus c)
semanticVerdictTransport =
  Claim.claimTransport
    (λ row → Onto.WikidataReviewRow.rowBackboneStatus row)
    (λ c → sym (Onto.projection-preserves-verdict c))

forbiddenReasonTransport :
  Claim.ClaimTransport
    Onto.AnnotatedClaim
    Onto.WikidataReviewRow
    Onto.ForbiddenReason
    Onto.projectClaim
    (λ c → Onto.claimForbiddenReason c)
forbiddenReasonTransport =
  Claim.claimTransport
    (λ row → Onto.WikidataReviewRow.rowForbiddenReason row)
    (λ c → sym (Onto.projection-preserves-forbidden-reason c))

------------------------------------------------------------------------
-- Existing exact reopening owner
--
-- The full semantic claim is retained as the receipt.  The review row is a
-- projection surface, not a replacement for the source claim.
------------------------------------------------------------------------

reviewRowExactReopening :
  Reopenable.ExactReopenableProjection
    Onto.AnnotatedClaim
    Onto.WikidataReviewRow
reviewRowExactReopening =
  Reopenable.exactReopenableProjection
    Onto.AnnotatedClaim
    Onto.projectClaim
    (λ claim → claim)
    (λ row receipt → receipt)
    (λ claim → refl)

reviewProjectionRetainsSemanticClaim :
  (claim : Onto.AnnotatedClaim) →
  Reopenable.reopen
    reviewRowExactReopening
    (Reopenable.project reviewRowExactReopening claim)
    (Reopenable.receipt reviewRowExactReopening claim)
    ≡ claim
reviewProjectionRetainsSemanticClaim =
  Reopenable.reopenExact reviewRowExactReopening

------------------------------------------------------------------------
-- Existing proposal-only repair and lifecycle owners
------------------------------------------------------------------------

wikidataProposalBoundary : Repair.WikidataRepairBoundary
wikidataProposalBoundary = Repair.canonicalWikidataRepairBoundary

repairLifecycleBoundary : OntologyReopen.RepairReopeningBoundary
repairLifecycleBoundary = OntologyReopen.canonicalRepairReopeningBoundary

------------------------------------------------------------------------
-- Existing evidence-sensitive repair routing owner
--
-- A modal OntoClean finding is still only a finding.  The existing
-- completion router decides whether its evidence permits a destructive
-- candidate.  In particular, structural-only evidence remains held rather
-- than silently becoming an edit.
------------------------------------------------------------------------

ontocleanRepairRoute :
  Completion.EvidenceClass → Repair.RepairOperation
ontocleanRepairRoute evidence =
  Completion.routedOperation Completion.badSuperclassFinding evidence

repairPipelineReopensExactly :
  (state : Minimal.FineBitState) →
  Reopenable.reopen
    OntologyReopen.fullOntologyDiagnosticRepairPipeline
    (Reopenable.project
      OntologyReopen.fullOntologyDiagnosticRepairPipeline state)
    (Reopenable.receipt
      OntologyReopen.fullOntologyDiagnosticRepairPipeline state)
    ≡ state
repairPipelineReopensExactly =
  OntologyReopen.fullRepairPipelineReopensExactly

------------------------------------------------------------------------
-- Existing candidate-world / four-layer boundary
------------------------------------------------------------------------

candidateWorldFixture : SLR.WorldConstrainedDiscourseCandidate
candidateWorldFixture =
  SLR.worldConstrainedDiscourseCandidate
    "wikidata-ontoclean-bhf-candidate"
    (SLR.worldConstraintFibre
      "OntoClean modal profile"
      "DASHI PNF observation"
      "B/H/F coordinate"
      "QLever receipt"
      "review revision"
      "alternative classification"
      "proposal-only authority"
      "retained residual"
      false
      "proposal-only")
    true
    false

record OntoCleanPriorArtWeld : Set₁ where
  constructor ontoClean-prior-art-weld
  field
    verdictTransport :
      Claim.ClaimTransport
        Onto.AnnotatedClaim
        Onto.WikidataReviewRow
        Onto.BackboneStatus
        Onto.projectClaim
        (λ c → Onto.claimBackboneStatus c)
    reasonTransport :
      Claim.ClaimTransport
        Onto.AnnotatedClaim
        Onto.WikidataReviewRow
        Onto.ForbiddenReason
        Onto.projectClaim
        (λ c → Onto.claimForbiddenReason c)
    exactReopening :
      Reopenable.ExactReopenableProjection
        Onto.AnnotatedClaim
        Onto.WikidataReviewRow
    repairBoundary : Repair.WikidataRepairBoundary
    lifecycleBoundary : OntologyReopen.RepairReopeningBoundary
    repairRoute : Completion.EvidenceClass → Repair.RepairOperation
    candidateWorld : SLR.WorldConstrainedDiscourseCandidate
    truthPromotionBlocked :
      Repair.RepairProposalTruthPermission
        Repair.proposalForReviewOnly → ⊥

open OntoCleanPriorArtWeld public

priorArtWeld : OntoCleanPriorArtWeld
priorArtWeld =
  ontoClean-prior-art-weld
    semanticVerdictTransport
    forbiddenReasonTransport
    reviewRowExactReopening
    wikidataProposalBoundary
    repairLifecycleBoundary
    ontocleanRepairRoute
    candidateWorldFixture
    (Repair.proposalCannotPromoteOntologyTruth
      wikidataProposalBoundary)
