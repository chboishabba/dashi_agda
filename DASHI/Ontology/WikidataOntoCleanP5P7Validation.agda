{-# OPTIONS --safe #-}
module DASHI.Ontology.WikidataOntoCleanP5P7Validation where

------------------------------------------------------------------------
-- Kernel-facing P5-P7 and Peter-acceptance regression surface.
------------------------------------------------------------------------

open import DASHI.Ontology.WikidataOntoCleanFullClosureExact
import DASHI.Ontology.WikidataBHFSlotCheckerExact as BHF
import DASHI.Ontology.WikidataOntoCleanGovernanceWeldExact as Governance
import DASHI.Core.QueryFactorisationSufficiency as Factor
import DASHI.Cognition.PNF.WikidataRepairProposal as Repair
import DASHI.Ontology.WikidataConsumerResidualRefinementExact as Residual

p5ConstitutionFactorisationRegression :
  Factor.FactorsThrough
    pilotQuestions
    pilotProjection
    constitutionQuery
p5ConstitutionFactorisationRegression = pilotFactorsThrough

p5RoleFailureRegression :
  Factor.FactorsThrough
    roleSensitiveQuestions
    pilotProjection
    roleQuery → ⊥
p5RoleFailureRegression = roleProjectionFailure

p6RepairBoundaryRegression :
  Repair.RepairProposalTruthPermission
    Repair.proposalForReviewOnly → ⊥
p6RepairBoundaryRegression = structuralEvidenceCannotAssertOntologyTruth

p6CandidateOperationRegression :
  repairOperationFor badSuperclass ≡ Repair.removeBadSuperclass
p6CandidateOperationRegression = badSuperclassRoutesToProposal

p7ReceiptRegression :
  exportedRowCount qleverReceipt ≡ 17
p7ReceiptRegression = qleverReceiptHasExpectedRows

p7PilotCandidateRegression :
  reviewRequired q1370598RoleConstitutionCandidate ≡ true
p7PilotCandidateRegression = pilotHumanReviewIsPerRow

p7BatchPreservesRows :
  BHF.batchLength
    (BHF.batchReviewRows BHF.pinnedWorshipBatch)
  ≡ BHF.batchLength BHF.pinnedWorshipBatch
p7BatchPreservesRows =
  BHF.batchReviewRowsPreserveInput BHF.pinnedWorshipBatch

p7BatchCollisionCountRegression :
  BHF.batchOrthogonalCount BHF.pinnedWorshipBatch ≡ 2
p7BatchCollisionCountRegression =
  BHF.pinnedWorshipBatchHasTwoOrthogonalCollisions

p6GovernanceWeldRegression :
  Governance.proposalOnly Governance.canonicalGovernedWorshipRow ≡ true
p6GovernanceWeldRegression =
  Governance.governanceWeldIsProposalOnly

p6GovernanceAttributionRegression :
  Residual.exactOriginConsumer
    (Governance.origin Governance.canonicalGovernedWorshipRow)
  ≡ Governance.origin Governance.canonicalGovernedWorshipRow
p6GovernanceAttributionRegression =
  Governance.governanceWeldRetainsExactAttribution

p6GovernanceTruthBoundaryRegression :
  Repair.RepairProposalTruthPermission
    Repair.proposalForReviewOnly → ⊥
p6GovernanceTruthBoundaryRegression =
  Governance.governanceWeldBlocksTruthPromotion


p7PinnedReceiptRegression :
  BHF.PinnedBHFReceipt.inputRows BHF.pinnedBHFReceipt ≡ 17
p7PinnedReceiptRegression = BHF.pinnedBHFReceiptHas17Rows

p7PinnedCollisionRegression :
  BHF.PinnedBHFReceipt.collisionItems BHF.pinnedBHFReceipt ≡ 2
p7PinnedCollisionRegression = BHF.pinnedBHFReceiptHas2CollisionItems

p7PinnedProposalBoundaryRegression :
  BHF.PinnedBHFReceipt.editsPermittedReceipt BHF.pinnedBHFReceipt ≡ false
p7PinnedProposalBoundaryRegression = BHF.pinnedBHFReceiptDisallowsEdits
