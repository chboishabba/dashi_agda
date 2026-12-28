{-# OPTIONS --safe #-}
module DASHI.Ontology.WikidataOntoCleanGovernanceWeldExact where

------------------------------------------------------------------------
-- P6/P7 GOVERNANCE WELD
--
-- A B/H/F review row remains a candidate, carries diagnostic attribution,
-- and can be reopened through the existing source -> transcription ->
-- alignment -> diagnostic -> repair chain.  No field here grants ontology
-- truth or Wikidata edit authority.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Agda.Builtin.String using (String)

import DASHI.Cognition.PNF.WikidataRepairProposal as Repair
import DASHI.Ontology.WikidataBHFSlotCheckerExact as BHF
import DASHI.Ontology.WikidataCheckerResultAttributionExact as Checker
import DASHI.Ontology.WikidataConsumerResidualRefinementExact as Residual
import DASHI.Ontology.WikidataRepairReopeningExact as Reopen

record GovernedReviewRow : Set where
  constructor governed-review-row
  field
    row : BHF.ReviewRow
    origin : Checker.DiagnosticOrigin
    reopeningSurface : Reopen.DiagnosticSurface
    sourceAttribution : String
    targetAttribution : String
    proposalOnly : Bool
    reviewRequired : Bool
    truthPromotionBlocked :
      Repair.RepairProposalTruthPermission
        Repair.proposalForReviewOnly → ⊥

open GovernedReviewRow public

canonicalGovernedWorshipRow : GovernedReviewRow
canonicalGovernedWorshipRow =
  governed-review-row
    (BHF.reviewRow
      (BHF.parent-observation "Q1370598" BHF.q105889895)
      BHF.q811979)
    Checker.targetGraphFailure
    Reopen.diagnosticOne
    "QLever receipt / Q1370598 revision-pinned statement"
    "Q811979 retained base versus Q105889895 role/frame candidate"
    true
    true
    Repair.repairProposalCannotAssertOntologyTruth

governanceWeldIsProposalOnly :
  proposalOnly canonicalGovernedWorshipRow ≡ true
governanceWeldIsProposalOnly = refl

governanceWeldRequiresReview :
  reviewRequired canonicalGovernedWorshipRow ≡ true
governanceWeldRequiresReview = refl

governanceWeldRetainsExactAttribution :
  Residual.exactOriginConsumer (origin canonicalGovernedWorshipRow)
  ≡ origin canonicalGovernedWorshipRow
governanceWeldRetainsExactAttribution = refl

governanceWeldBlocksTruthPromotion :
  Repair.RepairProposalTruthPermission
    Repair.proposalForReviewOnly → ⊥
governanceWeldBlocksTruthPromotion =
  truthPromotionBlocked canonicalGovernedWorshipRow
