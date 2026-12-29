module DASHI.Biology.AliceBrownCorpusLoomPromotionCrosswalkExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownCorpusLoom as Loom
import DASHI.Education.AliceBrownDigitalESDEpistemicGovernanceBridgeExact as ESD

------------------------------------------------------------------------
-- Promotion crosswalk over the canonical corpus loom.
-- This is a public-safe claim/evidence structure: it stores no raw
-- promotion metrics or private evaluative documents.
------------------------------------------------------------------------

data PromotionDimension : Set where
  researchContribution : PromotionDimension
  researchLeadership : PromotionDimension
  pedagogicalLeadership : PromotionDimension
  sectorTranslation : PromotionDimension
  capacityBuilding : PromotionDimension
  invitedEsteem : PromotionDimension
  evidencedImpact : PromotionDimension
  unresolvedBoundary : PromotionDimension

data EvidenceStatus : Set where
  sourceBound : EvidenceStatus
  metricBoundPrivate : EvidenceStatus
  requiresVerification : EvidenceStatus
  notClaimed : EvidenceStatus

record PromotionCrosswalkEntry : Set₁ where
  constructor promotion-crosswalk-entry
  field
    dimension : PromotionDimension
    claim : String
    corpusPath : String
    evidenceStatus : EvidenceStatus
    boundary : String

record AliceBrownCorpusLoomPromotionCrosswalk : Set₁ where
  constructor alice-brown-corpus-loom-promotion-crosswalk
  field
    corpus : Loom.AliceBrownCorpusLoom
    esdGovernanceBridge :
      ESD.AliceBrownDigitalESDEpistemicGovernanceBridge
    entries : List PromotionCrosswalkEntry
    identifiedOutputCount : Nat
    identifiedOutputCountIs87 : identifiedOutputCount ≡ 87
    rawPromotionMetricsPublished : Bool
    rawPromotionMetricsPublishedIsFalse :
      rawPromotionMetricsPublished ≡ false
    crossPaperSynthesisIsAliceEmpiricalFinding : Bool
    crossPaperSynthesisIsAliceEmpiricalFindingIsFalse :
      crossPaperSynthesisIsAliceEmpiricalFinding ≡ false

open PromotionCrosswalkEntry public

researchContributionEntry : PromotionCrosswalkEntry
researchContributionEntry = promotion-crosswalk-entry
  researchContribution
  "Alice Brown develops relational, context-sensitive and practically translatable educational scholarship."
  "situated inquiry -> framework/resource -> bounded practice translation"
  sourceBound
  "The corpus supports a coherent contribution; it does not require every output to be treated as the same evidence type."

researchLeadershipEntry : PromotionCrosswalkEntry
researchLeadershipEntry = promotion-crosswalk-entry
  researchLeadership
  "Alice Brown sustains a longitudinal research programme across early childhood, pedagogy, online engagement and SoTL."
  "early childhood/family -> teacher education -> online engagement -> SoTL capability"
  sourceBound
  "Trajectory is inferred from the typed corpus path and must remain anchored to the listed outputs."

pedagogicalLeadershipEntry : PromotionCrosswalkEntry
pedagogicalLeadershipEntry = promotion-crosswalk-entry
  pedagogicalLeadership
  "Alice Brown converts research into pedagogical frameworks, resources, interventions and professional learning."
  "research -> pedagogical design -> professional capability"
  sourceBound
  "A resource or presentation proves translation activity, not automatic downstream efficacy."

sectorTranslationEntry : PromotionCrosswalkEntry
sectorTranslationEntry = promotion-crosswalk-entry
  sectorTranslation
  "Alice Brown translates scholarship for educators, institutions, families and professional communities."
  "publication/report/tool -> public or professional audience"
  sourceBound
  "Audience reach and implementation outcomes require separate evidence consumers."

capacityBuildingEntry : PromotionCrosswalkEntry
capacityBuildingEntry = promotion-crosswalk-entry
  capacityBuilding
  "Alice Brown builds conditions under which others can undertake, understand and apply educational inquiry."
  "framework/resource/SoTL activity -> distributed capability"
  metricBoundPrivate
  "Participant, institutional and adoption metrics belong to the private promotion evidence layer."

invitedEsteemEntry : PromotionCrosswalkEntry
invitedEsteemEntry = promotion-crosswalk-entry
  invitedEsteem
  "The presentation corpus evidences recurring invited esteem and professional-sector recognition."
  "research translation -> invitation -> professional audience"
  sourceBound
  "Invitation supports esteem and reach; it does not itself prove changed practice or learner outcomes."

evidencedImpactEntry : PromotionCrosswalkEntry
evidencedImpactEntry = promotion-crosswalk-entry
  evidencedImpact
  "Impact claims may be made only where the private evidence record supplies provenance, scope match and outcome evidence."
  "claim -> admissible evidence -> bounded impact interpretation"
  metricBoundPrivate
  "No universal impact claim is generated from publication, presentation or resource existence alone."

unresolvedBoundaryEntry : PromotionCrosswalkEntry
unresolvedBoundaryEntry = promotion-crosswalk-entry
  unresolvedBoundary
  "Eight under-review papers and the full presentation inventory remain metadata or verification boundaries."
  "inventory gap -> supplied metadata -> source-local formalisation"
  requiresVerification
  "No titles, claims or effects are invented for unidentified outputs."

promotionCrosswalkEntries : List PromotionCrosswalkEntry
promotionCrosswalkEntries =
  researchContributionEntry
  ∷ researchLeadershipEntry
  ∷ pedagogicalLeadershipEntry
  ∷ sectorTranslationEntry
  ∷ capacityBuildingEntry
  ∷ invitedEsteemEntry
  ∷ evidencedImpactEntry
  ∷ unresolvedBoundaryEntry
  ∷ []

canonicalAliceBrownCorpusLoomPromotionCrosswalk :
  AliceBrownCorpusLoomPromotionCrosswalk
canonicalAliceBrownCorpusLoomPromotionCrosswalk =
  alice-brown-corpus-loom-promotion-crosswalk
    Loom.canonicalAliceBrownCorpusLoom
    ESD.canonicalAliceBrownDigitalESDEpistemicGovernanceBridge
    promotionCrosswalkEntries
    87 refl
    false refl
    false refl

promotionCrosswalkBoundary : String
promotionCrosswalkBoundary =
  "The crosswalk is a public-safe formalisation of claim classes and evidence boundaries. It is not the promotion application, does not publish private metrics, and does not convert the corpus loom into Alice Brown's empirical finding."
