module DASHI.Governance.AgnotologySituatedContestabilityBidiExact where

open import DASHI.Core.Prelude
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.Core.IntersectionalNonFactorability as NF
import DASHI.Core.AffectedDependencyClosureExact as Dependency
import DASHI.Culture.JohnAnthonyBrownChildReligiousPowerBidiExact as Brown
import DASHI.Culture.JohnAnthonyBrownDocumentLineageExact as Lineage
import DASHI.Culture.JohnAnthonyBrownPaperSectionHypothesisManifestExact as Manifest
import DASHI.Culture.JohnAnthonyBrownReceptionEvidenceReopeningBridgeExact as Reception
import DASHI.Culture.ChildReligiousEpistemicReopeningBidiExact as Epistemic
import DASHI.Culture.ChildReligiousHistoryQualifiedReopeningExact as History
import DASHI.Wikimedia.IbrahimBrownInstitutionalEpistemicsCrossPollinationExact as BrownCross
import DASHI.Governance.AliceBrownInstitutionalAgencyChoiceBridgeExact as Alice
import DASHI.Education.DigitalESDSituatedAuditObserverExact as ESD
import DASHI.Reasoning.TrialecticBoundaryFaceNonfactorabilityExact as Face
import DASHI.Governance.AgnotologyConsumerRelativeCoarseGrainingBidiExact as A
import DASHI.Governance.AgnotologyTemporalClosureAuditExact as Audit

-- Original DASHI cross-owner integration, 2026-12-08, ChatGPT assistance.
-- John Anthony Brown owns the manuscript research programme; Alice Brown
-- and coauthors own their respective educational contributions. The
-- synthetic product below is neither author's empirical finding.
-- No claim of equivalence between religion, education, and influence operations.

brownAuthorPreserved :
  Lineage.attributedAuthor Lineage.latestProposalSnapshot ≡ "John Anthony Brown"
brownAuthorPreserved = Lineage.latestProposalAuthor

hegemonyRetainsNormativeRole :
  Brown.status Brown.institutionalHegemonyClaim ≡ Brown.normativeArgument
hegemonyRetainsNormativeRole = refl

dispossessionRetainsQuestionRole :
  Brown.status Brown.colonialDispossessionClaim ≡ Brown.researchQuestion
dispossessionRetainsQuestionRole = refl

h2RetainsAssociation :
  Manifest.force Manifest.h2Manifest ≡ Manifest.longitudinalAssociation
h2RetainsAssociation = refl

h3RetainsIncrementalPrediction :
  Manifest.force Manifest.h3Manifest ≡ Manifest.incrementalPrediction
h3RetainsIncrementalPrediction = refl

h4RetainsModeration :
  Manifest.force Manifest.h4Manifest ≡ Manifest.moderationInteraction
h4RetainsModeration = refl

h5RetainsAdjustedAssociation :
  Manifest.force Manifest.h5Manifest ≡ Manifest.adjustedAssociation
h5RetainsAdjustedAssociation = refl

professionDoesNotRecoverRoute :
  NF.FactorsThrough Epistemic.professionSurface Epistemic.epistemicRoute → ⊥
professionDoesNotRecoverRoute = Epistemic.professionCannotRecoverEpistemicRoute

participationDoesNotRecoverRevisionCone :
  NF.FactorsThrough History.presentParticipation History.revisionCone → ⊥
participationDoesNotRecoverRevisionCone =
  History.presentParticipationCannotRecoverRevisionCone

-- A shared audit carrier, not an identification of source populations.
-- Each coordinate is supplied separately; a product does not assert
-- statistical independence. Only declared consumers may descend.
record SituatedAuditWorld : Set where
  constructor situatedAuditWorld
  field
    institutionalReport : Bool
    effectiveAccess : Bool
    contestability : Bool
    safeRevision : Bool

open SituatedAuditWorld public

publicView : SituatedAuditWorld → Bool
publicView = institutionalReport

accessView : SituatedAuditWorld → Bool
accessView = effectiveAccess

contestView : SituatedAuditWorld → Bool
contestView = contestability

revisionView : SituatedAuditWorld → Bool
revisionView = safeRevision

-- Same institutional report, even same access and contestability, does
-- not determine safe revision. This is a logical possibility fixture,
-- not a claim about any child, school, family or church.
openRevision blockedRevision : SituatedAuditWorld
openRevision = situatedAuditWorld true true true true
blockedRevision = situatedAuditWorld true true true false

reportedAndAccessible : SituatedAuditWorld → Bool × Bool
reportedAndAccessible = O.pairObserver publicView accessView

observedContestability : SituatedAuditWorld → (Bool × Bool) × Bool
observedContestability = O.pairObserver reportedAndAccessible contestView

contestabilityNotSafeRevision :
  D.ConsumerNonDescentWitness observedContestability revisionView
contestabilityNotSafeRevision = D.consumerNonDescentWitness
  openRevision blockedRevision refl (λ ())

contestableSurfaceCannotRecoverRevision :
  D.FactorsThrough observedContestability revisionView → ⊥
contestableSurfaceCannotRecoverRevision =
  D.nonDescentWitnessBlocksFactorization contestabilityNotSafeRevision

revisionResidualRepairsDeclaredConsumer :
  D.FactorsThrough (O.pairObserver observedContestability revisionView) revisionView
revisionResidualRepairsDeclaredConsumer =
  F.pairObserverFactorsToRight observedContestability revisionView

-- A revision opportunity is not a belief-change obligation: the original
-- Brown donor retains that distinction, including re-endorsement.
safeRevisionDoesNotRequireBeliefChange :
  Epistemic.SafeRevisionPromotesBeliefChange → ⊥
safeRevisionDoesNotRequireBeliefChange = Epistemic.safeRevisionDoesNotPromoteBeliefChange

-- ESD and institutional epistemics retain their original consumers.
esdReportDoesNotRecoverEffectiveAccess :
  NF.FactorsThrough ESD.institutionalSurface ESD.situatedParticipantState → ⊥
esdReportDoesNotRecoverEffectiveAccess = A.esdAvailabilityNotAccessibility

institutionalOptionDoesNotPromoteAgency :
  Alice.FormalOptionPromotesAgency → ⊥
institutionalOptionDoesNotPromoteAgency = Alice.formalOptionDoesNotPromoteAgency

-- When new source evidence revises the autonomy definition, reopen H2
-- and its policy consumer through the declared dependency graph only.
sourceChangeReopensH2 :
  Dependency.ReopeningObligation Reception.BrownDepends
    Reception.conceptualReceptionEdge Reception.h2OutcomeVectorClaim
sourceChangeReopensH2 = Reception.receptionChangeReopensH2Interpretation

betrayalMeasureChangeReopensH3 :
  Dependency.ReopeningObligation Reception.BrownDepends
    Reception.institutionalBetrayalMeasurementEvidence Reception.h3IncrementalBetrayalClaim
betrayalMeasureChangeReopensH3 = Reception.betrayalMeasureChangeReopensH3

-- Reverse epistemic feedback: a revision-residual acquisition restores a
-- declared observer distinction, but does not manufacture a change in
-- the participant's belief or an actual institution's authority.
revisionAcquisitionNotCoarseTemporalUpdate :
  A.TemporalSquare observedContestability (λ w → w) revisionView → ⊥
revisionAcquisitionNotCoarseTemporalUpdate = contestableSurfaceCannotRecoverRevision

jointFaceStillIndependent :
  D.FactorsThrough Face.boundaryObserver Face.faceConsumer → ⊥
jointFaceStillIndependent = Audit.pairwiseAgreementNotJointFace


-- Use Brown's existing eleven-coordinate carrier, not a replacement ontology.
-- This bounded audit asks whether three declared protections all hold.
-- It is NOT a complete criterion for safety, consent, or autonomous choice.
both : Bool → Bool → Bool
both true b = b
both false _ = false

protectionGate : Epistemic.EpistemicReopeningState → Bool
protectionGate s = both (Epistemic.disagreementWithoutBelongingPenalty s)
  (both (Epistemic.revisionWithoutMaterialPenalty s)
    (Epistemic.exitWithoutEpistemicIsolation s))

visibleCounterEvidenceAndContest :
  Epistemic.EpistemicReopeningState → Bool × Bool
visibleCounterEvidenceAndContest =
  O.pairObserver Epistemic.counterEvidenceAccessible Epistemic.authorityClaimsContestable

protectionCoordinates :
  Epistemic.EpistemicReopeningState → Bool × (Bool × Bool)
protectionCoordinates s =
  Epistemic.disagreementWithoutBelongingPenalty s ,
  (Epistemic.revisionWithoutMaterialPenalty s , Epistemic.exitWithoutEpistemicIsolation s)

protectionDecoder : Bool × (Bool × Bool) → Bool
protectionDecoder (belonging , (material , isolation)) =
  both belonging (both material isolation)

protectedButSameAccess restrictedButSameAccess : Epistemic.EpistemicReopeningState
protectedButSameAccess = Epistemic.openEpistemicState
restrictedButSameAccess = Epistemic.epistemic-reopening-state
  true true true true true true true false true true true

counterEvidenceContestNotProtectionGate :
  D.FactorsThrough visibleCounterEvidenceAndContest protectionGate → ⊥
counterEvidenceContestNotProtectionGate =
  D.nonDescentWitnessBlocksFactorization
    (D.consumerNonDescentWitness protectedButSameAccess restrictedButSameAccess
      refl (λ ()))

-- Non-tautological positive factorisation: preserve the three separate
-- protection coordinates rather than using the desired Boolean as residual.
protectionCoordinatesRecoverGate :
  D.FactorsThrough
    (O.pairObserver visibleCounterEvidenceAndContest protectionCoordinates)
    protectionGate
protectionCoordinatesRecoverGate =
  F.factorizedRefinement (λ p → protectionDecoder (proj₂ p)) (λ s → refl)
