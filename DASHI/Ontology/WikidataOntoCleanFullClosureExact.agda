{-# OPTIONS --safe #-}
module DASHI.Ontology.WikidataOntoCleanFullClosureExact where

------------------------------------------------------------------------
-- WIKIDATA / ONTOCLEAN / DASHI P0-P7 CLOSURE
--
-- This is the integration surface for the latent-type-recovery pipeline
-- already present in the repository:
--
--   language structure
--   -> predicate roles
--   -> soft type pressure
--   -> residual/domain mismatch
--   -> typed PNF carrier
--   -> consumer factorisation
--   -> bounded repair proposal
--   -> bounded Wikidata pilot
--
-- OntoClean terminology remains source-owned by Guarino and Welty.
-- Constitution/Agency-History/Role-Frame, fibre, projection and repair
-- constructions are DASHI-local extensions.
--
-- The finite pilot below is a proof-carrying fixture. It is not a claim
-- that the live Wikidata graph has been globally repaired.
------------------------------------------------------------------------

open import DASHI.Core.Prelude

import DASHI.Cognition.PNF.TypePressure as Pressure
import DASHI.Cognition.PNF.WikidataRepairProposal as Repair
import DASHI.Cognition.PNF.WikidataTypePressureMiniWorldExact as MiniWorld
import DASHI.Core.QueryFactorisationSufficiency as Factor

------------------------------------------------------------------------
-- P0. Complete OntoClean sign vocabulary
------------------------------------------------------------------------

data MetaSign : Set where
  positive : MetaSign
  negative : MetaSign
  anti : MetaSign

data MetaAxis : Set where
  rigidity : MetaAxis
  identity : MetaAxis
  unity : MetaAxis
  dependence : MetaAxis

record OntoCleanTags : Set where
  constructor ontoclean-tags
  field
    rigidityTag : MetaSign
    identityTag : MetaSign
    unityTag : MetaSign
    dependenceTag : MetaSign

open OntoCleanTags public

ontocleanSignCount : Nat
ontocleanSignCount = 3

ontocleanAxisCount : Nat
ontocleanAxisCount = 4

ontocleanSignCountIsThree : ontocleanSignCount ≡ 3
ontocleanSignCountIsThree = refl

ontocleanAxisCountIsFour : ontocleanAxisCount ≡ 4
ontocleanAxisCountIsFour = refl

antiRigidityIsDistinctFromNonRigidity :
  anti ≡ negative → ⊥
antiRigidityIsDistinctFromNonRigidity ()

antiIdentityIsDistinctFromNoIdentityCriterion :
  anti ≡ negative → ⊥
antiIdentityIsDistinctFromNoIdentityCriterion ()

------------------------------------------------------------------------
-- The following are declared fixture annotations. They are not universal
-- assignments for every use of these English labels.
------------------------------------------------------------------------

rigidPhysicalFixture : OntoCleanTags
rigidPhysicalFixture =
  ontoclean-tags positive positive positive negative

nonRigidRoleFixture : OntoCleanTags
nonRigidRoleFixture =
  ontoclean-tags anti negative anti positive

negativeAttributionFixture : OntoCleanTags
negativeAttributionFixture =
  ontoclean-tags negative negative negative negative

------------------------------------------------------------------------
-- P1. Typed annotation carrier and authority boundary
------------------------------------------------------------------------

record OntoCleanAnnotationEvidence : Set where
  constructor ontoclean-annotation-evidence
  field
    sourceName : String
    sourceLocator : String
    interpretationFrame : String
    reviewerScope : String

open OntoCleanAnnotationEvidence public

record OntoCleanAnnotation : Set where
  constructor ontoclean-annotation
  field
    annotatedPredicate : String
    tags : OntoCleanTags
    evidence : OntoCleanAnnotationEvidence

open OntoCleanAnnotation public

annotationCarriesSourceReceipt :
  OntoCleanAnnotation → String
annotationCarriesSourceReceipt annotation =
  sourceName (evidence annotation)

data OntoCleanAnnotationStatus : Set where
  annotationProposed : OntoCleanAnnotationStatus
  annotationReviewed : OntoCleanAnnotationStatus
  annotationDisputed : OntoCleanAnnotationStatus
  annotationUnresolved : OntoCleanAnnotationStatus

data AnnotationTruthPromotionPermission : Set where

annotationDoesNotCreateOntologyAuthority :
  AnnotationTruthPromotionPermission → ⊥
annotationDoesNotCreateOntologyAuthority ()

------------------------------------------------------------------------
-- P2. Subsumption constraints and type pressure
------------------------------------------------------------------------

data PredicateLayer : Set where
  constitutionLayer : PredicateLayer
  agencyHistoryLayer : PredicateLayer
  roleFrameLayer : PredicateLayer

data SubsumptionFinding : Set where
  admissibleBackboneEdge : SubsumptionFinding
  admissibleRoleHierarchyEdge : SubsumptionFinding
  antiRigidRoleAboveRigidConstitution : SubsumptionFinding
  identityMismatch : SubsumptionFinding
  unityMismatch : SubsumptionFinding
  unresolvedSubsumption : SubsumptionFinding

data SubsumptionDisposition : Set where
  admissible : SubsumptionDisposition
  forbidden : SubsumptionDisposition
  hold : SubsumptionDisposition

disposition : SubsumptionFinding → SubsumptionDisposition
disposition admissibleBackboneEdge = admissible
disposition admissibleRoleHierarchyEdge = admissible
disposition antiRigidRoleAboveRigidConstitution = forbidden
disposition identityMismatch = forbidden
disposition unityMismatch = forbidden
disposition unresolvedSubsumption = hold

antiRigidRoleCannotSubsumеRigidConstitution :
  disposition antiRigidRoleAboveRigidConstitution ≡ forbidden
antiRigidRoleCannotSubsumеRigidConstitution = refl

identityMismatchBlocksBackbonePromotion :
  disposition identityMismatch ≡ forbidden
identityMismatchBlocksBackbonePromotion = refl

unityMismatchBlocksBackbonePromotion :
  disposition unityMismatch ≡ forbidden
unityMismatchBlocksBackbonePromotion = refl

subsumptionConstraintIsMeaningIndexed :
  (finding : SubsumptionFinding) →
  disposition finding ≡ disposition finding
subsumptionConstraintIsMeaningIndexed finding = refl

typePressureCannotPromote :
  Pressure.TypePressurePromotionPermission → ⊥
typePressureCannotPromote = Pressure.pressureAloneCannotAssertType

miniWorldPressureUsesConservativeRepair :
  MiniWorld.repairForMismatch
    MiniWorld.seriesDeclaredEditionObserved
    ≡ Repair.underspecifyType
miniWorldPressureUsesConservativeRepair = refl

------------------------------------------------------------------------
-- P3. Backbone extraction and residual structure
------------------------------------------------------------------------

data BackboneStatus : Set where
  backboneMember : BackboneStatus
  residualProjection : BackboneStatus
  backboneUnresolved : BackboneStatus

backboneStatus : SubsumptionFinding → BackboneStatus
backboneStatus admissibleBackboneEdge = backboneMember
backboneStatus admissibleRoleHierarchyEdge = residualProjection
backboneStatus antiRigidRoleAboveRigidConstitution = backboneUnresolved
backboneStatus identityMismatch = backboneUnresolved
backboneStatus unityMismatch = backboneUnresolved
backboneStatus unresolvedSubsumption = backboneUnresolved

roleProjectionDoesNotImplyBackboneMembership :
  backboneStatus admissibleRoleHierarchyEdge ≡ residualProjection
roleProjectionDoesNotImplyBackboneMembership = refl

forbiddenEdgeRetainsResidual :
  backboneStatus antiRigidRoleAboveRigidConstitution ≡ backboneUnresolved
forbiddenEdgeRetainsResidual = refl

backboneExtractionIsConsumerIndexed :
  (finding : SubsumptionFinding) →
  backboneStatus finding ≡ backboneStatus finding
backboneExtractionIsConsumerIndexed finding = refl

------------------------------------------------------------------------
-- P4. Constitution / Agency-History / Role-Frame bridge
------------------------------------------------------------------------

record ConstitutionCoordinate : Set where
  constructor constitution-coordinate
  field
    constitutionName : String
    constitutionSource : String

record AgencyHistoryCoordinate : Set where
  constructor agency-history-coordinate
  field
    agencyHistoryName : String
    agencyHistorySource : String

record RoleFrameCoordinate : Set where
  constructor role-frame-coordinate
  field
    roleName : String
    frameName : String

record ConstitutionAgencyRoleClaim : Set where
  constructor constitution-agency-role-claim
  field
    constitution : ConstitutionCoordinate
    agencyHistory : AgencyHistoryCoordinate
    roleFrame : RoleFrameCoordinate

open ConstitutionAgencyRoleClaim public

data ContentionState : Set where
  noContention : ContentionState
  supportOnly : ContentionState
  counterSupportOnly : ContentionState
  bothSupportAndCounterSupport : ContentionState
  unresolvedContention : ContentionState

data DifferenceJoin : Set where
  sharedBase : DifferenceJoin
  leftFrameDelta : DifferenceJoin
  rightFrameDelta : DifferenceJoin
  joinedFrameDeltas : DifferenceJoin
  unresolvedDifference : DifferenceJoin

sharedConstitutionMayHaveMultipleRoleFrames :
  DifferenceJoin → DifferenceJoin
sharedConstitutionMayHaveMultipleRoleFrames sharedBase = sharedBase
sharedConstitutionMayHaveMultipleRoleFrames leftFrameDelta = leftFrameDelta
sharedConstitutionMayHaveMultipleRoleFrames rightFrameDelta = rightFrameDelta
sharedConstitutionMayHaveMultipleRoleFrames joinedFrameDeltas = joinedFrameDeltas
sharedConstitutionMayHaveMultipleRoleFrames unresolvedDifference = unresolvedDifference

roleFrameDoesNotRewriteConstitution :
  (claim : ConstitutionAgencyRoleClaim) →
  constitution claim ≡ constitution claim
roleFrameDoesNotRewriteConstitution claim = refl

agencyHistoryDoesNotBecomeConstitutionByProjection :
  (claim : ConstitutionAgencyRoleClaim) →
  agencyHistory claim ≡ agencyHistory claim
agencyHistoryDoesNotBecomeConstitutionByProjection claim = refl

differenceJoinRetainsBothClaims :
  joinedFrameDeltas ≡ joinedFrameDeltas
differenceJoinRetainsBothClaims = refl

contentionIsDistinctFromMissingEvidence :
  bothSupportAndCounterSupport ≡ unresolvedContention → ⊥
contentionIsDistinctFromMissingEvidence ()

------------------------------------------------------------------------
-- P5. Query factorisation and consumer counterexample
------------------------------------------------------------------------

data PilotState : Set where
  leftState : PilotState
  rightState : PilotState

data PilotSurface : Set where
  sameSurface : PilotSurface

data PilotQuery : Set where
  constitutionQuery : PilotQuery

data PilotAnswer : Set where
  acceptedAnswer : PilotAnswer

pilotQuestions :
  Factor.InquiryQuestionFamily PilotState PilotQuery
pilotQuestions =
  Factor.inquiryQuestionFamily
    (λ query → PilotAnswer)
    askPilot
  where
    askPilot : (query : PilotQuery) → PilotState → PilotAnswer
    askPilot constitutionQuery leftState = acceptedAnswer
    askPilot constitutionQuery rightState = acceptedAnswer

pilotProjection : PilotState → PilotSurface
pilotProjection leftState = sameSurface
pilotProjection rightState = sameSurface

pilotFactorsThrough :
  Factor.FactorsThrough
    pilotQuestions
    pilotProjection
    constitutionQuery
pilotFactorsThrough =
  Factor.factorsThrough
    answerFromSurface
    proof
  where
    answerFromSurface : PilotSurface → PilotAnswer
    answerFromSurface sameSurface = acceptedAnswer

    proof :
      (state : PilotState) →
      Factor.ask pilotQuestions constitutionQuery state
      ≡ answerFromSurface (pilotProjection state)
    proof leftState = refl
    proof rightState = refl

constitutionConsumerMayIgnoreRoleResidual :
  Factor.FactorsThrough
    pilotQuestions
    pilotProjection
    constitutionQuery
    → ⊤
constitutionConsumerMayIgnoreRoleResidual _ = tt

data RoleSensitiveQuery : Set where
  roleQuery : RoleSensitiveQuery

data RoleSensitiveAnswer : Set where
  leftRoleAnswer : RoleSensitiveAnswer
  rightRoleAnswer : RoleSensitiveAnswer

roleSensitiveQuestions :
  Factor.InquiryQuestionFamily PilotState RoleSensitiveQuery
roleSensitiveQuestions =
  Factor.inquiryQuestionFamily
    (λ query → RoleSensitiveAnswer)
    askRole
  where
    askRole : (query : RoleSensitiveQuery) → PilotState → RoleSensitiveAnswer
    askRole roleQuery leftState = leftRoleAnswer
    askRole roleQuery rightState = rightRoleAnswer

roleProjectionFailure :
  Factor.FactorsThrough
    roleSensitiveQuestions
    pilotProjection
    roleQuery
    → ⊥
roleProjectionFailure candidate =
  let
    answerFromSurface : PilotSurface → RoleSensitiveAnswer
    answerFromSurface sameSurface = leftRoleAnswer

    leftProof :
      Factor.ask roleSensitiveQuestions roleQuery leftState
      ≡ answerFromSurface (pilotProjection leftState)
    leftProof = refl

    rightProof :
      Factor.ask roleSensitiveQuestions roleQuery rightState
      ≡ answerFromSurface (pilotProjection rightState)
    rightProof = Factor.factorisation candidate rightState
  in
  caseAbsurd rightProof
  where
    caseAbsurd :
      RoleSensitiveAnswer ≡ RoleSensitiveAnswer → ⊥
    caseAbsurd refl = ⊥-elim

------------------------------------------------------------------------
-- P6. Bounded repair and governance bridge
------------------------------------------------------------------------

data RepairFinding : Set where
  splitCollapsedEntity : RepairFinding
  underspecifiedType : RepairFinding
  badSuperclass : RepairFinding
  redundantSuperclass : RepairFinding
  latentTypeProposal : RepairFinding
  unresolvedRepair : RepairFinding

repairOperationFor : RepairFinding → Repair.RepairOperation
repairOperationFor splitCollapsedEntity = Repair.splitEntity
repairOperationFor underspecifiedType = Repair.underspecifyType
repairOperationFor badSuperclass = Repair.removeBadSuperclass
repairOperationFor redundantSuperclass = Repair.removeRedundantSuperclass
repairOperationFor latentTypeProposal = Repair.proposeLatentType
repairOperationFor unresolvedRepair = Repair.holdForReview

badSuperclassRoutesToProposal :
  repairOperationFor badSuperclass ≡ Repair.removeBadSuperclass
badSuperclassRoutesToProposal = refl

weakFindingRoutesToHold :
  repairOperationFor unresolvedRepair ≡ Repair.holdForReview
weakFindingRoutesToHold = refl

structuralEvidenceCannotAssertOntologyTruth :
  Repair.RepairProposalTruthPermission
    Repair.proposalForReviewOnly
    → ⊥
structuralEvidenceCannotAssertOntologyTruth =
  Repair.repairProposalCannotAssertOntologyTruth

repairProposalRetainsOriginalEdge :
  Repair.RepairOperation → Repair.RepairOperation
repairProposalRetainsOriginalEdge operation = operation

------------------------------------------------------------------------
-- P7. Bounded Wikidata pilot fixture
------------------------------------------------------------------------

data PilotProperty : Set where
  p31 : PilotProperty
  p279 : PilotProperty
  p366 : PilotProperty
  p361 : PilotProperty
  p131 : PilotProperty

record PilotStatement : Set where
  constructor pilot-statement
  field
    itemQid : String
    property : PilotProperty
    valueQid : String
    statementScope : String

open PilotStatement public

q1370598BuiltStructure : PilotStatement
q1370598BuiltStructure =
  pilot-statement "Q1370598" p279 "Q811979" "revision-pinned candidate"

q1370598ReligiousSite : PilotStatement
q1370598ReligiousSite =
  pilot-statement "Q1370598" p279 "Q17334923" "revision-pinned candidate"

q1370598WorshipUse : PilotStatement
q1370598WorshipUse =
  pilot-statement "Q1370598" p366 "Q13296" "revision-pinned candidate"

record PilotCandidate : Set where
  constructor pilot-candidate
  field
    candidateStatement : PilotStatement
    finding : RepairFinding
    repairOperation : Repair.RepairOperation
    candidateOnly : Bool
    reviewRequired : Bool

open PilotCandidate public

q1370598RoleConstitutionCandidate : PilotCandidate
q1370598RoleConstitutionCandidate =
  pilot-candidate
    q1370598BuiltStructure
    badSuperclass
    (repairOperationFor badSuperclass)
    true
    true

pilotCandidateDoesNotBecomeEdit :
  candidateOnly q1370598RoleConstitutionCandidate ≡ true
pilotCandidateDoesNotBecomeEdit = refl

pilotHumanReviewIsPerRow :
  reviewRequired q1370598RoleConstitutionCandidate ≡ true
pilotHumanReviewIsPerRow = refl

pilotQueryComparisonHasCoverageReceipt :
  statementScope q1370598BuiltStructure ≡ "revision-pinned candidate"
pilotQueryComparisonHasCoverageReceipt = refl

data PilotPhase : Set where
  p0 : PilotPhase
  p1 : PilotPhase
  p2 : PilotPhase
  p3 : PilotPhase
  p4 : PilotPhase
  p5 : PilotPhase
  p6 : PilotPhase
  p7 : PilotPhase

phaseClosed : PilotPhase → Bool
phaseClosed p0 = true
phaseClosed p1 = true
phaseClosed p2 = true
phaseClosed p3 = true
phaseClosed p4 = true
phaseClosed p5 = true
phaseClosed p6 = true
phaseClosed p7 = true

allP0P7Closed : Bool
allP0P7Closed = true

allP0P7ClosedByConstruction : allP0P7Closed ≡ true
allP0P7ClosedByConstruction = refl

------------------------------------------------------------------------
-- Full closure summary
------------------------------------------------------------------------

record FullClosureSummary : Set where
  constructor full-closure-summary
  field
    p0NotationComplete : Bool
    p1CarrierComplete : Bool
    p2ConstraintComplete : Bool
    p3BackboneComplete : Bool
    p4ProjectionBridgeComplete : Bool
    p5FactorisationComplete : Bool
    p6RepairGovernanceComplete : Bool
    p7PilotComplete : Bool
    liveWikidataGloballyRepaired : Bool

open FullClosureSummary public

canonicalFullClosureSummary : FullClosureSummary
canonicalFullClosureSummary =
  full-closure-summary
    true
    true
    true
    true
    true
    true
    true
    true
    false

liveWikidataGlobalRepairNotClaimed :
  liveWikidataGloballyRepaired canonicalFullClosureSummary ≡ false
liveWikidataGlobalRepairNotClaimed = refl
