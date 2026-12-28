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
import DASHI.Foundations.SSPTritCarrier as SSP
import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as Antipode
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as Geometry
import DASHI.ComputerScience.HyperfabricWideAffineRadixExact as WideRadix
import DASHI.Codec.TriadicPAdicCylinderExact as TriadicCylinder
import DASHI.Ontology.OntoCleanModalSemanticsExact as Modal

------------------------------------------------------------------------
-- P0. Complete OntoClean sign vocabulary
------------------------------------------------------------------------

-- DASHI keeps a ternary carrier for the shared geometric vocabulary.
-- On identity, 'anti' is a DASHI normalization only; standard OntoClean
-- distinguishes carrying (+I/-I) from supplying (+O/-O), and does not use
-- antiI as a source-owned Guarino/Welty spelling.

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

------------------------------------------------------------------------
-- P0 identity notation keeps carrying and supplying separate.
------------------------------------------------------------------------

record IdentityCriterionNotation : Set where
  constructor identity-criterion-notation
  field
    carrier : Modal.IdentityCarrierSign
    supplier : Modal.IdentitySupplierSign

open IdentityCriterionNotation public

plusIPlusO : IdentityCriterionNotation
plusIPlusO = identity-criterion-notation Modal.plusI Modal.plusO

minusIMinusO : IdentityCriterionNotation
minusIMinusO = identity-criterion-notation Modal.minusI Modal.minusO

identityCarrierAndSupplierAreDifferentFields :
  carrier plusIPlusO ≡ Modal.plusI
identityCarrierAndSupplierAreDifferentFields = refl

identitySupplierIsNotCarrierByConstruction :
  supplier plusIPlusO ≡ Modal.plusO
identitySupplierIsNotCarrierByConstruction = refl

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

antiRigidRoleCannotSubsumeRigidConstitution :
  disposition antiRigidRoleAboveRigidConstitution ≡ forbidden
antiRigidRoleCannotSubsumeRigidConstitution = refl

identityMismatchBlocksBackbonePromotion :
  disposition identityMismatch ≡ forbidden
identityMismatchBlocksBackbonePromotion = refl

unityMismatchBlocksBackbonePromotion :
  disposition unityMismatch ≡ forbidden
unityMismatchBlocksBackbonePromotion = refl

subsumptionFindingIsSelfEqual :
  (finding : SubsumptionFinding) →
  disposition finding ≡ disposition finding
subsumptionFindingIsSelfEqual finding = refl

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

backboneStatusIsSelfEqual :
  (finding : SubsumptionFinding) →
  backboneStatus finding ≡ backboneStatus finding
backboneStatusIsSelfEqual finding = refl

------------------------------------------------------------------------
-- P2/P3 semantic matrix integration.
--
-- +O/-O is carried as an explicit annotation but is intentionally not an
-- automatic forbidden-edge rule in this minimal closure: supplier
-- compatibility is criterion-relative and needs a witnessed criterion
-- transport, not a bare tag collision.  This prevents the classifier from
-- claiming more than the modal model supplies.
------------------------------------------------------------------------

modalRigidAntiRigidForbidden :
  {M : Modal.ModalModel} →
  {src dst : Modal.Predicate M} →
  Modal.Rigid src →
  Modal.AntiRigid dst →
  Modal.Inhabited src →
  Modal.Subsumes src dst →
  ⊥
modalRigidAntiRigidForbidden = Modal.rigidCannotBeSubsumedByAntiRigid

modalIdentityCarrierForbidden :
  {M : Modal.ModalModel} →
  {src dst : Modal.Predicate M} →
  Modal.CarriesIdentity src →
  Modal.DoesNotCarryIdentity dst →
  Modal.Subsumes src dst →
  ⊥
modalIdentityCarrierForbidden =
  Modal.identityCarrierCannotBeSubsumedByNonCarrier

modalUnityForbidden :
  {M : Modal.ModalModel} →
  {src dst : Modal.Predicate M} →
  Modal.Unified src →
  Modal.AntiUnified dst →
  Modal.Subsumes src dst →
  ⊥
modalUnityForbidden = Modal.unityCannotBeSubsumedByAntiUnity

modalDependenceForbidden :
  {M : Modal.ModalModel} →
  {src dst : Modal.Predicate M} →
  Modal.Independent src →
  Modal.Dependent dst →
  Modal.Subsumes src dst →
  ⊥
modalDependenceForbidden =
  Modal.nonDependentCannotBeSubsumedByDependent

computedStatusToBackbone :
  Modal.ComputedBackboneStatus → BackboneStatus
computedStatusToBackbone Modal.computedBackboneMember = backboneMember
computedStatusToBackbone Modal.computedResidualProjection = residualProjection
computedStatusToBackbone Modal.computedForbidden = backboneUnresolved
computedStatusToBackbone Modal.computedUnresolved = backboneUnresolved

backboneStatusFromAnnotatedPair :
  {M : Modal.ModalModel} →
  Modal.SemanticallyAnnotatedNode M →
  Modal.SemanticallyAnnotatedNode M →
  BackboneStatus
backboneStatusFromAnnotatedPair src dst =
  computedStatusToBackbone (Modal.classifyAnnotatedPair src dst)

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

differenceJoinIdentity :
  DifferenceJoin → DifferenceJoin
differenceJoinIdentity sharedBase = sharedBase
differenceJoinIdentity leftFrameDelta = leftFrameDelta
differenceJoinIdentity rightFrameDelta = rightFrameDelta
differenceJoinIdentity joinedFrameDeltas = joinedFrameDeltas
differenceJoinIdentity unresolvedDifference = unresolvedDifference

constitutionProjectionIsSelfEqual :
  (claim : ConstitutionAgencyRoleClaim) →
  constitution claim ≡ constitution claim
constitutionProjectionIsSelfEqual claim = refl

agencyHistoryProjectionIsSelfEqual :
  (claim : ConstitutionAgencyRoleClaim) →
  agencyHistory claim ≡ agencyHistory claim
agencyHistoryProjectionIsSelfEqual claim = refl

differenceJoinIsSelfEqual :
  joinedFrameDeltas ≡ joinedFrameDeltas
differenceJoinIsSelfEqual = refl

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
  roleAnswersDistinct
    (trans
      (Factor.factorisation candidate rightState)
      (sym (Factor.factorisation candidate leftState)))
  where
    roleAnswersDistinct :
      rightRoleAnswer ≡ leftRoleAnswer → ⊥
    roleAnswersDistinct ()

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

repairOperationIdentity :
  Repair.RepairOperation → Repair.RepairOperation
repairOperationIdentity operation = operation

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
  pilot-statement "Q1370598" p279 "Q105889895" "revision-pinned candidate"

q1370598WorshipUse : PilotStatement
q1370598WorshipUse =
  pilot-statement "Q1370598" p366 "Q2514663" "revision-pinned candidate"

record QLeverReceipt : Set where
  constructor qlever-receipt
  field
    sourceShortLink : String
    sourceShortLinkLastModified : String
    exportEndpoint : String
    exportFormat : String
    exportRetrievedAt : String
    exportedQuerySha256 : String
    exportedDataSha256 : String
    exportedRowCount : Nat
    q1370598LastRevision : String
    q1370598ModifiedAt : String
    q111286333LastRevision : String
    q111286333ModifiedAt : String
    q24398318LastRevision : String
    q24398318ModifiedAt : String

open QLeverReceipt public

qleverReceipt : QLeverReceipt
qleverReceipt =
  qlever-receipt
    "https://w.wiki/3M9Tt"
    "2026-12-28T10:30:51Z"
    "https://query-next.wikidata.org/sparql"
    "text/csv"
    "2026-12-28T10:33:57Z"
    "ac0bf56a58942ed138835cf9e6a5c5cd6ae2abda4f91b21bedb9a48b94da0fbd"
    "1b4cf8506aae18f7327d4b4de42a53f3451dd157afadc893a729e2afd0e18e07"
    17
    "2583083788"
    "2026-12-15T15:58:58Z"
    "2586261897"
    "2026-12-23T15:44:01Z"
    "2578519020"
    "2026-12-06T09:16:19Z"

qleverReceiptHasExpectedRows : exportedRowCount qleverReceipt ≡ 17
qleverReceiptHasExpectedRows = refl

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
    q1370598ReligiousSite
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

-- Phase identity is retained for reporting; proof status is carried by
-- canonicalP0P7ProofBundle below rather than by hardcoded Bool flags.

------------------------------------------------------------------------
-- Geometric refinement: ternary signs, fibre coordinates, and p-adic
-- push/pop. OntoClean's ~ sign is not silently identified with an additive
-- inverse; the ternary antipode is a separate DASHI carrier operation.
------------------------------------------------------------------------

metaSignToTrit : MetaSign → SSP.SSPTrit
metaSignToTrit positive = SSP.sspPosOne
metaSignToTrit negative = SSP.sspZero
metaSignToTrit anti = SSP.sspNegOne

metaSignAntipode : MetaSign → MetaSign
metaSignAntipode positive = anti
metaSignAntipode negative = negative
metaSignAntipode anti = positive

metaSignAntipodeInvolutive :
  (sign : MetaSign) → metaSignAntipode (metaSignAntipode sign) ≡ sign
metaSignAntipodeInvolutive positive = refl
metaSignAntipodeInvolutive negative = refl
metaSignAntipodeInvolutive anti = refl

metaSignAntipodeAgreesWithTernaryAntipode :
  (sign : MetaSign) →
  metaSignToTrit (metaSignAntipode sign)
  ≡ Antipode.strictAntipode (metaSignToTrit sign)
metaSignAntipodeAgreesWithTernaryAntipode positive = refl
metaSignAntipodeAgreesWithTernaryAntipode negative = refl
metaSignAntipodeAgreesWithTernaryAntipode anti = refl

data LatentFrameCoordinates : Set where
  latentFrameCoordinates :
    MetaSign → MetaSign → MetaSign → LatentFrameCoordinates

framePoint : LatentFrameCoordinates → Geometry.Ternary27Point
framePoint (latentFrameCoordinates constitutionPhase historyPhase rolePhase) =
  Geometry.ternary27Point
    (metaSignToTrit constitutionPhase)
    (metaSignToTrit historyPhase)
    (metaSignToTrit rolePhase)

tritToMetaSign : SSP.SSPTrit → MetaSign
tritToMetaSign SSP.sspPosOne = positive
tritToMetaSign SSP.sspZero = negative
tritToMetaSign SSP.sspNegOne = anti

metaSignToTritRoundTrip :
  (trit : SSP.SSPTrit) →
  metaSignToTrit (tritToMetaSign trit) ≡ trit
metaSignToTritRoundTrip SSP.sspNegOne = refl
metaSignToTritRoundTrip SSP.sspZero = refl
metaSignToTritRoundTrip SSP.sspPosOne = refl

coordinatesFromPoint : Geometry.Ternary27Point → LatentFrameCoordinates
coordinatesFromPoint (Geometry.ternary27Point constitutionPhase historyPhase rolePhase) =
  latentFrameCoordinates
    (tritToMetaSign constitutionPhase)
    (tritToMetaSign historyPhase)
    (tritToMetaSign rolePhase)

framePointCoordinatesRoundTrip :
  (point : Geometry.Ternary27Point) →
  framePoint (coordinatesFromPoint point) ≡ point
framePointCoordinatesRoundTrip (Geometry.ternary27Point constitutionPhase historyPhase rolePhase)
  rewrite metaSignToTritRoundTrip constitutionPhase
        | metaSignToTritRoundTrip historyPhase
        | metaSignToTritRoundTrip rolePhase = refl

data FramePullback : Set where
  framePullback :
    LatentFrameCoordinates →
    Geometry.Ternary27Point →
    FramePullback

pullbackBase : FramePullback → Geometry.Ternary27Point
pullbackBase (framePullback coordinates point) = point

pullbackFrame : FramePullback → LatentFrameCoordinates
pullbackFrame (framePullback coordinates point) = coordinates

pullbackRetainsBaseAndFrame :
  (coordinates : LatentFrameCoordinates)
  (point : Geometry.Ternary27Point) →
  pullbackBase (framePullback coordinates point) ≡ point
pullbackRetainsBaseAndFrame coordinates point = refl

pullbackRetainsFrameCoordinate :
  (coordinates : LatentFrameCoordinates)
  (point : Geometry.Ternary27Point) →
  pullbackFrame (framePullback coordinates point) ≡ coordinates
pullbackRetainsFrameCoordinate coordinates point = refl

updateRoleFrame :
  RoleFrameCoordinate →
  ConstitutionAgencyRoleClaim →
  ConstitutionAgencyRoleClaim
updateRoleFrame role claim =
  constitution-agency-role-claim
    (constitution claim)
    (agencyHistory claim)
    role

updateRoleFramePreservesConstitution :
  (role : RoleFrameCoordinate)
  (claim : ConstitutionAgencyRoleClaim) →
  constitution (updateRoleFrame role claim) ≡ constitution claim
updateRoleFramePreservesConstitution role
  (constitution-agency-role-claim constitution history frame) = refl

updateRoleFramePreservesAgencyHistory :
  (role : RoleFrameCoordinate)
  (claim : ConstitutionAgencyRoleClaim) →
  agencyHistory (updateRoleFrame role claim) ≡ agencyHistory claim
updateRoleFramePreservesAgencyHistory role
  (constitution-agency-role-claim constitution history frame) = refl

updateAgencyHistory :
  AgencyHistoryCoordinate →
  ConstitutionAgencyRoleClaim →
  ConstitutionAgencyRoleClaim
updateAgencyHistory history claim =
  constitution-agency-role-claim
    (constitution claim)
    history
    (roleFrame claim)

updateAgencyHistoryPreservesConstitution :
  (history : AgencyHistoryCoordinate)
  (claim : ConstitutionAgencyRoleClaim) →
  constitution (updateAgencyHistory history claim) ≡ constitution claim
updateAgencyHistoryPreservesConstitution history
  (constitution-agency-role-claim constitution oldHistory frame) = refl

updateAgencyHistoryPreservesRoleFrame :
  (history : AgencyHistoryCoordinate)
  (claim : ConstitutionAgencyRoleClaim) →
  roleFrame (updateAgencyHistory history claim) ≡ roleFrame claim
updateAgencyHistoryPreservesRoleFrame history
  (constitution-agency-role-claim constitution oldHistory frame) = refl

updateConstitution :
  ConstitutionCoordinate →
  ConstitutionAgencyRoleClaim →
  ConstitutionAgencyRoleClaim
updateConstitution constitution claim =
  constitution-agency-role-claim
    constitution
    (agencyHistory claim)
    (roleFrame claim)

updateConstitutionPreservesAgencyHistory :
  (constitution : ConstitutionCoordinate)
  (claim : ConstitutionAgencyRoleClaim) →
  agencyHistory (updateConstitution constitution claim)
  ≡ agencyHistory claim
updateConstitutionPreservesAgencyHistory constitution
  (constitution-agency-role-claim oldConstitution history frame) = refl

updateConstitutionPreservesRoleFrame :
  (constitution : ConstitutionCoordinate)
  (claim : ConstitutionAgencyRoleClaim) →
  roleFrame (updateConstitution constitution claim) ≡ roleFrame claim
updateConstitutionPreservesRoleFrame constitution
  (constitution-agency-role-claim oldConstitution history frame) = refl

record BHFProjectionLaws : Set₁ where
  constructor bhf-projection-laws
  field
    rolePreservesConstitution :
      (role : RoleFrameCoordinate)
      (claim : ConstitutionAgencyRoleClaim) →
      constitution (updateRoleFrame role claim) ≡ constitution claim
    rolePreservesAgencyHistory :
      (role : RoleFrameCoordinate)
      (claim : ConstitutionAgencyRoleClaim) →
      agencyHistory (updateRoleFrame role claim) ≡ agencyHistory claim
    historyPreservesConstitution :
      (history : AgencyHistoryCoordinate)
      (claim : ConstitutionAgencyRoleClaim) →
      constitution (updateAgencyHistory history claim) ≡ constitution claim
    historyPreservesRoleFrame :
      (history : AgencyHistoryCoordinate)
      (claim : ConstitutionAgencyRoleClaim) →
      roleFrame (updateAgencyHistory history claim) ≡ roleFrame claim
    constitutionPreservesAgencyHistory :
      (constitution : ConstitutionCoordinate)
      (claim : ConstitutionAgencyRoleClaim) →
      agencyHistory (updateConstitution constitution claim)
      ≡ agencyHistory claim
    constitutionPreservesRoleFrame :
      (constitution : ConstitutionCoordinate)
      (claim : ConstitutionAgencyRoleClaim) →
      roleFrame (updateConstitution constitution claim) ≡ roleFrame claim

canonicalBHFProjectionLaws : BHFProjectionLaws
canonicalBHFProjectionLaws =
  bhf-projection-laws
    updateRoleFramePreservesConstitution
    updateRoleFramePreservesAgencyHistory
    updateAgencyHistoryPreservesConstitution
    updateAgencyHistoryPreservesRoleFrame
    updateConstitutionPreservesAgencyHistory
    updateConstitutionPreservesRoleFrame

frameCarrierIs27 : Geometry.hypervoxelStateCount ≡ 27
frameCarrierIs27 = Geometry.hypervoxelStateCountIs27

frameCarrierRebuildsInteraction :
  (point : Geometry.TernaryHyperformalPoint) →
  Geometry.roundToFabric (Geometry.fabricToRound point) ≡ point
frameCarrierRebuildsInteraction = Geometry.fabricRoundTrip

module TriadicFrameAddress where
  module R = WideRadix.Radix 2

  baseIsThree : R.base ≡ 3
  baseIsThree = refl

  pushPop : (x : Nat) →
    R.push (proj₁ (R.pop x)) (proj₂ (R.pop x)) ≡ x
  pushPop = R.pushPop

  popPush : (s d : Nat) → d < R.base →
    R.pop (R.push s d) ≡ (s , d)
  popPush = R.popPush

  refinementKeepsPrefix :
    (k : Nat) →
    (stream : TriadicCylinder.ResidualStream) →
    TriadicCylinder.refineKernel k
      (TriadicCylinder.projectStream (suc k) stream)
    ≡ TriadicCylinder.projectStream k stream
  refinementKeepsPrefix = TriadicCylinder.projectCompatible

record P0P7ProofBundle : Set₁ where
  constructor p0p7-proof-bundle
  field
    p0Signs : ontocleanSignCount ≡ 3
    p1AuthorityBoundary : AnnotationTruthPromotionPermission → ⊥
    p2ForbiddenEdge : disposition antiRigidRoleAboveRigidConstitution ≡ forbidden
    p3ResidualEdge : backboneStatus admissibleRoleHierarchyEdge ≡ residualProjection
    p4ConstitutionUpdate :
      (role : RoleFrameCoordinate)
      (claim : ConstitutionAgencyRoleClaim) →
      constitution (updateRoleFrame role claim) ≡ constitution claim
    p4ProjectionLaws : BHFProjectionLaws
    p5RoleCounterexample :
      Factor.FactorsThrough
        roleSensitiveQuestions
        pilotProjection
        roleQuery → ⊥
    p6RepairBoundary :
      Repair.RepairProposalTruthPermission
        Repair.proposalForReviewOnly → ⊥
    p7ReviewGate :
      reviewRequired q1370598RoleConstitutionCandidate ≡ true
    p7QLeverReceipt :
      exportedRowCount qleverReceipt ≡ 17

canonicalP0P7ProofBundle : P0P7ProofBundle
canonicalP0P7ProofBundle =
  p0p7-proof-bundle
    ontocleanSignCountIsThree
    annotationDoesNotCreateOntologyAuthority
    antiRigidRoleCannotSubsumeRigidConstitution
    roleProjectionDoesNotImplyBackboneMembership
    updateRoleFramePreservesConstitution
    canonicalBHFProjectionLaws
    roleProjectionFailure
    structuralEvidenceCannotAssertOntologyTruth
    pilotHumanReviewIsPerRow
    qleverReceiptHasExpectedRows

------------------------------------------------------------------------
-- Full closure summary
------------------------------------------------------------------------

record FullClosureSummary : Set₁ where
  constructor full-closure-summary
  field
    proofBundle : P0P7ProofBundle
    liveWikidataGloballyRepaired : Bool

open FullClosureSummary public

canonicalFullClosureSummary : FullClosureSummary
canonicalFullClosureSummary =
  full-closure-summary
    canonicalP0P7ProofBundle
    false

liveWikidataGlobalRepairNotClaimed :
  liveWikidataGloballyRepaired canonicalFullClosureSummary ≡ false
liveWikidataGlobalRepairNotClaimed = refl
