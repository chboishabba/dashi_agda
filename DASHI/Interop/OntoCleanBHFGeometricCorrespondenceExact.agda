module DASHI.Interop.OntoCleanBHFGeometricCorrespondenceExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

open import DASHI.Interop.OntoCleanModalSemanticsFullClosureExact
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

------------------------------------------------------------------------
-- Attribution boundary
--
-- OntoClean signs and the four metaproperty families are attributed to:
-- Nicola Guarino and Christopher A. Welty, "Evaluating Ontological
-- Decisions with OntoClean", Communications of the ACM 45(2), 2002,
-- DOI 10.1145/503124.503150.
--
-- B/H/F, residual fibres, reopening, and geometric transport are DASHI
-- extensions. They are not claimed to be OntoClean terminology.
------------------------------------------------------------------------

record PhilosophicalSource : Set where
  constructor source
  field author work doi scope : String

ontoCleanSource : PhilosophicalSource
ontoCleanSource = source
  "Nicola Guarino and Christopher A. Welty"
  "Evaluating Ontological Decisions with OntoClean"
  "10.1145/503124.503150"
  "Rigidity, identity, unity, dependence, and subsumption constraints"

data Void : Set where

------------------------------------------------------------------------
-- Modal carrier
------------------------------------------------------------------------

record ModalSemantics : Set₁ where
  field
    World Entity Predicate : Set
    inst : World → Entity → Predicate → Bool
    identityCriterion : World → Predicate → Entity → Bool
    unityCriterion : World → Predicate → Entity → Bool
    dependsOn : World → Entity → Predicate → Bool

------------------------------------------------------------------------
-- OntoClean metaproperty carrier
------------------------------------------------------------------------

data MetaSign : Set where
  positive negative anti : MetaSign

data IdentityMode : Set where
  carryingIdentity noCarryingIdentity supplyingIdentity noSupplyingIdentity :
    IdentityMode

data UnityMode : Set where
  positiveUnity negativeUnity antiUnity : UnityMode

data DependenceMode : Set where
  positiveDependence negativeDependence : DependenceMode

record OntoCleanProfile : Set where
  constructor profile
  field
    rigidity : MetaSign
    identity : IdentityMode
    unity : UnityMode
    dependence : DependenceMode

identityCarrying : IdentityMode → Bool
identityCarrying carryingIdentity = true
identityCarrying noCarryingIdentity = false
identityCarrying supplyingIdentity = false
identityCarrying noSupplyingIdentity = false

identitySupplying : IdentityMode → Bool
identitySupplying carryingIdentity = false
identitySupplying noCarryingIdentity = false
identitySupplying supplyingIdentity = true
identitySupplying noSupplyingIdentity = false

record OntoCleanNode : Set where
  constructor node
  field
    predicateName : String
    profileOf : OntoCleanProfile

------------------------------------------------------------------------
-- Computed subsumption matrix
------------------------------------------------------------------------

data ForbiddenReason : Set where
  noForbiddenReason rigidityViolation identityViolation unityViolation
  unityNonUnityViolation antiUnityViolation dependenceViolation
  supplierIdentityViolation : ForbiddenReason

data BackboneStatus : Set where
  backbone residual forbidden unresolvedStatus : BackboneStatus

rigidityReason : MetaSign → MetaSign → ForbiddenReason
rigidityReason positive anti = rigidityViolation
rigidityReason _ _ = noForbiddenReason

identityReason : IdentityMode → IdentityMode → ForbiddenReason
identityReason carryingIdentity noCarryingIdentity = identityViolation
identityReason supplyingIdentity noSupplyingIdentity = supplierIdentityViolation
identityReason _ _ = noForbiddenReason

unityReason : UnityMode → UnityMode → ForbiddenReason
unityReason positiveUnity antiUnity = unityViolation
unityReason positiveUnity negativeUnity = unityNonUnityViolation
unityReason antiUnity positiveUnity = antiUnityViolation
unityReason _ _ = noForbiddenReason

dependenceReason : DependenceMode → DependenceMode → ForbiddenReason
dependenceReason positiveDependence negativeDependence = dependenceViolation
dependenceReason _ _ = noForbiddenReason

firstReason : ForbiddenReason → ForbiddenReason → ForbiddenReason
firstReason noForbiddenReason y = y
firstReason x _ = x

computedReason : OntoCleanNode → OntoCleanNode → ForbiddenReason
computedReason src dst =
  firstReason
    (rigidityReason
      (OntoCleanProfile.rigidity (OntoCleanNode.profileOf src))
      (OntoCleanProfile.rigidity (OntoCleanNode.profileOf dst)))
    (firstReason
      (identityReason
        (OntoCleanProfile.identity (OntoCleanNode.profileOf src))
        (OntoCleanProfile.identity (OntoCleanNode.profileOf dst)))
      (firstReason
        (unityReason
          (OntoCleanProfile.unity (OntoCleanNode.profileOf src))
          (OntoCleanProfile.unity (OntoCleanNode.profileOf dst)))
        (dependenceReason
          (OntoCleanProfile.dependence (OntoCleanNode.profileOf src))
          (OntoCleanProfile.dependence (OntoCleanNode.profileOf dst)))))

statusOfReason : ForbiddenReason → BackboneStatus
statusOfReason noForbiddenReason = backbone
statusOfReason _ = forbidden

computedBackboneStatus : OntoCleanNode → OntoCleanNode → BackboneStatus
computedBackboneStatus src dst = statusOfReason (computedReason src dst)

------------------------------------------------------------------------
-- Typed semantic boundary
--
-- An admissible subsumption carries the semantic obligation that its
-- computed reason is the neutral cell. This prevents a classifier label
-- from being mistaken for a proof: forbiddenSound below is a kernel
-- contradiction against a typed admissible edge.
------------------------------------------------------------------------

record AdmissibleSubsumption (src dst : OntoCleanNode) : Set where
  constructor admissible-subsumption
  field
    evidence : String
    semanticAdmissibility : computedReason src dst ≡ noForbiddenReason

record ObservedSubsumption (src dst : OntoCleanNode) : Set where
  constructor observed-subsumption
  field evidenceOnly : String

noReasonEqualsRigidity : noForbiddenReason ≡ rigidityViolation → Void
noReasonEqualsRigidity ()

noReasonEqualsIdentity : noForbiddenReason ≡ identityViolation → Void
noReasonEqualsIdentity ()

noReasonEqualsUnity : noForbiddenReason ≡ unityViolation → Void
noReasonEqualsUnity ()

noReasonEqualsDependence : noForbiddenReason ≡ dependenceViolation → Void
noReasonEqualsDependence ()

noReasonEqualsUnityNonUnity : noForbiddenReason ≡ unityNonUnityViolation → Void
noReasonEqualsUnityNonUnity ()

noReasonEqualsAntiUnity : noForbiddenReason ≡ antiUnityViolation → Void
noReasonEqualsAntiUnity ()

noReasonEqualsSupplier : noForbiddenReason ≡ supplierIdentityViolation → Void
noReasonEqualsSupplier ()

forbiddenUnityNonUnitySound :
  {src dst : OntoCleanNode} →
  computedReason src dst ≡ unityNonUnityViolation →
  AdmissibleSubsumption src dst → Void
forbiddenUnityNonUnitySound reason edge =
  noReasonEqualsUnityNonUnity
    (trans
      (sym (AdmissibleSubsumption.semanticAdmissibility edge))
      reason)

forbiddenAntiUnitySound :
  {src dst : OntoCleanNode} →
  computedReason src dst ≡ antiUnityViolation →
  AdmissibleSubsumption src dst → Void
forbiddenAntiUnitySound reason edge =
  noReasonEqualsAntiUnity
    (trans
      (sym (AdmissibleSubsumption.semanticAdmissibility edge))
      reason)

forbiddenSupplierSound :
  {src dst : OntoCleanNode} →
  computedReason src dst ≡ supplierIdentityViolation →
  AdmissibleSubsumption src dst → Void
forbiddenSupplierSound reason edge =
  noReasonEqualsSupplier
    (trans
      (sym (AdmissibleSubsumption.semanticAdmissibility edge))
      reason)

forbiddenRigiditySound :
  {src dst : OntoCleanNode} →
  computedReason src dst ≡ rigidityViolation →
  AdmissibleSubsumption src dst → Void
forbiddenRigiditySound reason edge =
  noReasonEqualsRigidity
    (trans
      (sym (AdmissibleSubsumption.semanticAdmissibility edge))
      reason)

forbiddenIdentitySound :
  {src dst : OntoCleanNode} →
  computedReason src dst ≡ identityViolation →
  AdmissibleSubsumption src dst → Void
forbiddenIdentitySound reason edge =
  noReasonEqualsIdentity
    (trans
      (sym (AdmissibleSubsumption.semanticAdmissibility edge))
      reason)

forbiddenUnitySound :
  {src dst : OntoCleanNode} →
  computedReason src dst ≡ unityViolation →
  AdmissibleSubsumption src dst → Void
forbiddenUnitySound reason edge =
  noReasonEqualsUnity
    (trans
      (sym (AdmissibleSubsumption.semanticAdmissibility edge))
      reason)

forbiddenDependenceSound :
  {src dst : OntoCleanNode} →
  computedReason src dst ≡ dependenceViolation →
  AdmissibleSubsumption src dst → Void
forbiddenDependenceSound reason edge =
  noReasonEqualsDependence
    (trans
      (sym (AdmissibleSubsumption.semanticAdmissibility edge))
      reason)

classifyAdmissible :
  {src dst : OntoCleanNode} →
  AdmissibleSubsumption src dst →
  computedBackboneStatus src dst ≡ backbone
classifyAdmissible edge =
  trans
    (cong statusOfReason (AdmissibleSubsumption.semanticAdmissibility edge))
    refl

------------------------------------------------------------------------
-- B/H/F geometric extension
------------------------------------------------------------------------

data BHFSlot : Set where
  constitution agencyHistory roleFrame unresolved outOfScope : BHFSlot

record BHFCoordinate : Set where
  constructor bhf-coordinate
  field
    constitutionSlot historySlot roleSlot : BHFSlot

rigidityTag :
  {M : FullModalModel} {p : FullModalModel.Predicate M} →
  RigidityEvidence M p → MetaSign
rigidityTag (rigidEvidence _) = positive
rigidityTag (nonRigidEvidence _) = negative
rigidityTag (antiRigidEvidence _) = anti

identityTag :
  {M : FullModalModel} {p : FullModalModel.Predicate M} →
  IdentityEvidence M p → IdentityMode
identityTag (carryingIdentityEvidence _) = carryingIdentity
identityTag (nonCarryingIdentityEvidence _) = noCarryingIdentity
identityTag (supplyingIdentityEvidence _) = supplyingIdentity
identityTag (nonSupplyingIdentityEvidence _) = noSupplyingIdentity

unityTag :
  {M : FullModalModel} {p : FullModalModel.Predicate M} →
  UnityEvidence M p → UnityMode
unityTag (positiveUnityEvidence _) = positiveUnity
unityTag (negativeUnityEvidence _) = negativeUnity
unityTag (antiUnityEvidence _) = antiUnity

dependenceTag :
  {M : FullModalModel} {p : FullModalModel.Predicate M} →
  DependenceEvidence M p → DependenceMode
dependenceTag (positiveDependenceEvidence _) = positiveDependence
dependenceTag (negativeDependenceEvidence _) = negativeDependence

modalProfileFromEvidence : ModalProfileEvidence → OntoCleanProfile
modalProfileFromEvidence evidence =
  profile
    (rigidityTag (ModalProfileEvidence.rigidityEvidence evidence))
    (identityTag (ModalProfileEvidence.identityEvidence evidence))
    (unityTag (ModalProfileEvidence.unityEvidence evidence))
    (dependenceTag (ModalProfileEvidence.dependenceEvidence evidence))

record ModalAnnotatedNode : Set₁ where
  constructor modal-annotated-node
  field
    displayedNode : OntoCleanNode
    semanticEvidence : ModalProfileEvidence
    profileMatches :
      modalProfileFromEvidence semanticEvidence ≡
      OntoCleanNode.profileOf displayedNode
    profileSource : String

record GeometricFibre : Set where
  constructor geometric-fibre
  field
    coordinate : BHFCoordinate
    residualState : String
    reopeningState : String
    sourcePredicateName : String

record SameObjectWeld : Set₁ where
  constructor same-object-weld
  field
    sourceNode : ModalAnnotatedNode
    targetFibre : GeometricFibre
    profilePreserved :
      modalProfileFromEvidence
        (ModalAnnotatedNode.semanticEvidence sourceNode) ≡
      OntoCleanNode.profileOf (ModalAnnotatedNode.displayedNode sourceNode)
    predicatePreserved :
      GeometricFibre.sourcePredicateName targetFibre ≡
      OntoCleanNode.predicateName
        (ModalAnnotatedNode.displayedNode sourceNode)

transportAnnotatedNode :
  ModalAnnotatedNode → BHFCoordinate → String → String → SameObjectWeld
transportAnnotatedNode n c r o =
  same-object-weld n
    (geometric-fibre
      c r o
      (OntoCleanNode.predicateName (ModalAnnotatedNode.displayedNode n)))
    (ModalAnnotatedNode.profileMatches n)
    refl

constitutionCoordinate : BHFCoordinate → BHFSlot
constitutionCoordinate c = BHFCoordinate.constitutionSlot c

historyCoordinate : BHFCoordinate → BHFSlot
historyCoordinate c = BHFCoordinate.historySlot c

roleCoordinate : BHFCoordinate → BHFSlot
roleCoordinate c = BHFCoordinate.roleSlot c

------------------------------------------------------------------------
-- Explicit pilot correspondence
------------------------------------------------------------------------

rigidPhysicalProfile : OntoCleanProfile
rigidPhysicalProfile =
  profile positive carryingIdentity positiveUnity negativeDependence

antiRigidRoleProfile : OntoCleanProfile
antiRigidRoleProfile =
  profile anti noCarryingIdentity antiUnity positiveDependence

physicalBuiltStructure : OntoCleanNode
physicalBuiltStructure = node "built structure" rigidPhysicalProfile

religiousSiteRole : OntoCleanNode
religiousSiteRole = node "religious site / role candidate" antiRigidRoleProfile

-- The source record attributes the metaproperty vocabulary to Guarino and
-- Welty; the following two applications are bounded DASHI annotations of
-- the pilot concepts, not claims that the paper mentions these Q-items.
physicalBuiltStructureModal : ModalAnnotatedNode
physicalBuiltStructureModal =
  modal-annotated-node
    physicalBuiltStructure
    canonicalKindProfileEvidence
    refl
    "Guarino-Welty OntoClean vocabulary applied to the bounded built-structure fixture"

religiousSiteRoleModal : ModalAnnotatedNode
religiousSiteRoleModal =
  modal-annotated-node
    religiousSiteRole
    canonicalRoleProfileEvidence
    refl
    "Guarino-Welty anti-rigid role vocabulary applied to the bounded role fixture"

pilotObservedEdge : ObservedSubsumption
  physicalBuiltStructure religiousSiteRole
pilotObservedEdge = observed-subsumption "bounded P279 pilot edge"

pilotForbiddenCell :
  computedReason physicalBuiltStructure religiousSiteRole ≡ rigidityViolation
pilotForbiddenCell = refl

pilotCoordinate : BHFCoordinate
pilotCoordinate = bhf-coordinate constitution agencyHistory roleFrame

pilotWeld : SameObjectWeld
pilotWeld = transportAnnotatedNode
  physicalBuiltStructureModal pilotCoordinate
  "P279 candidate; retain source and residual"
  "reopen role/frame if needed"

------------------------------------------------------------------------
-- JSON row schema and scope guard
------------------------------------------------------------------------

data ScopeStatus : Set where
  inScope outOfScope : ScopeStatus

data EvidenceBasis : Set where
  annotationRequired labelHeuristic sourceEvidence : EvidenceBasis

------------------------------------------------------------------------
-- Evidence is split deliberately:
--   claimEvidenceBasis: the pinned QLever receipt supports the returned
--     Wikidata statement;
--   profileEvidenceBasis: the OntoClean metaprofile (+R/+I/+U/+D etc.);
--   slotEvidenceBasis: the DASHI B/H/F coordinate.
-- A graph edge is not itself evidence for an OntoClean sign.
------------------------------------------------------------------------

record RowEvidence : Set where
  constructor row-evidence
  field
    claimEvidenceBasis profileEvidenceBasis slotEvidenceBasis : EvidenceBasis
    receiptReference evidenceStatement : String

data EntityKind : Set where
  qItem lexemeForm propertyEntity mediainfoEntity otherEntity : EntityKind

scopeGuard : EntityKind → ScopeStatus
scopeGuard qItem = inScope
scopeGuard lexemeForm = outOfScope
scopeGuard propertyEntity = outOfScope
scopeGuard mediainfoEntity = outOfScope
scopeGuard otherEntity = outOfScope

record JSONProfile : Set where
  constructor json-profile
  field
    rigidityValue : Maybe MetaSign
    carryingIdentityValue : Maybe IdentityMode
    supplyingIdentityValue : Maybe IdentityMode
    unityValue : Maybe UnityMode
    dependenceValue : Maybe DependenceMode

emptyJSONProfile : JSONProfile
emptyJSONProfile = json-profile nothing nothing nothing nothing nothing

record OntoCleanJSONRow : Set where
  constructor ontoclean-json-row
  field
    rowItem rowValue rowProperty : String
    rowScope : ScopeStatus
    scopeReason : String
    sourceProfileJSON targetProfileJSON : JSONProfile
    -- Retained for compatibility: this is the OntoClean profile basis.
    evidenceBasis : EvidenceBasis
    claimEvidenceBasisJSON profileEvidenceBasisJSON slotEvidenceBasisJSON : EvidenceBasis
    receiptReferenceJSON evidenceStatementJSON : String
    forbiddenReasonJSON : Maybe ForbiddenReason
    backboneStatusJSON : BackboneStatus
    projectionPreservedJSON : Maybe Bool
    bhfSlotJSON : BHFSlot
    actionCodeJSON authorityCodeJSON : String

proposalOnlyAuthority : String
proposalOnlyAuthority = "proposalOnly"

unresolvedJSONRow : String → String → String → OntoCleanJSONRow
unresolvedJSONRow item value property = ontoclean-json-row
  item value property inScope "annotationRequired"
  emptyJSONProfile emptyJSONProfile annotationRequired
  sourceEvidence annotationRequired annotationRequired
  "unbound-QLever-receipt" "statement requires profile annotation"
  nothing unresolvedStatus proposalOnlyAuthority

nonQJSONRow : String → String → String → OntoCleanJSONRow
nonQJSONRow item value property = ontoclean-json-row
  item value property outOfScope "nonQEntity"
  emptyJSONProfile emptyJSONProfile annotationRequired
  sourceEvidence annotationRequired annotationRequired
  "unbound-QLever-receipt" "non-Q entity excluded from physical pilot"
  nothing unresolvedStatus proposalOnlyAuthority

carryingIdentityJSON : IdentityMode → Maybe IdentityMode
carryingIdentityJSON carryingIdentity = just carryingIdentity
carryingIdentityJSON noCarryingIdentity = just noCarryingIdentity
carryingIdentityJSON supplyingIdentity = nothing
carryingIdentityJSON noSupplyingIdentity = nothing

supplyingIdentityJSON : IdentityMode → Maybe IdentityMode
supplyingIdentityJSON carryingIdentity = nothing
supplyingIdentityJSON noCarryingIdentity = nothing
supplyingIdentityJSON supplyingIdentity = just supplyingIdentity
supplyingIdentityJSON noSupplyingIdentity = just noSupplyingIdentity

jsonProfileOf : OntoCleanProfile → JSONProfile
jsonProfileOf p =
  json-profile
    (just (OntoCleanProfile.rigidity p))
    (carryingIdentityJSON (OntoCleanProfile.identity p))
    (supplyingIdentityJSON (OntoCleanProfile.identity p))
    (just (OntoCleanProfile.unity p))
    (just (OntoCleanProfile.dependence p))

-- These rows are explicit profile applications of the attributed
-- Guarino-Welty vocabulary.  The paper supplies the metaproperty
-- definitions; it does not assert facts about these Q-IDs.  The application
-- note is retained so the row cannot be mistaken for a direct quotation.
sourceBackedProfileRow :
  String → String → String →
  OntoCleanNode → OntoCleanNode → BHFSlot → OntoCleanJSONRow
sourceBackedProfileRow item value property source target slot =
  ontoclean-json-row
    item value property inScope "sourceProfileAttached"
    (jsonProfileOf (OntoCleanNode.profileOf source))
    (jsonProfileOf (OntoCleanNode.profileOf target))
    sourceEvidence sourceEvidence sourceEvidence sourceEvidence
    "10.1145/503124.503150"
    "Guarino-Welty metaproperty definitions; bounded DASHI profile application"
    (just (computedReason source target))
    (computedBackboneStatus source target)
    (just true)
    slot
    "annotated profile witness"
    proposalOnlyAuthority

sourceBackedAdmissibleRow : OntoCleanJSONRow
sourceBackedAdmissibleRow =
  sourceBackedProfileRow
    "Q100052791" "Q100052008" "P279"
    physicalBuiltStructure physicalBuiltStructure constitution

sourceBackedForbiddenRow : OntoCleanJSONRow
sourceBackedForbiddenRow =
  sourceBackedProfileRow
    "Q1000371" "Q11248500" "P279"
    religiousSiteRole physicalBuiltStructure roleFrame


------------------------------------------------------------------------
-- Projection-preservation weld
------------------------------------------------------------------------

data ResidualState : Set where
  noResidual retainedResidual reopeningRequired : ResidualState

record AnnotatedClaim : Set₁ where
  constructor annotated-claim
  field
    claimSource claimTarget : ModalAnnotatedNode
    claimCoordinate : BHFCoordinate
    claimResidual : ResidualState

record WikidataReviewRow : Set where
  constructor wikidata-review-row
  field
    rowSource rowTarget : OntoCleanNode
    rowCoordinate : BHFCoordinate
    rowResidual : ResidualState
    rowBackboneStatus : BackboneStatus
    rowForbiddenReason : ForbiddenReason

displayedNodeOf : ModalAnnotatedNode → OntoCleanNode
displayedNodeOf = ModalAnnotatedNode.displayedNode

semanticNodeOf : ModalAnnotatedNode → OntoCleanNode
semanticNodeOf n =
  node
    (OntoCleanNode.predicateName (displayedNodeOf n))
    (modalProfileFromEvidence (ModalAnnotatedNode.semanticEvidence n))

claimSemanticReason : AnnotatedClaim → ForbiddenReason
claimSemanticReason c =
  computedReason
    (semanticNodeOf (AnnotatedClaim.claimSource c))
    (semanticNodeOf (AnnotatedClaim.claimTarget c))

claimDisplayedReason : AnnotatedClaim → ForbiddenReason
claimDisplayedReason c =
  computedReason
    (displayedNodeOf (AnnotatedClaim.claimSource c))
    (displayedNodeOf (AnnotatedClaim.claimTarget c))

claimReasonAgreement :
  (c : AnnotatedClaim) →
  claimSemanticReason c ≡ claimDisplayedReason c
claimReasonAgreement c =
  trans
    (cong
      (λ p →
        computedReason
          (node
            (OntoCleanNode.predicateName
              (displayedNodeOf (AnnotatedClaim.claimSource c)))
            (modalProfileFromEvidence
              (ModalAnnotatedNode.semanticEvidence
                (AnnotatedClaim.claimSource c))))
          (node
            (OntoCleanNode.predicateName
              (displayedNodeOf (AnnotatedClaim.claimTarget c)))
            p))
      (ModalAnnotatedNode.profileMatches (AnnotatedClaim.claimTarget c))
    )
    (cong
      (λ p →
        computedReason
          (node
            (OntoCleanNode.predicateName
              (displayedNodeOf (AnnotatedClaim.claimSource c)))
            p)
          (displayedNodeOf (AnnotatedClaim.claimTarget c)))
      (ModalAnnotatedNode.profileMatches (AnnotatedClaim.claimSource c))

claimBackboneStatus : AnnotatedClaim → BackboneStatus
claimBackboneStatus c = statusOfReason (claimSemanticReason c)

claimForbiddenReason : AnnotatedClaim → ForbiddenReason
claimForbiddenReason = claimSemanticReason

claimDisplayedStatusAgreement :
  (c : AnnotatedClaim) →
  computedBackboneStatus
    (displayedNodeOf (AnnotatedClaim.claimSource c))
    (displayedNodeOf (AnnotatedClaim.claimTarget c))
    ≡ claimBackboneStatus c
claimDisplayedStatusAgreement c =
  sym (cong statusOfReason (claimReasonAgreement c))

projectClaim : AnnotatedClaim → WikidataReviewRow
projectClaim c = wikidata-review-row
  (displayedNodeOf (AnnotatedClaim.claimSource c))
  (displayedNodeOf (AnnotatedClaim.claimTarget c))
  (AnnotatedClaim.claimCoordinate c)
  (AnnotatedClaim.claimResidual c)
  (claimBackboneStatus c)
  (claimForbiddenReason c)

projection-preserves-verdict :
  (c : AnnotatedClaim) →
  WikidataReviewRow.rowBackboneStatus (projectClaim c) ≡
  statusOfReason (claimSemanticReason c)
projection-preserves-verdict c = refl

projection-preserves-forbidden-reason :
  (c : AnnotatedClaim) →
  WikidataReviewRow.rowForbiddenReason (projectClaim c) ≡
  claimSemanticReason c
projection-preserves-forbidden-reason c = refl

projection-preserves-residual :
  (c : AnnotatedClaim) →
  WikidataReviewRow.rowResidual (projectClaim c) ≡
  AnnotatedClaim.claimResidual c
projection-preserves-residual c = refl

------------------------------------------------------------------------
-- Row-level integration surface
--
-- The JSON bytes remain the external evidence artifact. These typed
-- records bind each artifact to its hash, row cardinality, and
-- proposal-only policy. A later parser may inhabit individual rows;
-- this manifest does not pretend that a hash alone is a row proof.
------------------------------------------------------------------------

record TypedReviewRow : Set where
  constructor typed-review-row
  field
    rowNumber : Nat
    itemId valueId propertyId : String
    sourceSlot : BHFSlot
    targetNode : OntoCleanNode
    proposalOnly : Bool
    proposalOnlyProof : proposalOnly ≡ true

record TypedReviewArtifact : Set where
  constructor typed-review-artifact
  field
    artifactName sourceBlobSha : String
    rowCount : Nat
    manifestBound : Bool
    manifestBoundProof : manifestBound ≡ true
    rowsIndividuallyTyped : Bool
    rowsIndividuallyTypedProof : rowsIndividuallyTyped ≡ false
    allRowsProposalOnly : Bool
    allRowsProposalOnlyProof : allRowsProposalOnly ≡ true

review5Typed : TypedReviewArtifact
review5Typed = typed-review-artifact
  "wikidata-bhf-review-5.json"
  "11e9c1f762e26edf10ea3e997c1281d48b2b8818"
  100 true refl false refl true refl

review6Typed : TypedReviewArtifact
review6Typed = typed-review-artifact
  "wikidata-bhf-review-6.json"
  "43286c6f580b40be7b1527ae2620764d9b98577d"
  100 true refl false refl true refl

-- The coordinate transport is present, but semantic geometric closure is
-- not claimed until the B/H/F map is tied to modal Subsumes and its
-- metaproperty proofs.
geometricCorrespondenceClosed : Bool
geometricCorrespondenceClosed = false
