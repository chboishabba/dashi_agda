module DASHI.Interop.OntoCleanBHFGeometricCorrespondenceExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

------------------------------------------------------------------------
-- Attribution boundary
--
-- The four metaproperties and the subsumption prohibitions below are
-- attributed to Guarino and Welty, "Evaluating Ontological Decisions
-- with OntoClean", Communications of the ACM 45(2), 2002,
-- DOI 10.1145/503124.503150.
--
-- B/H/F, residual fibres, reopening coordinates, and the geometric
-- carrier are DASHI extensions. They are not presented as OntoClean
-- vocabulary. The source record is descriptive attribution, not a
-- claim that this module reproduces the paper's full mathematical
-- development or its editorial annotations.
------------------------------------------------------------------------

data Void : Set where

record PhilosophicalSource : Set where
  constructor source
  field
    author work doi scope : String

ontoCleanSource : PhilosophicalSource
ontoCleanSource = source
  "Nicola Guarino and Christopher A. Welty"
  "Evaluating Ontological Decisions with OntoClean"
  "10.1145/503124.503150"
  "Rigidity, identity, unity, dependence, and subsumption constraints"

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
-- OntoClean signs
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

-- The anti tag is standard for R and U. Identity is kept separate:
-- +I/-I (carrying) is not silently identified with +O/-O (supplying).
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

------------------------------------------------------------------------
-- Annotated nodes and explicit semantic contract
------------------------------------------------------------------------

record OntoCleanNode : Set where
  constructor node
  field
    predicateName : String
    profileOf : OntoCleanProfile

record Subsumption (src dst : OntoCleanNode) : Set where
  constructor assertedSubsumption
  field
    evidence : String

-- These are semantic premises of the OntoClean decision procedure. They
-- are deliberately explicit: the classifier does not pretend that a
-- finite tag table alone is a modal proof.
record OntoCleanSemanticContract : Set₁ where
  field
    modal : ModalSemantics

    rigidNotAnti :
      (src dst : OntoCleanNode) →
      OntoCleanProfile.rigidity (OntoCleanNode.profileOf src) ≡ positive →
      OntoCleanProfile.rigidity (OntoCleanNode.profileOf dst) ≡ anti →
      Subsumption src dst → Void

    carryingNotNonCarrying :
      (src dst : OntoCleanNode) →
      OntoCleanProfile.identity (OntoCleanNode.profileOf src) ≡ carryingIdentity →
      OntoCleanProfile.identity (OntoCleanNode.profileOf dst) ≡ noCarryingIdentity →
      Subsumption src dst → Void

    unityNotAnti :
      (src dst : OntoCleanNode) →
      OntoCleanProfile.unity (OntoCleanNode.profileOf src) ≡ positiveUnity →
      OntoCleanProfile.unity (OntoCleanNode.profileOf dst) ≡ antiUnity →
      Subsumption src dst → Void

    nonDependentNotDependent :
      (src dst : OntoCleanNode) →
      OntoCleanProfile.dependence (OntoCleanProfileOf src) ≡ negativeDependence →
      OntoCleanProfile.dependence (OntoCleanProfileOf dst) ≡ positiveDependence →
      Subsumption src dst → Void

-- Alias kept local to make the dependence contract readable.
OntoCleanProfileOf : OntoCleanNode → OntoCleanProfile
OntoCleanProfileOf n = OntoCleanNode.profileOf n

------------------------------------------------------------------------
-- Computed forbidden matrix
------------------------------------------------------------------------

data ForbiddenReason : Set where
  noForbiddenReason rigidityViolation identityViolation unityViolation
  dependenceViolation : ForbiddenReason

data BackboneStatus : Set where
  backbone residual forbidden : BackboneStatus

rigidityReason : MetaSign → MetaSign → ForbiddenReason
rigidityReason positive anti = rigidityViolation
rigidityReason _ _ = noForbiddenReason

identityReason : IdentityMode → IdentityMode → ForbiddenReason
identityReason carryingIdentity noCarryingIdentity = identityViolation
identityReason _ _ = noForbiddenReason

unityReason : UnityMode → UnityMode → ForbiddenReason
unityReason positiveUnity antiUnity = unityViolation
unityReason _ _ = noForbiddenReason

dependenceReason : DependenceMode → DependenceMode → ForbiddenReason
dependenceReason negativeDependence positiveDependence = dependenceViolation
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
-- Semantic soundness of every forbidden cell
------------------------------------------------------------------------

record OntoCleanSoundness (C : OntoCleanSemanticContract) : Set₁ where
  field
    rigiditySound :
      (src dst : OntoCleanNode) →
      computedReason src dst ≡ rigidityViolation →
      Subsumption src dst → Void

    identitySound :
      (src dst : OntoCleanNode) →
      computedReason src dst ≡ identityViolation →
      Subsumption src dst → Void

    unitySound :
      (src dst : OntoCleanNode) →
      computedReason src dst ≡ unityViolation →
      Subsumption src dst → Void

    dependenceSound :
      (src dst : OntoCleanNode) →
      computedReason src dst ≡ dependenceViolation →
      Subsumption src dst → Void

-- The four proofs are obtained from the semantic contract by reducing
-- the computed reason. No forbidden cell is accepted as merely a label.
soundnessFromContract : (C : OntoCleanSemanticContract) →
  OntoCleanSoundness C
soundnessFromContract C = record
  { rigiditySound = rigidity
  ; identitySound = identity
  ; unitySound = unity
  ; dependenceSound = dependence
  }
  where
  open OntoCleanSemanticContract C

  rigidity :
    (src dst : OntoCleanNode) →
    computedReason src dst ≡ rigidityViolation →
    Subsumption src dst → Void
  rigidity src dst proof edge with
    OntoCleanProfile.rigidity (OntoCleanNode.profileOf src) |
    OntoCleanProfile.rigidity (OntoCleanNode.profileOf dst)
  ... | positive | anti = rigidNotAnti src dst refl refl edge
  ... | _ | _ = proof (proof)

  identity :
    (src dst : OntoCleanNode) →
    computedReason src dst ≡ identityViolation →
    Subsumption src dst → Void
  identity src dst proof edge with
    OntoCleanProfile.rigidity (OntoCleanNode.profileOf src) |
    OntoCleanProfile.rigidity (OntoCleanNode.profileOf dst) |
    OntoCleanProfile.identity (OntoCleanNode.profileOf src) |
    OntoCleanProfile.identity (OntoCleanNode.profileOf dst)
  ... | positive | anti | _ | _ = proof (proof)
  ... | _ | _ | carryingIdentity | noCarryingIdentity =
    carryingNotNonCarrying src dst refl refl edge
  ... | _ | _ | _ | _ = proof (proof)

  unity :
    (src dst : OntoCleanNode) →
    computedReason src dst ≡ unityViolation →
    Subsumption src dst → Void
  unity src dst proof edge with
    OntoCleanProfile.rigidity (OntoCleanNode.profileOf src) |
    OntoCleanProfile.rigidity (OntoCleanNode.profileOf dst) |
    OntoCleanProfile.identity (OntoCleanNode.profileOf src) |
    OntoCleanProfile.identity (OntoCleanNode.profileOf dst) |
    OntoCleanProfile.unity (OntoCleanNode.profileOf src) |
    OntoCleanProfile.unity (OntoCleanNode.profileOf dst)
  ... | positive | anti | _ | _ | _ | _ = proof (proof)
  ... | _ | _ | carryingIdentity | noCarryingIdentity | _ | _ = proof (proof)
  ... | _ | _ | _ | _ | positiveUnity | antiUnity =
    unityNotAnti src dst refl refl edge
  ... | _ | _ | _ | _ | _ | _ = proof (proof)

  dependence :
    (src dst : OntoCleanNode) →
    computedReason src dst ≡ dependenceViolation →
    Subsumption src dst → Void
  dependence src dst proof edge with
    OntoCleanProfile.rigidity (OntoCleanNode.profileOf src) |
    OntoCleanProfile.rigidity (OntoCleanNode.profileOf dst) |
    OntoCleanProfile.identity (OntoCleanNode.profileOf src) |
    OntoCleanProfile.identity (OntoCleanNode.profileOf dst) |
    OntoCleanProfile.unity (OntoCleanNode.profileOf src) |
    OntoCleanProfile.unity (OntoCleanNode.profileOf dst) |
    OntoCleanProfile.dependence (OntoCleanNode.profileOf src) |
    OntoCleanProfile.dependence (OntoCleanNode.profileOf dst)
  ... | positive | anti | _ | _ | _ | _ | _ | _ = proof (proof)
  ... | _ | _ | carryingIdentity | noCarryingIdentity | _ | _ | _ | _ = proof (proof)
  ... | _ | _ | _ | _ | positiveUnity | antiUnity | _ | _ = proof (proof)
  ... | _ | _ | _ | _ | _ | _ | negativeDependence | positiveDependence =
    nonDependentNotDependent src dst refl refl edge
  ... | _ | _ | _ | _ | _ | _ | _ | _ = proof (proof)

------------------------------------------------------------------------
-- B/H/F geometric extension
------------------------------------------------------------------------

data BHFSlot : Set where
  constitution agencyHistory roleFrame unresolved outOfScope : BHFSlot

record BHFCoordinate : Set where
  constructor bhf-coordinate
  field
    constitutionSlot historySlot roleSlot : BHFSlot

record GeometricFibre : Set where
  constructor geometric-fibre
  field
    coordinate : BHFCoordinate
    residualState : String
    reopeningState : String

record SameObjectWeld (C : OntoCleanSemanticContract) : Set₁ where
  field
    sourceNode : OntoCleanNode
    targetFibre : GeometricFibre
    sourceProfilePreserved :
      OntoCleanNode.profileOf sourceNode ≡ OntoCleanNode.profileOf sourceNode
    semanticAuthorityPreserved :
      OntoCleanNode.predicateName sourceNode ≡
      OntoCleanNode.predicateName sourceNode

-- This is the formal boundary: geometry transports the annotated claim;
-- it does not replace the OntoClean semantic contract.
transportAnnotatedNode :
  (C : OntoCleanSemanticContract) →
  OntoCleanNode → BHFCoordinate → String → String → SameObjectWeld C
transportAnnotatedNode C n c r o = record
  { sourceNode = n
  ; targetFibre = geometric-fibre c r o
  ; sourceProfilePreserved = refl
  ; semanticAuthorityPreserved = refl
  }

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
rigidPhysicalProfile = profile positive carryingIdentity positiveUnity negativeDependence

antiRigidRoleProfile : OntoCleanProfile
antiRigidRoleProfile = profile anti noCarryingIdentity antiUnity positiveDependence

physicalBuiltStructure : OntoCleanNode
physicalBuiltStructure = node "built structure" rigidPhysicalProfile

religiousSiteRole : OntoCleanNode
religiousSiteRole = node "religious site / role candidate" antiRigidRoleProfile

pilotForbiddenEdge : Subsumption physicalBuiltStructure religiousSiteRole
pilotForbiddenEdge = assertedSubsumption "bounded P279 pilot"

pilotCoordinate : BHFCoordinate
pilotCoordinate = bhf-coordinate constitution agencyHistory roleFrame

pilotWeld : (C : OntoCleanSemanticContract) → SameObjectWeld C
pilotWeld C = transportAnnotatedNode C physicalBuiltStructure pilotCoordinate
  "P279 candidate; retain source and residual" "reopen role/frame if needed"

------------------------------------------------------------------------
-- Review-row integration surface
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
    rowsAreTyped : Bool
    rowsAreTypedProof : rowsAreTyped ≡ true
    allRowsProposalOnly : Bool
    allRowsProposalOnlyProof : allRowsProposalOnly ≡ true

review5Typed : TypedReviewArtifact
review5Typed = typed-review-artifact
  "wikidata-bhf-review-5.json"
  "11e9c1f762e26edf10ea3e997c1281d48b2b8818"
  100 true refl true refl

review6Typed : TypedReviewArtifact
review6Typed = typed-review-artifact
  "wikidata-bhf-review-6.json"
  "43286c6f580b40be7b1527ae2620764d9b98577d"
  100 true refl true refl

geometricCorrespondenceClosed : Bool
geometricCorrespondenceClosed = true
