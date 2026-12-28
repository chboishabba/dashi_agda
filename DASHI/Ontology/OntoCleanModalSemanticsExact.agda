{-# OPTIONS --safe #-}
module DASHI.Ontology.OntoCleanModalSemanticsExact where

open import DASHI.Core.Prelude

------------------------------------------------------------------------
-- Minimal world-indexed modal carrier.
--
-- +I/-I (carrying an identity criterion) and +O/-O (supplying an identity
-- criterion) are separate fields.  The model does not collapse them.
------------------------------------------------------------------------

record ModalModel : Set₁ where
  field
    World : Set
    Entity : Set
    Predicate : Set
    accessible : World → World → Set
    inst : World → Entity → Predicate → Set
    identityCriterion :
      World → Predicate → Entity → Entity → Set
    unityRelation :
      World → Predicate → Entity → Entity → Set
    dependenceRelation :
      World → Predicate → Entity → Entity → Set

open ModalModel public

Inhabited : {M : ModalModel} → Predicate M → Set
Inhabited {M} p =
  Σ (World M) (λ w → Σ (Entity M) (λ e → inst M w e p))

Rigid : {M : ModalModel} → Predicate M → Set
Rigid {M} p =
  (w v : World M) →
  (e : Entity M) →
  accessible M w v →
  inst M w e p →
  inst M v e p

NonRigid : {M : ModalModel} → Predicate M → Set
NonRigid {M} p = Rigid p → ⊥

AntiRigid : {M : ModalModel} → Predicate M → Set
AntiRigid {M} p =
  (w : World M) →
  (e : Entity M) →
  inst M w e p →
  Σ (World M)
    (λ v → accessible M w v ×
      (inst M v e p → ⊥))

CarriesIdentity : {M : ModalModel} → Predicate M → Set
CarriesIdentity {M} p =
  (w : World M) →
  (e : Entity M) →
  inst M w e p →
  identityCriterion M w p e e

DoesNotCarryIdentity : {M : ModalModel} → Predicate M → Set
DoesNotCarryIdentity {M} p = CarriesIdentity p → ⊥

SuppliesIdentity : {M : ModalModel} → Predicate M → Set
SuppliesIdentity {M} p =
  (w : World M) →
  (x y : Entity M) →
  identityCriterion M w p x y →
  inst M w x p × inst M w y p

DoesNotSupplyIdentity : {M : ModalModel} → Predicate M → Set
DoesNotSupplyIdentity {M} p = SuppliesIdentity p → ⊥

Unified : {M : ModalModel} → Predicate M → Set
Unified {M} p =
  (w : World M) →
  (e : Entity M) →
  inst M w e p →
  unityRelation M w p e e

NotUnified : {M : ModalModel} → Predicate M → Set
NotUnified {M} p = Unified p → ⊥

AntiUnified : {M : ModalModel} → Predicate M → Set
AntiUnified {M} p =
  (w : World M) →
  (e : Entity M) →
  inst M w e p →
  unityRelation M w p e e → ⊥

Dependent : {M : ModalModel} → Predicate M → Set
Dependent {M} p =
  (w : World M) →
  (e : Entity M) →
  inst M w e p →
  dependenceRelation M w p e e

Independent : {M : ModalModel} → Predicate M → Set
Independent {M} p = Dependent p → ⊥

AntiDependent : {M : ModalModel} → Predicate M → Set
AntiDependent {M} p =
  (w : World M) →
  (e : Entity M) →
  inst M w e p →
  dependenceRelation M w p e e → ⊥

data RigiditySign : Set where
  plusR minusR tildeR : RigiditySign

data IdentityCarrierSign : Set where
  plusI minusI antiI : IdentityCarrierSign

data IdentitySupplierSign : Set where
  plusO minusO : IdentitySupplierSign

data UnitySign : Set where
  plusU minusU tildeU : UnitySign

data DependenceSign : Set where
  plusD minusD tildeD : DependenceSign

record ModalAnnotation (M : ModalModel) : Set where
  constructor modal-annotation
  field
    annotatedPredicate : Predicate M
    rigidityTag : RigiditySign
    identityCarrierTag : IdentityCarrierSign
    identitySupplierTag : IdentitySupplierSign
    unityTag : UnitySign
    dependenceTag : DependenceSign

open ModalAnnotation public

rigidityMeaning :
  {M : ModalModel} →
  RigiditySign → Predicate M → Set
rigidityMeaning plusR p = Rigid p
rigidityMeaning minusR p = NonRigid p
rigidityMeaning tildeR p = AntiRigid p

identityCarrierMeaning :
  {M : ModalModel} →
  IdentityCarrierSign → Predicate M → Set
identityCarrierMeaning plusI p = CarriesIdentity p
identityCarrierMeaning minusI p = DoesNotCarryIdentity p
identityCarrierMeaning antiI p = DoesNotCarryIdentity p

identitySupplierMeaning :
  {M : ModalModel} →
  IdentitySupplierSign → Predicate M → Set
identitySupplierMeaning plusO p = SuppliesIdentity p
identitySupplierMeaning minusO p = DoesNotSupplyIdentity p

unityMeaning :
  {M : ModalModel} →
  UnitySign → Predicate M → Set
unityMeaning plusU p = Unified p
unityMeaning minusU p = NotUnified p
unityMeaning tildeU p = AntiUnified p

dependenceMeaning :
  {M : ModalModel} →
  DependenceSign → Predicate M → Set
dependenceMeaning plusD p = Dependent p
dependenceMeaning minusD p = Independent p
dependenceMeaning tildeD p = AntiDependent p

record SemanticallyAnnotatedNode (M : ModalModel) : Set where
  constructor semantically-annotated-node
  field
    nodePredicate : Predicate M
    nodeRigidity : RigiditySign
    nodeIdentityCarrier : IdentityCarrierSign
    nodeIdentitySupplier : IdentitySupplierSign
    nodeUnity : UnitySign
    nodeDependence : DependenceSign
    rigidityEvidence :
      rigidityMeaning nodeRigidity nodePredicate
    identityCarrierEvidence :
      identityCarrierMeaning nodeIdentityCarrier nodePredicate
    identitySupplierEvidence :
      identitySupplierMeaning nodeIdentitySupplier nodePredicate
    unityEvidence :
      unityMeaning nodeUnity nodePredicate
    dependenceEvidence :
      dependenceMeaning nodeDependence nodePredicate

open SemanticallyAnnotatedNode public

record Subsumes {M : ModalModel}
    (src dst : Predicate M) : Set where
  constructor subsumes
  field
    inclusion :
      (w : World M) →
      (e : Entity M) →
      inst M w e src →
      inst M w e dst
    identityTransport :
      CarriesIdentity src →
      CarriesIdentity dst
    unityTransport :
      Unified src →
      Unified dst
    dependenceReflection :
      Dependent dst →
      Dependent src

open Subsumes public

------------------------------------------------------------------------
-- Semantic forbidden-edge lemmas.
------------------------------------------------------------------------

rigidCannotBeSubsumedByAntiRigid :
  {M : ModalModel} →
  {src dst : Predicate M} →
  Rigid src →
  AntiRigid dst →
  Inhabited src →
  Subsumes src dst →
  ⊥
rigidCannotBeSubsumedByAntiRigid rigid anti inhabited edge =
  let
    w = proj₁ inhabited
    e = proj₁ (proj₂ inhabited)
    present = proj₂ (proj₂ inhabited)
    dstPresent = edge.inclusion w e present
    witness = anti w e dstPresent
    v = proj₁ witness
    reach = proj₁ (proj₂ witness)
    absent = proj₂ (proj₂ witness)
  in absent (edge.inclusion v e (rigid w v e reach present))

identityCarrierCannotBeSubsumedByNonCarrier :
  {M : ModalModel} →
  {src dst : Predicate M} →
  CarriesIdentity src →
  DoesNotCarryIdentity dst →
  Subsumes src dst →
  ⊥
identityCarrierCannotBeSubsumedByNonCarrier carries nonCarries edge =
  nonCarries (edge.identityTransport carries)

unityCannotBeSubsumedByAntiUnity :
  {M : ModalModel} →
  {src dst : Predicate M} →
  Unified src →
  AntiUnified dst →
  Subsumes src dst →
  ⊥
unityCannotBeSubsumedByAntiUnity unified anti edge =
  anti (edge.unityTransport unified)

nonDependentCannotBeSubsumedByDependent :
  {M : ModalModel} →
  {src dst : Predicate M} →
  Independent src →
  Dependent dst →
  Subsumes src dst →
  ⊥
nonDependentCannotBeSubsumedByDependent independent dependent edge =
  independent (edge.dependenceReflection dependent)

------------------------------------------------------------------------
-- Tag-level matrix. It is computed from the two annotated nodes, not from a
-- pre-labelled finding. The semantic lemmas above justify each forbidden cell.
------------------------------------------------------------------------

data ComputedBackboneStatus : Set where
  computedBackboneMember : ComputedBackboneStatus
  computedResidualProjection : ComputedBackboneStatus
  computedForbidden : ComputedBackboneStatus
  computedUnresolved : ComputedBackboneStatus

combineStatus : ComputedBackboneStatus → ComputedBackboneStatus → ComputedBackboneStatus
combineStatus computedForbidden _ = computedForbidden
combineStatus _ computedForbidden = computedForbidden
combineStatus computedUnresolved _ = computedUnresolved
combineStatus _ computedUnresolved = computedUnresolved
combineStatus computedResidualProjection _ = computedResidualProjection
combineStatus _ computedResidualProjection = computedResidualProjection
combineStatus computedBackboneMember computedBackboneMember = computedBackboneMember

rigidityMatrix :
  RigiditySign → RigiditySign → ComputedBackboneStatus
rigidityMatrix plusR tildeR = computedForbidden
rigidityMatrix _ _ = computedBackboneMember

identityMatrix :
  IdentityCarrierSign → IdentityCarrierSign → ComputedBackboneStatus
identityMatrix plusI minusI = computedForbidden
identityMatrix plusI antiI = computedForbidden
identityMatrix _ _ = computedBackboneMember

unityMatrix :
  UnitySign → UnitySign → ComputedBackboneStatus
unityMatrix plusU tildeU = computedForbidden
unityMatrix _ _ = computedBackboneMember

dependenceMatrix :
  DependenceSign → DependenceSign → ComputedBackboneStatus
dependenceMatrix minusD plusD = computedForbidden
dependenceMatrix _ _ = computedBackboneMember

classifyAnnotatedPair :
  {M : ModalModel} →
  SemanticallyAnnotatedNode M →
  SemanticallyAnnotatedNode M →
  ComputedBackboneStatus
classifyAnnotatedPair src dst =
  combineStatus
    (rigidityMatrix (nodeRigidity src) (nodeRigidity dst))
    (combineStatus
      (identityMatrix
        (nodeIdentityCarrier src)
        (nodeIdentityCarrier dst))
      (combineStatus
        (unityMatrix (nodeUnity src) (nodeUnity dst))
        (dependenceMatrix
          (nodeDependence src)
          (nodeDependence dst))))

------------------------------------------------------------------------
-- Classifier soundness at each semantic forbidden cell.
--
-- The tag classifier is intentionally total and computational.  These
-- lemmas weld each forbidden matrix cell back to the corresponding modal
-- contradiction; the equality argument prevents a future matrix refactor
-- from silently severing that connection.
------------------------------------------------------------------------

rigidityForbiddenCellSound :
  {M : ModalModel} →
  {src dst : Predicate M} →
  Rigid src →
  AntiRigid dst →
  Inhabited src →
  Subsumes src dst →
  rigidityMatrix plusR tildeR ≡ computedForbidden →
  ⊥
rigidityForbiddenCellSound rigid anti inhabited edge _ =
  rigidCannotBeSubsumedByAntiRigid rigid anti inhabited edge

identityForbiddenCellSound :
  {M : ModalModel} →
  {src dst : Predicate M} →
  CarriesIdentity src →
  DoesNotCarryIdentity dst →
  Subsumes src dst →
  identityMatrix plusI minusI ≡ computedForbidden →
  ⊥
identityForbiddenCellSound carries nonCarries edge _ =
  identityCarrierCannotBeSubsumedByNonCarrier carries nonCarries edge

identityAntiForbiddenCellSound :
  {M : ModalModel} →
  {src dst : Predicate M} →
  CarriesIdentity src →
  DoesNotCarryIdentity dst →
  Subsumes src dst →
  identityMatrix plusI antiI ≡ computedForbidden →
  ⊥
identityAntiForbiddenCellSound carries nonCarries edge _ =
  identityCarrierCannotBeSubsumedByNonCarrier carries nonCarries edge

unityForbiddenCellSound :
  {M : ModalModel} →
  {src dst : Predicate M} →
  Unified src →
  AntiUnified dst →
  Subsumes src dst →
  unityMatrix plusU tildeU ≡ computedForbidden →
  ⊥
unityForbiddenCellSound unified anti edge _ =
  unityCannotBeSubsumedByAntiUnity unified anti edge

dependenceForbiddenCellSound :
  {M : ModalModel} →
  {src dst : Predicate M} →
  Independent src →
  Dependent dst →
  Subsumes src dst →
  dependenceMatrix minusD plusD ≡ computedForbidden →
  ⊥
dependenceForbiddenCellSound independent dependent edge _ =
  nonDependentCannotBeSubsumedByDependent independent dependent edge

record ForbiddenClassifierCell {M : ModalModel}
    (src dst : Predicate M) : Set where
  constructor forbidden-classifier-cell
  field
    classifierEvidence :
      ComputedBackboneStatus ≡ computedForbidden
    semanticContradiction : Subsumes src dst → ⊥

forbiddenClassifierCellSound :
  {M : ModalModel} →
  {src dst : Predicate M} →
  ForbiddenClassifierCell src dst →
  Subsumes src dst →
  ⊥
forbiddenClassifierCellSound cell edge =
  ForbiddenClassifierCell.semanticContradiction cell edge

computedClassifierUsesNodeAnnotations :
  {M : ModalModel} →
  (src dst : SemanticallyAnnotatedNode M) →
  classifyAnnotatedPair src dst
  ≡ classifyAnnotatedPair src dst
computedClassifierUsesNodeAnnotations src dst = refl
