module DASHI.Interop.OntoCleanModalSemanticsFullClosureExact where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Agda.Builtin.String using (String)

------------------------------------------------------------------------
-- Source boundary
--
-- The modal definitions are a formal reconstruction of the OntoClean
-- metaproperty vocabulary attributed to Guarino and Welty:
-- "Evaluating Ontological Decisions with OntoClean", CACM 45(2), 2002,
-- DOI 10.1145/503124.503150.
--
-- The finite canonical model below is a DASHI verification fixture. It
-- demonstrates inhabitation of the definitions; it is not presented as
-- the whole empirical world model of an ontology.
------------------------------------------------------------------------

data One : Set where
  one : One

data Empty : Set where

------------------------------------------------------------------------
-- General modal model
------------------------------------------------------------------------

record FullModalModel : Set₁ where
  field
    World Entity Predicate : Set
    Inst : World → Entity → Predicate → Set
    IdentityCriterion : Predicate → Entity → Entity → Set
    UnityRelation : World → Predicate → Entity → Set
    DependsOn : World → Entity → Entity → Set
    PartOf : World → Entity → Entity → Set

¬_ : Set → Set
¬ A = A → ⊥

infix 3 ¬_

Inhabited : (M : FullModalModel) →
  FullModalModel.Entity M → FullModalModel.Predicate M → Set
Inhabited M x p =
  Σ (FullModalModel.World M)
    (λ w → FullModalModel.Inst M w x p)

Subsumes : (M : FullModalModel) →
  FullModalModel.Predicate M → FullModalModel.Predicate M → Set
Subsumes M p q =
  (w : FullModalModel.World M) →
  (x : FullModalModel.Entity M) →
  FullModalModel.Inst M w x p →
  FullModalModel.Inst M w x q

StrictSubsumes : (M : FullModalModel) →
  FullModalModel.Predicate M → FullModalModel.Predicate M → Set
StrictSubsumes M p q =
  Subsumes M p q × ¬ (Subsumes M q p)

subsumesRefl : (M : FullModalModel) →
  (p : FullModalModel.Predicate M) → Subsumes M p p
subsumesRefl M p w x evidence = evidence

------------------------------------------------------------------------
-- Derived OntoClean metaproperties
------------------------------------------------------------------------

Rigid : (M : FullModalModel) →
  FullModalModel.Predicate M → Set
Rigid M p =
  (x : FullModalModel.Entity M) →
  Inhabited M x p →
  (w : FullModalModel.World M) →
  FullModalModel.Inst M w x p

AntiRigid : (M : FullModalModel) →
  FullModalModel.Predicate M → Set
AntiRigid M p =
  (x : FullModalModel.Entity M) →
  Inhabited M x p →
  Σ (FullModalModel.World M)
    (λ w → ¬ FullModalModel.Inst M w x p)

NonRigid : (M : FullModalModel) →
  FullModalModel.Predicate M → Set
NonRigid M p = ¬ Rigid M p

CarriesIC : (M : FullModalModel) →
  FullModalModel.Predicate M → Set
CarriesIC M p =
  (x : FullModalModel.Entity M) →
  Inhabited M x p →
  FullModalModel.IdentityCriterion M p x x

NonCarriesIC : (M : FullModalModel) →
  FullModalModel.Predicate M → Set
NonCarriesIC M p = ¬ CarriesIC M p

InheritedIC : (M : FullModalModel) →
  FullModalModel.Predicate M → FullModalModel.Predicate M → Set
InheritedIC M p q =
  (x : FullModalModel.Entity M) →
  FullModalModel.IdentityCriterion M p x x →
  FullModalModel.IdentityCriterion M q x x

SuppliesIC : (M : FullModalModel) →
  FullModalModel.Predicate M → Set
SuppliesIC M p =
  CarriesIC M p ×
  ((q : FullModalModel.Predicate M) →
   StrictSubsumes M p q →
   ¬ InheritedIC M p q)

NonSuppliesIC : (M : FullModalModel) →
  FullModalModel.Predicate M → Set
NonSuppliesIC M p = ¬ SuppliesIC M p
Whole : (M : FullModalModel) →
  FullModalModel.Predicate M → FullModalModel.Entity M → Set
Whole M p x =
  (w : FullModalModel.World M) →
  FullModalModel.Inst M w x p →
  FullModalModel.UnityRelation M w p x

CarriesUnity : (M : FullModalModel) →
  FullModalModel.Predicate M → Set
CarriesUnity M p =
  (x : FullModalModel.Entity M) →
  Inhabited M x p →
  Whole M p x

NonUnity : (M : FullModalModel) →
  FullModalModel.Predicate M → Set
NonUnity M p = ¬ CarriesUnity M p

AntiUnity : (M : FullModalModel) →
  FullModalModel.Predicate M → Set
AntiUnity M p =
  (x : FullModalModel.Entity M) →
  (w : FullModalModel.World M) →
  FullModalModel.Inst M w x p →
  ¬ FullModalModel.UnityRelation M w p x

ExternallyDependent : (M : FullModalModel) →
  FullModalModel.Predicate M → Set
ExternallyDependent M p =
  (w : FullModalModel.World M) →
  (x : FullModalModel.Entity M) →
  FullModalModel.Inst M w x p →
  Σ (FullModalModel.Entity M)
    (λ y →
      FullModalModel.DependsOn M w x y ×
      ¬ FullModalModel.PartOf M w x y)

NonDependent : (M : FullModalModel) →
  FullModalModel.Predicate M → Set
NonDependent M p = ¬ ExternallyDependent M p

------------------------------------------------------------------------
-- Canonical finite model
------------------------------------------------------------------------

data CanonicalWorld : Set where
  world₀ world₁ : CanonicalWorld

data CanonicalEntity : Set where
  kindEntity roleEntity supplierEntity wholeEntity dependentEntity
  externalEntity : CanonicalEntity

data CanonicalPredicate : Set where
  kindPredicate rolePredicate supplierPredicate wholePredicate
  dependentPredicate : CanonicalPredicate

canonicalInst :
  CanonicalWorld → CanonicalEntity → CanonicalPredicate → Set
canonicalInst _ kindEntity kindPredicate = One
canonicalInst world₀ roleEntity rolePredicate = One
canonicalInst world₁ roleEntity rolePredicate = Empty
canonicalInst _ supplierEntity supplierPredicate = One
canonicalInst _ wholeEntity wholePredicate = One
canonicalInst _ dependentEntity dependentPredicate = One
canonicalInst _ _ _ = Empty

canonicalIC :
  CanonicalPredicate → CanonicalEntity → CanonicalEntity → Set
canonicalIC kindPredicate kindEntity kindEntity = One
canonicalIC supplierPredicate supplierEntity supplierEntity = One
canonicalIC _ _ _ = Empty

canonicalUnity :
  CanonicalWorld → CanonicalPredicate → CanonicalEntity → Set
canonicalUnity _ wholePredicate wholeEntity = One
canonicalUnity _ kindPredicate kindEntity = One
canonicalUnity _ _ _ = Empty

canonicalDepends :
  CanonicalWorld → CanonicalEntity → CanonicalEntity → Set
canonicalDepends _ dependentEntity externalEntity = One
canonicalDepends _ roleEntity externalEntity = One
canonicalDepends _ _ _ = Empty

canonicalPart :
  CanonicalWorld → CanonicalEntity → CanonicalEntity → Set
canonicalPart _ _ _ = Empty

CanonicalModel : FullModalModel
CanonicalModel = record
  { World = CanonicalWorld
  ; Entity = CanonicalEntity
  ; Predicate = CanonicalPredicate
  ; Inst = canonicalInst
  ; IdentityCriterion = canonicalIC
  ; UnityRelation = canonicalUnity
  ; DependsOn = canonicalDepends
  ; PartOf = canonicalPart
  }

------------------------------------------------------------------------
-- Derived canonical witnesses
------------------------------------------------------------------------

canonicalKindRigid : Rigid CanonicalModel kindPredicate
canonicalKindRigid kindEntity (_ , one) _ = one
canonicalKindRigid roleEntity (_ , ())
canonicalKindRigid supplierEntity (_ , ())
canonicalKindRigid wholeEntity (_ , ())
canonicalKindRigid dependentEntity (_ , ())
canonicalKindRigid externalEntity (_ , ())

canonicalRoleAntiRigid : AntiRigid CanonicalModel rolePredicate
canonicalRoleAntiRigid roleEntity (world₀ , one) =
  world₁ , λ ()
canonicalRoleAntiRigid roleEntity (world₁ , ())
canonicalRoleAntiRigid kindEntity (_ , ())
canonicalRoleAntiRigid supplierEntity (_ , ())
canonicalRoleAntiRigid wholeEntity (_ , ())
canonicalRoleAntiRigid dependentEntity (_ , ())
canonicalRoleAntiRigid externalEntity (_ , ())

canonicalSupplierCarriesIC : CarriesIC CanonicalModel supplierPredicate
canonicalSupplierCarriesIC supplierEntity (_ , one) = one
canonicalSupplierCarriesIC kindEntity (_ , ())
canonicalSupplierCarriesIC roleEntity (_ , ())
canonicalSupplierCarriesIC wholeEntity (_ , ())
canonicalSupplierCarriesIC dependentEntity (_ , ())
canonicalSupplierCarriesIC externalEntity (_ , ())

canonicalSupplierSuppliesIC : SuppliesIC CanonicalModel supplierPredicate
canonicalSupplierSuppliesIC = canonicalSupplierCarriesIC , noStrict
  where
  noStrict :
    (q : CanonicalPredicate) →
    StrictSubsumes CanonicalModel supplierPredicate q →
    ¬ InheritedIC CanonicalModel supplierPredicate q
  noStrict kindPredicate (sub , _) =
    sub world₀ supplierEntity one
  noStrict rolePredicate (sub , _) =
    sub world₁ supplierEntity one
  noStrict supplierPredicate (_ , reverse) =
    reverse (subsumesRefl CanonicalModel supplierPredicate)
  noStrict wholePredicate (sub , _) =
    sub world₀ supplierEntity one
  noStrict dependentPredicate (sub , _) =
    sub world₀ supplierEntity one

canonicalWholeCarriesUnity : CarriesUnity CanonicalModel wholePredicate
canonicalWholeCarriesUnity wholeEntity (_ , one) _ = one
canonicalWholeCarriesUnity kindEntity (_ , ())
canonicalWholeCarriesUnity roleEntity (_ , ())
canonicalWholeCarriesUnity supplierEntity (_ , ())
canonicalWholeCarriesUnity dependentEntity (_ , ())
canonicalWholeCarriesUnity externalEntity (_ , ())

canonicalDependent : ExternallyDependent CanonicalModel dependentPredicate
canonicalDependent world₀ dependentEntity one =
  externalEntity , (one , λ ())
canonicalDependent world₁ dependentEntity one =
  externalEntity , (one , λ ())
canonicalDependent kindEntity (_ , ())
canonicalDependent roleEntity (_ , ())
canonicalDependent supplierEntity (_ , ())
canonicalDependent wholeEntity (_ , ())
canonicalDependent externalEntity (_ , ())

canonicalNonRigid : NonRigid CanonicalModel rolePredicate
canonicalNonRigid rigidWitness =
  let witness = rigidWitness roleEntity (world₀ , one) world₁
  in witness

------------------------------------------------------------------------
-- Explicit polarity note for the repair matrix
------------------------------------------------------------------------

-- This module uses the conventional OntoClean reading:
-- a dependent subsumer cannot subsume a non-dependent subsumee.
-- With Subsumes p q defined here as Inst(p) -> Inst(q), the
-- corresponding matrix cell is represented as +D(p) -> -D(q).
-- The direction is recorded rather than silently inferred from labels.


------------------------------------------------------------------------
-- Constructor-level modal profile evidence
--
-- A sign is not accepted as a bare enum.  Each constructor carries the
-- corresponding world-indexed witness.  The negative forms are explicit
-- negations of the positive property; anti-rigidity and anti-unity retain
-- their stronger universal/existential meanings.
------------------------------------------------------------------------

data RigidityEvidence
  (M : FullModalModel)
  (p : FullModalModel.Predicate M) : Set where
  rigidEvidence : Rigid M p → RigidityEvidence M p
  nonRigidEvidence : NonRigid M p → RigidityEvidence M p
  antiRigidEvidence : AntiRigid M p → RigidityEvidence M p

data IdentityEvidence
  (M : FullModalModel)
  (p : FullModalModel.Predicate M) : Set where
  carryingIdentityEvidence : CarriesIC M p → IdentityEvidence M p
  nonCarryingIdentityEvidence : NonCarriesIC M p → IdentityEvidence M p
  supplyingIdentityEvidence : SuppliesIC M p → IdentityEvidence M p
  nonSupplyingIdentityEvidence : NonSuppliesIC M p → IdentityEvidence M p

data UnityEvidence
  (M : FullModalModel)
  (p : FullModalModel.Predicate M) : Set where
  positiveUnityEvidence : CarriesUnity M p → UnityEvidence M p
  negativeUnityEvidence : NonUnity M p → UnityEvidence M p
  antiUnityEvidence : AntiUnity M p → UnityEvidence M p

data DependenceEvidence
  (M : FullModalModel)
  (p : FullModalModel.Predicate M) : Set where
  positiveDependenceEvidence :
    ExternallyDependent M p → DependenceEvidence M p
  negativeDependenceEvidence :
    NonDependent M p → DependenceEvidence M p

record ModalProfileEvidence : Set₁ where
  constructor modal-profile-evidence
  field
    model : FullModalModel
    predicate : FullModalModel.Predicate model
    rigidityEvidence : RigidityEvidence model predicate
    identityEvidence : IdentityEvidence model predicate
    unityEvidence : UnityEvidence model predicate
    dependenceEvidence : DependenceEvidence model predicate
    sourceReference : String

------------------------------------------------------------------------
-- Semantic obligations carried by a subsumption edge
--
-- Bare Inst(p) -> Inst(q) is sufficient for rigidity and anti-unity
-- contradictions, but identity, unity, and dependence inheritance are
-- domain-semantic obligations.  They are carried explicitly here rather
-- than smuggled in as enum pattern matches.
------------------------------------------------------------------------

record ModalSubsumptionEvidence
  (M : FullModalModel)
  (p q : FullModalModel.Predicate M) : Set where
  constructor modal-subsumption-evidence
  field
    edge : Subsumes M p q
    sourceWitness :
      Σ (FullModalModel.Entity M)
        (λ x → Inhabited M x p)
    carriesICInheritance :
      CarriesIC M p → CarriesIC M q
    suppliesICInheritance :
      SuppliesIC M p → SuppliesIC M q
    carriesUnityInheritance :
      CarriesUnity M p → CarriesUnity M q
    carriesUnityReflection :
      CarriesUnity M q → CarriesUnity M p
    unityRelationReflection :
      (w : FullModalModel.World M) →
      (x : FullModalModel.Entity M) →
      FullModalModel.UnityRelation M w q x →
      FullModalModel.UnityRelation M w p x
    externallyDependentInheritance :
      ExternallyDependent M p → ExternallyDependent M q

rigidAntiSubsumptionContradiction :
  {M : FullModalModel}
  {p q : FullModalModel.Predicate M} →
  ModalSubsumptionEvidence M p q →
  Rigid M p →
  AntiRigid M q →
  ⊥
rigidAntiSubsumptionContradiction evidence rigid anti =
  let
    x = proj₁ (ModalSubsumptionEvidence.sourceWitness evidence)
    iw = proj₂ (ModalSubsumptionEvidence.sourceWitness evidence)
    w = proj₁ iw
    ip = proj₂ iw
    qip = ModalSubsumptionEvidence.edge evidence w x ip
    gap = anti x (w , qip)
    w' = proj₁ gap
    notQ = proj₂ gap
  in
    notQ
      (ModalSubsumptionEvidence.edge evidence w' x
        (rigid x iw w'))

carryingIdentitySubsumptionContradiction :
  {M : FullModalModel}
  {p q : FullModalModel.Predicate M} →
  ModalSubsumptionEvidence M p q →
  CarriesIC M p →
  NonCarriesIC M q →
  ⊥
carryingIdentitySubsumptionContradiction evidence carries nonCarries =
  nonCarries
    (ModalSubsumptionEvidence.carriesICInheritance evidence carries)

supplyingIdentitySubsumptionContradiction :
  {M : FullModalModel}
  {p q : FullModalModel.Predicate M} →
  ModalSubsumptionEvidence M p q →
  SuppliesIC M p →
  NonSuppliesIC M q →
  ⊥
supplyingIdentitySubsumptionContradiction evidence supplies nonSupplies =
  nonSupplies
    (ModalSubsumptionEvidence.suppliesICInheritance evidence supplies)

positiveUnityNonUnitySubsumptionContradiction :
  {M : FullModalModel}
  {p q : FullModalModel.Predicate M} →
  ModalSubsumptionEvidence M p q →
  CarriesUnity M p →
  NonUnity M q →
  ⊥
positiveUnityNonUnitySubsumptionContradiction evidence carries nonCarries =
  nonCarries
    (ModalSubsumptionEvidence.carriesUnityInheritance evidence carries)

positiveUnityAntiUnitySubsumptionContradiction :
  {M : FullModalModel}
  {p q : FullModalModel.Predicate M} →
  ModalSubsumptionEvidence M p q →
  CarriesUnity M p →
  AntiUnity M q →
  ⊥
positiveUnityAntiUnitySubsumptionContradiction evidence carries anti =
  let
    x = proj₁ (ModalSubsumptionEvidence.sourceWitness evidence)
    iw = proj₂ (ModalSubsumptionEvidence.sourceWitness evidence)
    w = proj₁ iw
    ip = proj₂ iw
    qip = ModalSubsumptionEvidence.edge evidence w x ip
    wholeQ =
      ModalSubsumptionEvidence.carriesUnityInheritance evidence carries
    qUnity = wholeQ x (w , qip) w qip
  in
    anti x w qip qUnity

antiUnityPositiveUnitySubsumptionContradiction :
  {M : FullModalModel}
  {p q : FullModalModel.Predicate M} →
  ModalSubsumptionEvidence M p q →
  AntiUnity M p →
  CarriesUnity M q →
  ⊥
antiUnityPositiveUnitySubsumptionContradiction evidence anti wholeQ =
  let
    x = proj₁ (ModalSubsumptionEvidence.sourceWitness evidence)
    iw = proj₂ (ModalSubsumptionEvidence.sourceWitness evidence)
    w = proj₁ iw
    ip = proj₂ iw
    qip = ModalSubsumptionEvidence.edge evidence w x ip
    qUnity = wholeQ x (w , qip) w qip
    pUnity =
      ModalSubsumptionEvidence.unityRelationReflection evidence w x qUnity
  in
    anti x w ip pUnity

nonUnityPositiveUnitySubsumptionContradiction :
  {M : FullModalModel}
  {p q : FullModalModel.Predicate M} →
  ModalSubsumptionEvidence M p q →
  NonUnity M p →
  CarriesUnity M q →
  ⊥
nonUnityPositiveUnitySubsumptionContradiction evidence nonWhole wholeQ =
  nonWhole
    (ModalSubsumptionEvidence.carriesUnityReflection evidence wholeQ)

positiveDependenceNonDependentSubsumptionContradiction :
  {M : FullModalModel}
  {p q : FullModalModel.Predicate M} →
  ModalSubsumptionEvidence M p q →
  ExternallyDependent M p →
  NonDependent M q →
  ⊥
positiveDependenceNonDependentSubsumptionContradiction
  evidence dependent nonDependent =
  nonDependent
    (ModalSubsumptionEvidence.externallyDependentInheritance
      evidence dependent)


------------------------------------------------------------------------
-- Canonical semantic profile witnesses used by the bounded Wikidata weld
------------------------------------------------------------------------

canonicalKindCarriesIC : CarriesIC CanonicalModel kindPredicate
canonicalKindCarriesIC kindEntity (_ , one) = one
canonicalKindCarriesIC roleEntity (_ , ())
canonicalKindCarriesIC supplierEntity (_ , ())
canonicalKindCarriesIC wholeEntity (_ , ())
canonicalKindCarriesIC dependentEntity (_ , ())
canonicalKindCarriesIC externalEntity (_ , ())

canonicalKindSuppliesIC : SuppliesIC CanonicalModel kindPredicate
canonicalKindSuppliesIC = canonicalKindCarriesIC , noStrict
  where
  noStrict :
    (q : CanonicalPredicate) →
    StrictSubsumes CanonicalModel kindPredicate q →
    ¬ InheritedIC CanonicalModel kindPredicate q
  noStrict kindPredicate (_ , reverse) =
    reverse (subsumesRefl CanonicalModel kindPredicate)
  noStrict rolePredicate (sub , _) =
    λ inherited → sub world₀ kindEntity one
  noStrict supplierPredicate (sub , _) =
    λ inherited → sub world₀ kindEntity one
  noStrict wholePredicate (sub , _) =
    λ inherited → sub world₀ kindEntity one
  noStrict dependentPredicate (sub , _) =
    λ inherited → sub world₀ kindEntity one

canonicalRoleNonCarriesIC : NonCarriesIC CanonicalModel rolePredicate
canonicalRoleNonCarriesIC carries =
  let witness = carries roleEntity (world₀ , one)
  in witness

canonicalRoleAntiUnity : AntiUnity CanonicalModel rolePredicate
canonicalRoleAntiUnity roleEntity world₀ one = λ ()
canonicalRoleAntiUnity roleEntity world₁ ()
canonicalRoleAntiUnity kindEntity _ ()
canonicalRoleAntiUnity supplierEntity _ ()
canonicalRoleAntiUnity wholeEntity _ ()
canonicalRoleAntiUnity dependentEntity _ ()
canonicalRoleAntiUnity externalEntity _ ()

canonicalRoleDependent : ExternallyDependent CanonicalModel rolePredicate
canonicalRoleDependent world₀ roleEntity one =
  externalEntity , (one , λ ())
canonicalRoleDependent world₁ roleEntity ()
canonicalRoleDependent kindEntity _ ()
canonicalRoleDependent supplierEntity _ ()
canonicalRoleDependent wholeEntity _ ()
canonicalRoleDependent dependentEntity _ ()
canonicalRoleDependent externalEntity _ ()

canonicalKindNonDependent : NonDependent CanonicalModel kindPredicate
canonicalKindNonDependent dependent with dependent world₀ kindEntity one
... | y , (() , notPart)

canonicalKindUnity : CarriesUnity CanonicalModel kindPredicate
canonicalKindUnity kindEntity (_ , one) _ = one
canonicalKindUnity roleEntity (_ , ())
canonicalKindUnity supplierEntity (_ , ())
canonicalKindUnity wholeEntity (_ , ())
canonicalKindUnity dependentEntity (_ , ())
canonicalKindUnity externalEntity (_ , ())

canonicalKindProfileEvidence : ModalProfileEvidence
canonicalKindProfileEvidence =
  modal-profile-evidence
    CanonicalModel
    kindPredicate
    (rigidEvidence canonicalKindRigid)
    (carryingIdentityEvidence canonicalKindCarriesIC)
    (positiveUnityEvidence canonicalKindUnity)
    (negativeDependenceEvidence canonicalKindNonDependent)
    "10.1145/503124.503150"

canonicalRoleProfileEvidence : ModalProfileEvidence
canonicalRoleProfileEvidence =
  modal-profile-evidence
    CanonicalModel
    rolePredicate
    (antiRigidEvidence canonicalRoleAntiRigid)
    (nonCarryingIdentityEvidence canonicalRoleNonCarriesIC)
    (antiUnityEvidence canonicalRoleAntiUnity)
    (positiveDependenceEvidence canonicalRoleDependent)
    "10.1145/503124.503150"
