module DASHI.Interop.OntoCleanModalSemanticsFullClosureExact where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Data.Product using (Σ; _,_)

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
canonicalUnity _ _ _ = Empty

canonicalDepends :
  CanonicalWorld → CanonicalEntity → CanonicalEntity → Set
canonicalDepends _ dependentEntity externalEntity = One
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
