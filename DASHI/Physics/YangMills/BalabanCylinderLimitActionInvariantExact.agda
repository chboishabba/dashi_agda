{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanCylinderLimitActionInvariantExact where

------------------------------------------------------------------------
-- FINITE ACTION/GAUGE INVARIANCE -> CONTINUUM CYLINDER-LIMIT INVARIANCE
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; subst)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; _+ℝ_; _-ℝ_; absℝ; _≤ℝ_; subSelf; subAddCancel; +-identityˡ)
import DASHI.Physics.YangMills.BalabanRealSequenceLimitByVanishingErrorExact as Seq
import DASHI.Physics.YangMills.BalabanCanonicalRealLimitAlgebraExact as RealLimit

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanScalarCylinderExpectationLimitExact as Cylinder

record CylinderActionInvariantInputs
    {Observable Scalar : Set}
    {algebra : Cylinder.ScalarCylinderLimitAlgebra Scalar}
    (cylinder :
      Cylinder.ScalarCylinderExpectationLimitData
        Observable Scalar algebra)
    (Action : Set) : Set₁ where
  field
    act : Action → Observable → Observable

    finiteActionInvariant :
      ∀ cutoff action observable →
      Cylinder.finiteExpectation cylinder cutoff
        (act action observable)
      ≡
      Cylinder.finiteExpectation cylinder cutoff observable

open CylinderActionInvariantInputs public

continuumActionInvariant :
  ∀ {Observable Scalar algebra cylinder Action}
    (inputs :
      CylinderActionInvariantInputs
        {Observable = Observable} {Scalar = Scalar}
        {algebra = algebra} cylinder Action)
    action observable →
  Cylinder.limitExpectation cylinder
    (act inputs action observable)
  ≡
  Cylinder.limitExpectation cylinder observable
continuumActionInvariant
    {algebra = algebra} {cylinder = cylinder}
    inputs action observable =
  Cylinder.convergenceUnique algebra
    (λ cutoff →
      Cylinder.finiteExpectation cylinder cutoff
        (act inputs action observable))
    (Cylinder.limitExpectation cylinder
      (act inputs action observable))
    (Cylinder.limitExpectation cylinder observable)
    (Cylinder.selectedConverges cylinder
      (act inputs action observable))
    (Cylinder.convergencePointwiseCongruent algebra
      (λ cutoff →
        Cylinder.finiteExpectation cylinder cutoff
          (act inputs action observable))
      (λ cutoff →
        Cylinder.finiteExpectation cylinder cutoff observable)
      (Cylinder.limitExpectation cylinder observable)
      (finiteActionInvariant inputs action observable)
      (Cylinder.selectedConverges cylinder observable))

cylinderActionInvariantLimitCompilerLevel : ProofLevel
cylinderActionInvariantLimitCompilerLevel = machineChecked

-- The physical input is only the finite Wilson/Balaban action or gauge
-- invariance on the SAME normalized finite expectation sequence.
literalFiniteGaugeActionInvarianceLevel : ProofLevel
literalFiniteGaugeActionInvarianceLevel = conditional

------------------------------------------------------------------------
-- Full Euclidean restoration on the SAME selected real cylinder family.
-- Fixed hypercubic symmetry alone is insufficient. The rotated observable
-- is the actual continuum cylinder represented on each original cutoff;
-- its expectation defect must converge to zero. Exact finite symmetry
-- is only the special case for actions which really preserve the lattice.
------------------------------------------------------------------------

record RealCylinderActionLimitInputs
    {Observable : Set}
    {sequenceLimit : Seq.RealSequenceLimitByVanishingError}
    (laws : RealLimit.CanonicalRealLimitLaws sequenceLimit)
    (cylinder : Cylinder.ScalarCylinderExpectationLimitData
      Observable ℝ (RealLimit.canonicalCylinderAlgebra laws))
    (Action : Set) : Set₁ where
  field
    actLimit : Action → Observable → Observable
    actionDefectConverges : ∀ action observable →
      RealLimit.Converges sequenceLimit
        (λ n → Cylinder.finiteExpectation cylinder n (actLimit action observable)
          -ℝ Cylinder.finiteExpectation cylinder n observable)
        0ℝ

open RealCylinderActionLimitInputs public

-- The actual theorem requires only selected convergence, not the old
-- global total positive linear limit. Reuse the existing relational
-- ScalarCylinderLimitAlgebra, including its selected cylinder data.
selectedRealActionInvariant :
  ∀ {Observable Action : Set}
    (algebra : Cylinder.ScalarCylinderLimitAlgebra ℝ)
    (cylinder : Cylinder.ScalarCylinderExpectationLimitData Observable ℝ algebra)
    (addIsReal : ∀ x y → Cylinder.add algebra x y ≡ x +ℝ y)
    (actionAt : Action → Observable → Observable)
    (defectConverges : ∀ action observable →
      Cylinder.Converges algebra
        (λ n → Cylinder.finiteExpectation cylinder n (actionAt action observable)
          -ℝ Cylinder.finiteExpectation cylinder n observable)
        0ℝ)
    action observable →
  Cylinder.limitExpectation cylinder (actionAt action observable)
  ≡ Cylinder.limitExpectation cylinder observable
selectedRealActionInvariant algebra cylinder addIsReal actionAt defectConverges
    action observable =
  let
    left = λ n → Cylinder.finiteExpectation cylinder n (actionAt action observable)
    right = λ n → Cylinder.finiteExpectation cylinder n observable
    target = Cylinder.limitExpectation cylinder observable
    defect = λ n → left n -ℝ right n
    sumSequence = λ n → Cylinder.add algebra (defect n) (right n)
    sumConverges =
      Cylinder.addConverges algebra defect right 0ℝ target
        (defectConverges action observable)
        (Cylinder.selectedConverges cylinder observable)
    sumToTarget =
      subst (Cylinder.Converges algebra sumSequence)
        (trans (addIsReal 0ℝ target) (+-identityˡ target)) sumConverges
  in
  Cylinder.convergenceUnique algebra left
    (Cylinder.limitExpectation cylinder (actionAt action observable))
    target
    (Cylinder.selectedConverges cylinder (actionAt action observable))
    (Cylinder.convergencePointwiseCongruent algebra left sumSequence target
      (λ n → trans (sym (subAddCancel (left n) (right n)))
        (sym (addIsReal (defect n) (right n))))
      sumToTarget)

continuumRealActionInvariant :
  ∀ {Observable sequenceLimit laws cylinder Action}
    (inputs : RealCylinderActionLimitInputs
      {Observable = Observable} {sequenceLimit = sequenceLimit}
      laws cylinder Action)
    action observable →
  Cylinder.limitExpectation cylinder (actLimit inputs action observable)
  ≡ Cylinder.limitExpectation cylinder observable
continuumRealActionInvariant {laws = laws} {cylinder = cylinder} inputs =
  selectedRealActionInvariant
    (RealLimit.canonicalCylinderAlgebra laws) cylinder
    (λ _ _ → refl)
    (actLimit inputs) (actionDefectConverges inputs)

-- Quantitative source bounds feed the existing sequence-limit theorem.
realActionDefectFromVanishingError :
  ∀ {sequenceLimit : Seq.RealSequenceLimitByVanishingError}
    (defect error : Nat → ℝ) →
  (∀ n → absℝ (0ℝ -ℝ defect n) ≤ℝ error n) →
  Seq.Vanishes sequenceLimit error →
  RealLimit.Converges sequenceLimit defect 0ℝ
realActionDefectFromVanishingError {sequenceLimit} defect error bound vanishes =
  Seq.limitFromVanishingError sequenceLimit defect 0ℝ error bound vanishes

-- Exact subgroup invariance is retained, never promoted to full E(4).
exactRealActionAsLimitInputs :
  ∀ {Observable sequenceLimit laws cylinder Action} →
  CylinderActionInvariantInputs
    {Observable = Observable} {Scalar = ℝ}
    {algebra = RealLimit.canonicalCylinderAlgebra {sequenceLimit} laws}
    cylinder Action →
  RealCylinderActionLimitInputs laws cylinder Action
exactRealActionAsLimitInputs {laws = laws} {cylinder = cylinder} inputs = record
  { actLimit = act inputs
  ; actionDefectConverges = λ action observable →
      Cylinder.convergencePointwiseCongruent
        (RealLimit.canonicalCylinderAlgebra laws)
        (λ n → Cylinder.finiteExpectation cylinder n (act inputs action observable)
          -ℝ Cylinder.finiteExpectation cylinder n observable)
        (λ _ → 0ℝ) 0ℝ
        (λ n → trans
          (cong (λ value → value -ℝ Cylinder.finiteExpectation cylinder n observable)
            (finiteActionInvariant inputs n action observable))
          (subSelf (Cylinder.finiteExpectation cylinder n observable)))
        (Cylinder.constantConverges (RealLimit.canonicalCylinderAlgebra laws) 0ℝ)
  }
