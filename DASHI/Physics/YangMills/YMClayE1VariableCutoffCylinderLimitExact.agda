{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.YMClayE1VariableCutoffCylinderLimitExact where

------------------------------------------------------------------------
-- CLAY E1: a SAFE, measure-parametric theorem for CHANGING link carriers.
-- A cylinder is one continuum-labelled observable with a realization
-- on EVERY finite lattice; it is not a function on a fictitious fixed
-- Configuration. No global limit operator on arbitrary real sequences.
--
-- Proof results: selected finite-state semantics and actual convergence
-- imply positivity/normalization/additivity/homogeneity of the concrete
-- continuum expectation for the same source. Genuine convergence,
-- projective consistency, gauge covariance and OS reconstruction require
-- original source evidence; no Clay conclusion is assumed or proved.
-- No import of RealAnalysisAxioms or an unverified physical scalar socket.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)

import DASHI.Physics.YangMills.BalabanScalarCylinderExpectationLimitExact as Cylinder
import DASHI.Physics.YangMills.BalabanClayT5PhysicalMeasureGramContinuityExact as Gram
import DASHI.Physics.YangMills.BalabanClayT5OSGramTopologyExact as OS
import DASHI.Physics.YangMills.BalabanClayT5SelectedSequentialConvergenceExact as Selected


record CylinderRealization
    (Configuration : Nat → Set)
    (Observable Scalar : Set) : Set₁ where
  field
    realization : (cutoff : Nat) → Observable → Configuration cutoff → Scalar
    zeroObservable oneObservable : Observable
    addObservable : Observable → Observable → Observable
    scalarObservable : Scalar → Observable → Observable

open CylinderRealization public

record SelectedScalarConvergence (Scalar : Set) : Set₁ where
  field
    zero one : Scalar
    add multiply : Scalar → Scalar → Scalar
    Nonnegative : Scalar → Set
    Converges : (Nat → Scalar) → Scalar → Set

    convergenceUnique : ∀ sequence left right →
      Converges sequence left →
      Converges sequence right →
      left ≡ right

    constantConverges : ∀ value →
      Converges (λ _ → value) value

    addConverges : ∀ left right leftLimit rightLimit →
      Converges left leftLimit →
      Converges right rightLimit →
      Converges (λ n → add (left n) (right n))
        (add leftLimit rightLimit)

    multiplyConstantConverges : ∀ scalar sequence target →
      Converges sequence target →
      Converges (λ n → multiply scalar (sequence n))
        (multiply scalar target)

    nonnegativeClosed : ∀ sequence target →
      Converges sequence target →
      (∀ n → Nonnegative (sequence n)) →
      Nonnegative target

    convergenceCongruent : ∀ first second target →
      (∀ n → first n ≡ second n) →
      Converges second target →
      Converges first target

open SelectedScalarConvergence public

record ActualVariableCutoffCylinderFamily
    (Configuration Measure : Nat → Set)
    (Observable Scalar : Set)
    (realization : CylinderRealization Configuration Observable Scalar)
    (laws : SelectedScalarConvergence Scalar) : Set₁ where
  field
    -- These are the original n-dependent Wilson/Haar measure objects.
    finitePhysicalMeasure : (n : Nat) → Measure n

    -- The admitted domain is indexed by the SAME physical measure and test.
    -- A total expectation on all functions is not required.
    Admitted : (n : Nat) → Measure n → (Configuration n → Scalar) → Set
    originalNormalizedExpectation :
      (n : Nat) (measure : Measure n) (test : Configuration n → Scalar) →
      Admitted n measure test → Scalar
    selectedAdmission : ∀ n observable →
      Admitted n (finitePhysicalMeasure n)
        (CylinderRealization.realization realization n observable)

    -- This is the SAME literal normalization at every physical cutoff.
    finiteExpectation :
      (n : Nat) → Observable → Scalar

    finiteExpectationIsOriginalWilson :
      ∀ n observable →
      finiteExpectation n observable
      ≡ originalNormalizedExpectation n (finitePhysicalMeasure n)
          (CylinderRealization.realization realization n observable)
          (selectedAdmission n observable)

    -- Finite Wilson/Haar identities are derived from actual integration
    -- laws, not inferred from arbitrary assigned finite expectations.
    finiteZero : ∀ n →
      finiteExpectation n (zeroObservable realization) ≡ zero laws

    finiteOne : ∀ n →
      finiteExpectation n (oneObservable realization) ≡ one laws

    finiteAdd : ∀ n left right →
      finiteExpectation n (addObservable realization left right)
      ≡ add laws (finiteExpectation n left) (finiteExpectation n right)

    finiteScale : ∀ n scalar observable →
      finiteExpectation n (scalarObservable realization scalar observable)
      ≡ multiply laws scalar (finiteExpectation n observable)

    PositiveCylinder : Observable → Set
    finitePositive : ∀ n observable →
      PositiveCylinder observable →
      Nonnegative laws (finiteExpectation n observable)

    -- Crucial physical input: selected original Wilson expectations
    -- REALLY converge, even as their configuration carrier varies.
    continuumExpectation : Observable → Scalar
    originalWilsonConverges : ∀ observable →
      Converges laws
        (λ n → finiteExpectation n observable)
        (continuumExpectation observable)

open ActualVariableCutoffCylinderFamily public

-- Actual continuum measure is the selected functional with certified
-- original changing-cutoff expectation convergence.
literalVariableCutoffContinuumExpectation :
  ∀ {Configuration Measure Observable Scalar realization laws} →
  ActualVariableCutoffCylinderFamily
    Configuration Measure Observable Scalar realization laws →
  Observable → Scalar
literalVariableCutoffContinuumExpectation source = continuumExpectation source

variableCutoffContinuumZero :
  ∀ {Configuration Measure Observable Scalar realization laws}
    (source : ActualVariableCutoffCylinderFamily
      Configuration Measure Observable Scalar realization laws) →
  continuumExpectation source (zeroObservable realization) ≡ zero laws
variableCutoffContinuumZero
    {realization = realization} {laws = laws} source =
  convergenceUnique laws
    (λ n → finiteExpectation source n (zeroObservable realization))
    (continuumExpectation source (zeroObservable realization))
    (zero laws)
    (originalWilsonConverges source (zeroObservable realization))
    (convergenceCongruent laws
      (λ n → finiteExpectation source n (zeroObservable realization))
      (λ n → zero laws)
      (zero laws)
      (finiteZero source)
      (constantConverges laws (zero laws)))

variableCutoffContinuumNormalized :
  ∀ {Configuration Measure Observable Scalar realization laws}
    (source : ActualVariableCutoffCylinderFamily
      Configuration Measure Observable Scalar realization laws) →
  continuumExpectation source (oneObservable realization) ≡ one laws
variableCutoffContinuumNormalized
    {realization = realization} {laws = laws} source =
  convergenceUnique laws
    (λ n → finiteExpectation source n (oneObservable realization))
    (continuumExpectation source (oneObservable realization))
    (one laws)
    (originalWilsonConverges source (oneObservable realization))
    (convergenceCongruent laws
      (λ n → finiteExpectation source n (oneObservable realization))
      (λ n → one laws)
      (one laws)
      (finiteOne source)
      (constantConverges laws (one laws)))

variableCutoffContinuumAdd :
  ∀ {Configuration Measure Observable Scalar realization laws}
    (source : ActualVariableCutoffCylinderFamily
      Configuration Measure Observable Scalar realization laws)
    left right →
  continuumExpectation source (addObservable realization left right)
    ≡ add laws
      (continuumExpectation source left)
      (continuumExpectation source right)
variableCutoffContinuumAdd
    {realization = realization} {laws = laws} source left right =
  convergenceUnique laws
    (λ n → finiteExpectation source n
      (addObservable realization left right))
    (continuumExpectation source (addObservable realization left right))
    (add laws (continuumExpectation source left)
      (continuumExpectation source right))
    (originalWilsonConverges source
      (addObservable realization left right))
    (convergenceCongruent laws
      (λ n → finiteExpectation source n
        (addObservable realization left right))
      (λ n → add laws
        (finiteExpectation source n left)
        (finiteExpectation source n right))
      (add laws (continuumExpectation source left)
        (continuumExpectation source right))
      (λ n → finiteAdd source n left right)
      (addConverges laws
        (λ n → finiteExpectation source n left)
        (λ n → finiteExpectation source n right)
        (continuumExpectation source left)
        (continuumExpectation source right)
        (originalWilsonConverges source left)
        (originalWilsonConverges source right)))

variableCutoffContinuumScale :
  ∀ {Configuration Measure Observable Scalar realization laws}
    (source : ActualVariableCutoffCylinderFamily
      Configuration Measure Observable Scalar realization laws)
    scalar observable →
  continuumExpectation source (scalarObservable realization scalar observable)
    ≡ multiply laws scalar (continuumExpectation source observable)
variableCutoffContinuumScale
    {realization = realization} {laws = laws} source scalar observable =
  convergenceUnique laws
    (λ n → finiteExpectation source n
      (scalarObservable realization scalar observable))
    (continuumExpectation source
      (scalarObservable realization scalar observable))
    (multiply laws scalar (continuumExpectation source observable))
    (originalWilsonConverges source
      (scalarObservable realization scalar observable))
    (convergenceCongruent laws
      (λ n → finiteExpectation source n
        (scalarObservable realization scalar observable))
      (λ n → multiply laws scalar
        (finiteExpectation source n observable))
      (multiply laws scalar (continuumExpectation source observable))
      (λ n → finiteScale source n scalar observable)
      (multiplyConstantConverges laws scalar
        (λ n → finiteExpectation source n observable)
        (continuumExpectation source observable)
        (originalWilsonConverges source observable)))

variableCutoffContinuumPositive :
  ∀ {Configuration Measure Observable Scalar realization laws}
    (source : ActualVariableCutoffCylinderFamily
      Configuration Measure Observable Scalar realization laws)
    observable →
  PositiveCylinder source observable →
  Nonnegative laws (continuumExpectation source observable)
variableCutoffContinuumPositive {laws = laws} source observable positive =
  nonnegativeClosed laws
    (λ n → finiteExpectation source n observable)
    (continuumExpectation source observable)
    (originalWilsonConverges source observable)
    (λ n → finitePositive source n observable positive)

------------------------------------------------------------------------
-- Selected variable-cutoff E1 -> existing shared cylinder and OS Gram.
-- The finite physical measures continue to have DIFFERENT carriers.
-- Only the certified selected Observable algebra is used. In particular,
-- no unrestricted limit, fixed Configuration cast, or trivial physical
-- boundedness/uniform-integrability witness is introduced.
------------------------------------------------------------------------

selectedAsSharedCylinderAlgebra :
  ∀ {Scalar} (laws : SelectedScalarConvergence Scalar)
    (LessEqual : Scalar → Scalar → Set) →
  (∀ value → Nonnegative laws value → LessEqual (zero laws) value) →
  (∀ value → LessEqual (zero laws) value → Nonnegative laws value) →
  Cylinder.ScalarCylinderLimitAlgebra Scalar
selectedAsSharedCylinderAlgebra laws LessEqual nonnegativeOrder fromOrder = record
  { Cylinder.zero = zero laws
  ; Cylinder.one = one laws
  ; Cylinder.add = add laws
  ; Cylinder.multiply = multiply laws
  ; Cylinder.LessEqual = LessEqual
  ; Cylinder.Converges = Converges laws
  ; Cylinder.convergenceUnique = convergenceUnique laws
  ; Cylinder.convergencePointwiseCongruent = convergenceCongruent laws
  ; Cylinder.constantConverges = constantConverges laws
  ; Cylinder.addConverges = addConverges laws
  ; Cylinder.multiplyConstantConverges = multiplyConstantConverges laws
  ; Cylinder.nonnegativeClosedUnderLimit =
      λ sequence target converges pointwise →
        nonnegativeOrder target
          (nonnegativeClosed laws sequence target converges
            (λ n → fromOrder (sequence n) (pointwise n)))
  }

variableCutoffAsSharedCylinderData :
  ∀ {Configuration Measure Observable Scalar realization laws}
    (source : ActualVariableCutoffCylinderFamily
      Configuration Measure Observable Scalar realization laws)
    (LessEqual : Scalar → Scalar → Set)
    (toOrder : ∀ value → Nonnegative laws value → LessEqual (zero laws) value)
    (fromOrder : ∀ value → LessEqual (zero laws) value → Nonnegative laws value) →
  Cylinder.ScalarCylinderExpectationLimitData Observable Scalar
    (selectedAsSharedCylinderAlgebra laws LessEqual toOrder fromOrder)
variableCutoffAsSharedCylinderData
    {realization = realization} source LessEqual toOrder fromOrder = record
  { Cylinder.zeroObservable = zeroObservable realization
  ; Cylinder.oneObservable = oneObservable realization
  ; Cylinder.addObservable = addObservable realization
  ; Cylinder.scaleObservable = scalarObservable realization
  ; Cylinder.Nonnegative = PositiveCylinder source
  ; Cylinder.finiteExpectation = finiteExpectation source
  ; Cylinder.limitExpectation = continuumExpectation source
  ; Cylinder.finiteZero = finiteZero source
  ; Cylinder.finiteOne = finiteOne source
  ; Cylinder.finiteAdd = finiteAdd source
  ; Cylinder.finiteScale = finiteScale source
  ; Cylinder.finitePositive =
      λ n observable positive →
        toOrder (finiteExpectation source n observable)
          (finitePositive source n observable positive)
  ; Cylinder.selectedConverges = originalWilsonConverges source
  }

selectedAsSharedGramAlgebra :
  ∀ {Scalar} (laws : SelectedScalarConvergence Scalar) →
  Gram.ScalarConvergenceAlgebra Scalar (zero laws)
    (add laws) (multiply laws)
selectedAsSharedGramAlgebra laws = record
  { Gram.Converges = Converges laws
  ; Gram.constantConverges = constantConverges laws
  ; Gram.addConverges =
      λ first firstLimit second secondLimit →
        addConverges laws first second firstLimit secondLimit
  ; Gram.multiplyConstantConverges = multiplyConstantConverges laws
  }

module _
    {Configuration Measure : Nat → Set}
    {Observable Scalar : Set}
    {realization : CylinderRealization Configuration Observable Scalar}
    {laws : SelectedScalarConvergence Scalar}
    (source : ActualVariableCutoffCylinderFamily
      Configuration Measure Observable Scalar realization laws)
    (conjugate : Scalar → Scalar)
    (reflect : Observable → Observable)
    (product : Observable → Observable → Observable)
    where

  selectedGramOperations :
    Gram.PhysicalOSOperations (Observable → Scalar) Observable Scalar
  selectedGramOperations = record
    { Gram.zero = zero laws
    ; Gram.add = add laws
    ; Gram.multiply = multiply laws
    ; Gram.conjugate = conjugate
    ; Gram.reflectObservable = reflect
    ; Gram.multiplyObservable = product
    ; Gram.expectation = λ measure observable → measure observable
    }

  selectedReflectedGramEntryConverges :
    ∀ left right →
    Converges laws
      (λ n → Gram.physicalReflectedGramEntry selectedGramOperations
        (finiteExpectation source n) left right)
      (Gram.physicalReflectedGramEntry selectedGramOperations
        (continuumExpectation source) left right)
  selectedReflectedGramEntryConverges left right =
    multiplyConstantConverges laws
      (multiply laws (conjugate (Gram.coefficient left))
        (Gram.coefficient right))
      (λ n → finiteExpectation source n
        (product (reflect (Gram.observable left)) (Gram.observable right)))
      (continuumExpectation source
        (product (reflect (Gram.observable left)) (Gram.observable right)))
      (originalWilsonConverges source
        (product (reflect (Gram.observable left)) (Gram.observable right)))

  -- Both finite sums are consumed by the EXISTING shared Gram lemma.
  -- Every entry is a selected observable of the SAME E1 source.
  selectedReflectedGramConverges :
    ∀ family →
    Converges laws
      (λ n → Gram.physicalReflectedGramQuadraticForm selectedGramOperations
        (finiteExpectation source n) family)
      (Gram.physicalReflectedGramQuadraticForm selectedGramOperations
        (continuumExpectation source) family)
  selectedReflectedGramConverges family =
    Gram.finiteSumCommutesWithLimit (selectedAsSharedGramAlgebra laws)
      (Gram.tests family)
      (λ left n →
        Gram.sumList (add laws) (zero laws) (Gram.tests family)
          (λ right → Gram.physicalReflectedGramEntry selectedGramOperations
            (finiteExpectation source n) left right))
      (λ left →
        Gram.sumList (add laws) (zero laws) (Gram.tests family)
          (λ right → Gram.physicalReflectedGramEntry selectedGramOperations
            (continuumExpectation source) left right))
      (λ left →
        Gram.finiteSumCommutesWithLimit (selectedAsSharedGramAlgebra laws)
          (Gram.tests family)
          (λ right n → Gram.physicalReflectedGramEntry selectedGramOperations
            (finiteExpectation source n) left right)
          (λ right → Gram.physicalReflectedGramEntry selectedGramOperations
            (continuumExpectation source) left right)
          (selectedReflectedGramEntryConverges left))

  -- Actual finite RP is an inhabited premise on the admitted decoder,
  -- not a proposition-valued metadata field or an assertion for all lists.
  -- Physical reflection/product meanings and positive-time test coverage
  -- must be supplied by the original source when instantiating this adapter.
  selectedVariableCutoffOSGramLimit :
    (TestFamily : Set)
    (decode : TestFamily → Gram.PhysicalOSFiniteTestFamily Observable Scalar) →
    (∀ n family → Nonnegative laws
      (Gram.physicalReflectedGramQuadraticForm selectedGramOperations
        (finiteExpectation source n) (decode family))) →
    OS.OSGramLimitData (Observable → Scalar) TestFamily Scalar
  selectedVariableCutoffOSGramLimit TestFamily decode finiteRP = record
    { OS.finiteSchwinger = finiteExpectation source
    ; OS.continuumSchwinger = continuumExpectation source
    ; OS.reflectedGramQuadraticForm =
        λ measure family →
          Gram.physicalReflectedGramQuadraticForm selectedGramOperations
            measure (decode family)
    ; OS.scalarLimit = record { Selected.Converges = Converges laws }
    ; OS.Nonnegative = Nonnegative laws
    ; OS.gramQuadraticFormConverges =
        λ family → selectedReflectedGramConverges (decode family)
    ; OS.finiteGramNonnegative = finiteRP
    ; OS.nonnegativeConeClosed = nonnegativeClosed laws
    }

  selectedVariableCutoffContinuumRP :
    (TestFamily : Set)
    (decode : TestFamily → Gram.PhysicalOSFiniteTestFamily Observable Scalar)
    (finiteRP : ∀ n family → Nonnegative laws
      (Gram.physicalReflectedGramQuadraticForm selectedGramOperations
        (finiteExpectation source n) (decode family))) →
    OS.GramReflectionPositive
      (selectedVariableCutoffOSGramLimit TestFamily decode finiteRP)
      (continuumExpectation source)
  selectedVariableCutoffContinuumRP TestFamily decode finiteRP =
    OS.continuumReflectionPositiveFromGramTopology
      (selectedVariableCutoffOSGramLimit TestFamily decode finiteRP)


------------------------------------------------------------------------
-- Terminal physical-time comparison on the SAME selected source.
-- The signed forms below are encoded as nonnegative residuals, so the
-- theorem works for the actual ordered real algebra without importing
-- a total limit or an energy-to-rational coordinate. The cutoff defect
-- is itself a selected sequence with limit zero. Neither transfer
-- comparison nor noncollapse is assumed for the continuum.
------------------------------------------------------------------------

selectedAffineDefectClosed :
  ∀ {Scalar} (laws : SelectedScalarConvergence Scalar)
    (a b : Scalar) (left right error : Nat → Scalar)
    (leftLimit rightLimit : Scalar) →
  Converges laws left leftLimit →
  Converges laws right rightLimit →
  Converges laws error (zero laws) →
  (∀ n → Nonnegative laws
    (add laws (add laws (multiply laws a (left n))
                        (multiply laws b (right n))) (error n))) →
  Nonnegative laws
    (add laws (add laws (multiply laws a leftLimit)
                        (multiply laws b rightLimit)) (zero laws))
selectedAffineDefectClosed laws a b left right error leftLimit rightLimit
    lc rc ec nonnegative =
  nonnegativeClosed laws _ _
    (addConverges laws _ _ error (zero laws)
      (addConverges laws _ _ _ _
        (multiplyConstantConverges laws a left leftLimit lc)
        (multiplyConstantConverges laws b right rightLimit rc))
      ec)
    nonnegative

module _
    {Configuration Measure : Nat → Set}
    {Observable Scalar : Set}
    {realization : CylinderRealization Configuration Observable Scalar}
    {laws : SelectedScalarConvergence Scalar}
    (source : ActualVariableCutoffCylinderFamily
      Configuration Measure Observable Scalar realization laws)
    (conjugate : Scalar → Scalar)
    (reflect : Observable → Observable)
    (product : Observable → Observable → Observable)
  where

  -- The shifted family is the physical half-time translate of the
  -- centered family when applying the theorem to the OS generator.
  -- No new expectation functional: both forms use the original E1.
  selectedPhysicalTimeGramDefectClosed :
    (a b : Scalar)
    (family shifted : Gram.PhysicalOSFiniteTestFamily Observable Scalar)
    (error : Nat → Scalar) →
    Converges laws error (zero laws) →
    (∀ n → Nonnegative laws
      (add laws
        (add laws
          (multiply laws a (Gram.physicalReflectedGramQuadraticForm
            (selectedGramOperations source conjugate reflect product)
            (finiteExpectation source n) family))
          (multiply laws b (Gram.physicalReflectedGramQuadraticForm
            (selectedGramOperations source conjugate reflect product)
            (finiteExpectation source n) shifted)))
        (error n))) →
    Nonnegative laws
      (add laws
        (add laws
          (multiply laws a (Gram.physicalReflectedGramQuadraticForm
            (selectedGramOperations source conjugate reflect product)
            (continuumExpectation source) family))
          (multiply laws b (Gram.physicalReflectedGramQuadraticForm
            (selectedGramOperations source conjugate reflect product)
            (continuumExpectation source) shifted)))
        (zero laws))
  selectedPhysicalTimeGramDefectClosed a b family shifted error ec finite =
    selectedAffineDefectClosed laws a b
      (λ n → Gram.physicalReflectedGramQuadraticForm
        (selectedGramOperations source conjugate reflect product)
        (finiteExpectation source n) family)
      (λ n → Gram.physicalReflectedGramQuadraticForm
        (selectedGramOperations source conjugate reflect product)
        (finiteExpectation source n) shifted)
      error _ _
      (selectedReflectedGramConverges source conjugate reflect product family)
      (selectedReflectedGramConverges source conjugate reflect product shifted)
      ec finite

  -- Noncollapse can be paid by a lower bound on a genuinely separated
  -- reflected Gram test; the constant lower floor is not a cutoff
  -- dependent bare plaquette variance. This is the very same E1 limit.
  selectedSeparatedGramFloorClosed :
    (family : Gram.PhysicalOSFiniteTestFamily Observable Scalar)
    (oneCoefficient floorCoefficient : Scalar)
    (error : Nat → Scalar) →
    Converges laws error (zero laws) →
    (∀ n → Nonnegative laws
      (add laws
        (add laws
          (multiply laws oneCoefficient
            (Gram.physicalReflectedGramQuadraticForm
              (selectedGramOperations source conjugate reflect product)
              (finiteExpectation source n) family))
          floorCoefficient)
        (error n))) →
    Nonnegative laws
      (add laws
        (add laws
          (multiply laws oneCoefficient
            (Gram.physicalReflectedGramQuadraticForm
              (selectedGramOperations source conjugate reflect product)
              (continuumExpectation source) family))
          floorCoefficient)
        (zero laws))
  selectedSeparatedGramFloorClosed family oneCoefficient floorCoefficient error ec finite =
    nonnegativeClosed laws _ _
      (addConverges laws _ _ error (zero laws)
        (addConverges laws _ _ (λ _ → floorCoefficient) floorCoefficient
          (multiplyConstantConverges laws oneCoefficient _ _
            (selectedReflectedGramConverges source conjugate reflect product family))
          (constantConverges laws floorCoefficient))
        ec)
      finite
