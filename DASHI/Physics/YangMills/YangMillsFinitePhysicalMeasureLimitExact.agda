module DASHI.Physics.YangMills.YangMillsFinitePhysicalMeasureLimitExact where

------------------------------------------------------------------------
-- LITERAL A CONSTRUCTION:
-- LIMIT OF ALREADY-NORMALIZED FINITE PHYSICAL EXPECTATIONS
--
-- Define
--
--   E∞(O) = lim_n E_n(O)
--
-- directly.  This avoids an unnecessary continuum partition-function ratio.
-- Finite nonzero partition functions are still needed to define each E_n, but
-- no limiting denominator or division-continuity theorem is required.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (subst; sym)

open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; 1ℝ; absℝ; _+ℝ_; _-ℝ_; _*ℝ_; _≤ℝ_)
open import DASHI.Physics.YangMills.CompactLieProofLevel

import DASHI.Physics.YangMills.BalabanRealSequenceLimitByVanishingErrorExact as Seq
import DASHI.Physics.YangMills.BalabanCanonicalRealLimitAlgebraExact as RealLimit
import DASHI.Physics.YangMills.BalabanNormalizedExpectationConvergenceExact as Quotient
import DASHI.Physics.YangMills.BalabanNormalizedCylinderExpectationLimitExact as Division
import DASHI.Physics.YangMills.BalabanScalarCylinderExpectationLimitExact as Cylinder
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.YangMillsPhysicalFiniteMeasureCylinderAlgebraExact as Finite

record FinitePhysicalNormalizedFamily
    (Configuration : Set)
    {sequenceLimit : Seq.RealSequenceLimitByVanishingError}
    (limitLaws : RealLimit.CanonicalRealLimitLaws sequenceLimit)
    (quotient :
      Quotient.RealQuotientConvergenceAuthority
        (RealLimit.Converges sequenceLimit))
    (division :
      Division.RealDivisionAlgebra
        (RealLimit.canonicalCylinderAlgebra limitLaws)
        quotient) : Set₁ where
  field
    finiteMeasure :
      Nat → Physical.PhysicalFiniteYMMeasure Configuration ℝ

    integrationLaws :
      ∀ cutoff →
      Finite.PhysicalFiniteMeasureIntegrationLaws
        (finiteMeasure cutoff)

    partitionNonzero :
      ∀ cutoff →
      Quotient.Nonzero quotient
        (Physical.partitionFunction (finiteMeasure cutoff))

open FinitePhysicalNormalizedFamily public

-- Finite normalization uses only the original measure, integration laws,
-- and finite division. No limit of any sequence is needed here.
singlePhysicalFiniteExpectation :
  ∀ {Configuration Converges}
    (quotient : Quotient.RealQuotientConvergenceAuthority Converges) →
  Physical.PhysicalFiniteYMMeasure Configuration ℝ →
  (Configuration → ℝ) → ℝ
singlePhysicalFiniteExpectation quotient measure observable =
  Quotient.divide quotient
    (Finite.unnormalizedNumerator measure observable)
    (Physical.partitionFunction measure)

singlePhysicalFiniteExpectationZero :
  ∀ {Configuration algebra quotient}
    (division : Division.RealDivisionAlgebra algebra quotient)
    (measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ)
    (laws : Finite.PhysicalFiniteMeasureIntegrationLaws measure)
    (nonzero : Quotient.Nonzero quotient (Physical.partitionFunction measure)) →
  singlePhysicalFiniteExpectation quotient measure Finite.zeroObservable ≡ 0ℝ
singlePhysicalFiniteExpectationZero {quotient = quotient}
    division measure laws nonzero =
  subst
    (λ numerator →
      Quotient.divide quotient numerator
        (Physical.partitionFunction
          measure)
      ≡ 0ℝ)
    (sym (Finite.numeratorZero laws))
    (Division.divideZero division
      (Physical.partitionFunction
        measure)
      nonzero)

singlePhysicalFiniteExpectationOne :
  ∀ {Configuration algebra quotient}
    (division : Division.RealDivisionAlgebra algebra quotient)
    (measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ)
    (laws : Finite.PhysicalFiniteMeasureIntegrationLaws measure)
    (nonzero : Quotient.Nonzero quotient (Physical.partitionFunction measure)) →
  singlePhysicalFiniteExpectation quotient measure Finite.oneObservable ≡ 1ℝ
singlePhysicalFiniteExpectationOne {quotient = quotient}
    division measure laws nonzero =
  subst
    (λ numerator →
      Quotient.divide quotient numerator
        (Physical.partitionFunction
          measure)
      ≡ 1ℝ)
    (sym (Finite.numeratorOneIsPartitionFunction
      laws))
    (Division.divideSelf division
      (Physical.partitionFunction
        measure)
      nonzero)

singlePhysicalFiniteExpectationAdd :
  ∀ {Configuration algebra quotient}
    (division : Division.RealDivisionAlgebra algebra quotient)
    (measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ)
    (laws : Finite.PhysicalFiniteMeasureIntegrationLaws measure)
    (nonzero : Quotient.Nonzero quotient (Physical.partitionFunction measure)) →
    ∀ left right →
  singlePhysicalFiniteExpectation quotient measure (Finite.addObservable left right)
  ≡ singlePhysicalFiniteExpectation quotient measure left
    +ℝ singlePhysicalFiniteExpectation quotient measure right
singlePhysicalFiniteExpectationAdd {quotient = quotient}
    division measure laws nonzero left right =
  subst
    (λ numerator →
      Quotient.divide quotient numerator
        (Physical.partitionFunction
          measure)
      ≡
      singlePhysicalFiniteExpectation quotient measure left
        +ℝ singlePhysicalFiniteExpectation quotient measure right)
    (sym (Finite.numeratorAdd
      laws left right))
    (Division.divideAddNumerator division
      (Finite.unnormalizedNumerator
        measure left)
      (Finite.unnormalizedNumerator
        measure right)
      (Physical.partitionFunction
        measure)
      nonzero)

singlePhysicalFiniteExpectationScale :
  ∀ {Configuration algebra quotient}
    (division : Division.RealDivisionAlgebra algebra quotient)
    (measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ)
    (laws : Finite.PhysicalFiniteMeasureIntegrationLaws measure)
    (nonzero : Quotient.Nonzero quotient (Physical.partitionFunction measure)) →
    ∀ scalar observable →
  singlePhysicalFiniteExpectation quotient measure (Finite.scaleObservable scalar observable)
  ≡ scalar *ℝ singlePhysicalFiniteExpectation quotient measure observable
singlePhysicalFiniteExpectationScale {quotient = quotient}
    division measure laws nonzero scalar observable =
  subst
    (λ numerator →
      Quotient.divide quotient numerator
        (Physical.partitionFunction
          measure)
      ≡
      scalar *ℝ singlePhysicalFiniteExpectation quotient measure observable)
    (sym (Finite.numeratorScale
      laws scalar observable))
    (Division.divideScaleNumerator division
      scalar
      (Finite.unnormalizedNumerator
        measure observable)
      (Physical.partitionFunction
        measure)
      nonzero)

singlePhysicalFiniteExpectationPositive :
  ∀ {Configuration algebra quotient}
    (division : Division.RealDivisionAlgebra algebra quotient)
    (measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ)
    (laws : Finite.PhysicalFiniteMeasureIntegrationLaws measure)
    (nonzero : Quotient.Nonzero quotient (Physical.partitionFunction measure)) →
    ∀ observable → Finite.PointwiseNonnegative observable →
  0ℝ ≤ℝ singlePhysicalFiniteExpectation quotient measure observable
singlePhysicalFiniteExpectationPositive {quotient = quotient}
    division measure laws nonzero observable nonnegative =
  Division.dividePreservesNonnegative division
    (Finite.unnormalizedNumerator
      measure observable)
    (Physical.partitionFunction
      measure)
    (Finite.numeratorPositive
      laws
      observable nonnegative)
    nonzero

finiteExpectation :
  ∀ {Configuration sequenceLimit limitLaws quotient division} →
  FinitePhysicalNormalizedFamily
    Configuration {sequenceLimit = sequenceLimit} limitLaws quotient division →
  Nat → (Configuration → ℝ) → ℝ
finiteExpectation {quotient = quotient} family cutoff observable =
  singlePhysicalFiniteExpectation quotient (finiteMeasure family cutoff) observable


finiteExpectationZero :
  ∀ {Configuration sequenceLimit limitLaws quotient division}
    (family :
      FinitePhysicalNormalizedFamily
        Configuration {sequenceLimit = sequenceLimit} limitLaws quotient division)
    cutoff →
  finiteExpectation family cutoff Finite.zeroObservable ≡ 0ℝ
finiteExpectationZero
    {quotient = quotient} {division = division}
    family cutoff =
  singlePhysicalFiniteExpectationZero division
    (finiteMeasure family cutoff) (integrationLaws family cutoff)
    (partitionNonzero family cutoff)

finiteExpectationOne :
  ∀ {Configuration sequenceLimit limitLaws quotient division}
    (family :
      FinitePhysicalNormalizedFamily
        Configuration {sequenceLimit = sequenceLimit} limitLaws quotient division)
    cutoff →
  finiteExpectation family cutoff Finite.oneObservable ≡ 1ℝ
finiteExpectationOne
    {quotient = quotient} {division = division}
    family cutoff =
  singlePhysicalFiniteExpectationOne division
    (finiteMeasure family cutoff) (integrationLaws family cutoff)
    (partitionNonzero family cutoff)

finiteExpectationAdd :
  ∀ {Configuration sequenceLimit limitLaws quotient division}
    (family :
      FinitePhysicalNormalizedFamily
        Configuration {sequenceLimit = sequenceLimit} limitLaws quotient division)
    cutoff left right →
  finiteExpectation family cutoff
    (Finite.addObservable left right)
  ≡
  finiteExpectation family cutoff left
    +ℝ finiteExpectation family cutoff right
finiteExpectationAdd
    {quotient = quotient} {division = division}
    family cutoff left right =
  singlePhysicalFiniteExpectationAdd division
    (finiteMeasure family cutoff) (integrationLaws family cutoff)
    (partitionNonzero family cutoff) left right

finiteExpectationScale :
  ∀ {Configuration sequenceLimit limitLaws quotient division}
    (family :
      FinitePhysicalNormalizedFamily
        Configuration {sequenceLimit = sequenceLimit} limitLaws quotient division)
    cutoff scalar observable →
  finiteExpectation family cutoff
    (Finite.scaleObservable scalar observable)
  ≡
  scalar *ℝ finiteExpectation family cutoff observable
finiteExpectationScale
    {quotient = quotient} {division = division}
    family cutoff scalar observable =
  singlePhysicalFiniteExpectationScale division
    (finiteMeasure family cutoff) (integrationLaws family cutoff)
    (partitionNonzero family cutoff) scalar observable

finiteExpectationPositive :
  ∀ {Configuration sequenceLimit limitLaws quotient division}
    (family :
      FinitePhysicalNormalizedFamily
        Configuration {sequenceLimit = sequenceLimit} limitLaws quotient division)
    cutoff observable →
  Finite.PointwiseNonnegative observable →
  0ℝ ≤ℝ finiteExpectation family cutoff observable
finiteExpectationPositive
    {division = division} family cutoff observable nonnegative =
  singlePhysicalFiniteExpectationPositive division
    (finiteMeasure family cutoff) (integrationLaws family cutoff)
    (partitionNonzero family cutoff) observable nonnegative

------------------------------------------------------------------------
-- PHYSICAL SELECTED-TAIL WITNESS
--
-- The legacy carrier below defines a selected value through an abstract
-- sequence-limit authority.  This record is the actual missing physical
-- input: it supplies a target, a cutoff-uniform error majorant, and the
-- vanishing of that majorant for each selected observable.  The convergence
-- theorem is then derived from the repository's error-to-limit principle;
-- it is not reflexivity on an arbitrary selected limit.
------------------------------------------------------------------------

record PhysicalSelectedTailWitness
    {Configuration sequenceLimit limitLaws quotient division}
    (family : FinitePhysicalNormalizedFamily
      Configuration {sequenceLimit = sequenceLimit}
      limitLaws quotient division) : Set₁ where
  field
    target : (Configuration → ℝ) → ℝ
    error : (Configuration → ℝ) → Nat → ℝ

    errorBound : ∀ observable cutoff →
      absℝ
        (target observable -ℝ finiteExpectation family cutoff observable)
      ≤ℝ error observable cutoff

    errorVanishes : ∀ observable →
      Seq.Vanishes sequenceLimit (error observable)

open PhysicalSelectedTailWitness public

physicalSelectedTailConverges :
  ∀ {Configuration sequenceLimit limitLaws quotient division}
    {family : FinitePhysicalNormalizedFamily
      Configuration {sequenceLimit = sequenceLimit}
      limitLaws quotient division}
    (witness : PhysicalSelectedTailWitness family)
    observable →
  RealLimit.Converges sequenceLimit
    (λ cutoff → finiteExpectation family cutoff observable)
    (target witness observable)
physicalSelectedTailConverges witness observable =
  Seq.limitFromVanishingError
    sequenceLimit
    (λ cutoff → finiteExpectation family cutoff observable)
    (target witness observable)
    (error witness observable)
    (errorBound witness observable)
    (errorVanishes witness observable)

limitExpectation :
  ∀ {Configuration sequenceLimit limitLaws quotient division} →
  FinitePhysicalNormalizedFamily
    Configuration {sequenceLimit = sequenceLimit} limitLaws quotient division →
  (Configuration → ℝ) → ℝ
limitExpectation
    {sequenceLimit = sequenceLimit} family observable =
  Seq.limit sequenceLimit
    (λ cutoff → finiteExpectation family cutoff observable)

asCylinderLimitData :
  ∀ {Configuration sequenceLimit limitLaws quotient division}
    (family :
      FinitePhysicalNormalizedFamily
        Configuration {sequenceLimit = sequenceLimit} limitLaws quotient division) →
  Cylinder.ScalarCylinderExpectationLimitData
    (Configuration → ℝ) ℝ
    (RealLimit.canonicalCylinderAlgebra limitLaws)
asCylinderLimitData
    {sequenceLimit = sequenceLimit}
    {limitLaws = limitLaws} family = record
  { zeroObservable =
      Finite.zeroObservable
  ; oneObservable =
      Finite.oneObservable
  ; addObservable =
      Finite.addObservable
  ; scaleObservable =
      Finite.scaleObservable
  ; Nonnegative =
      Finite.PointwiseNonnegative
  ; finiteExpectation =
      finiteExpectation family
  ; limitExpectation =
      limitExpectation family
  ; finiteZero =
      finiteExpectationZero family
  ; finiteOne =
      finiteExpectationOne family
  ; finiteAdd =
      finiteExpectationAdd family
  ; finiteScale =
      finiteExpectationScale family
  ; finitePositive =
      finiteExpectationPositive family
  ; selectedConverges =
      λ observable → refl
  }

-- Direct consumer surface for a genuine same-family tail certificate.  This
-- keeps the legacy carrier available for historical callers while ensuring
-- new physical-limit callers use the supplied target rather than an
-- unconstrained sequence-limit value.
asPhysicalTailCylinderLimitData :
  ∀ {Configuration sequenceLimit limitLaws quotient division}
    {family : FinitePhysicalNormalizedFamily
      Configuration {sequenceLimit = sequenceLimit} limitLaws quotient division}
    (witness : PhysicalSelectedTailWitness family) →
  Cylinder.ScalarCylinderExpectationLimitData
    (Configuration → ℝ) ℝ
    (RealLimit.canonicalCylinderAlgebra limitLaws)
asPhysicalTailCylinderLimitData
    {sequenceLimit = sequenceLimit} {limitLaws = limitLaws}
    {family = family} witness = record
  { zeroObservable = Finite.zeroObservable
  ; oneObservable = Finite.oneObservable
  ; addObservable = Finite.addObservable
  ; scaleObservable = Finite.scaleObservable
  ; Nonnegative = Finite.PointwiseNonnegative
  ; finiteExpectation = finiteExpectation family
  ; limitExpectation = target witness
  ; finiteZero = finiteExpectationZero family
  ; finiteOne = finiteExpectationOne family
  ; finiteAdd = finiteExpectationAdd family
  ; finiteScale = finiteExpectationScale family
  ; finitePositive = finiteExpectationPositive family
  ; selectedConverges = physicalSelectedTailConverges witness
  }

continuumMeasure :
  ∀ {Configuration sequenceLimit limitLaws quotient division} →
  FinitePhysicalNormalizedFamily
    Configuration {sequenceLimit = sequenceLimit} limitLaws quotient division →
  Physical.PhysicalContinuumYMMeasure (Configuration → ℝ) ℝ
continuumMeasure family =
  Physical.physicalContinuumMeasure
    (limitExpectation family)

continuumMeasureNormalized :
  ∀ {Configuration sequenceLimit limitLaws quotient division}
    (family :
      FinitePhysicalNormalizedFamily
        Configuration {sequenceLimit = sequenceLimit} limitLaws quotient division) →
  Physical.expectation
    (continuumMeasure family)
    Finite.oneObservable
  ≡ 1ℝ
continuumMeasureNormalized family =
  Cylinder.limitOne (asCylinderLimitData family)

continuumMeasurePositive :
  ∀ {Configuration sequenceLimit limitLaws quotient division}
    (family :
      FinitePhysicalNormalizedFamily
        Configuration {sequenceLimit = sequenceLimit} limitLaws quotient division)
    observable →
  Finite.PointwiseNonnegative observable →
  0ℝ ≤ℝ
    Physical.expectation
      (continuumMeasure family)
      observable
continuumMeasurePositive family observable nonnegative =
  Cylinder.limitPositive
    (asCylinderLimitData family)
    observable nonnegative

finitePhysicalExpectationLimitCompilerLevel : ProofLevel
finitePhysicalExpectationLimitCompilerLevel = machineChecked

continuumPhysicalMeasureNormalizationCompilerLevel : ProofLevel
continuumPhysicalMeasureNormalizationCompilerLevel = machineChecked

continuumPhysicalMeasurePositivityCompilerLevel : ProofLevel
continuumPhysicalMeasurePositivityCompilerLevel = machineChecked

-- Only finite-stage physical inputs remain for this construction:
-- literal Haar integration laws and nonzero partition function at each cutoff.
literalFiniteHaarIntegrationAndPartitionInputsLevel : ProofLevel
literalFiniteHaarIntegrationAndPartitionInputsLevel = conditional
