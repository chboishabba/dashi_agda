module DASHI.Physics.YangMills.BalabanCMP119Equation171WeightedStepApproximationExact where

------------------------------------------------------------------------
-- CMP119 ONE-STEP T FACTOR -> HAAR-WEIGHTED EQ.(1.71) APPROXIMATION
--
-- For every source (sequence, component, ordered step):
--
--   source oneStepValue
--     = literal Eq.(1.71) source T-mass
--
-- and the refinement-n approximation is the corresponding Haar-weighted
-- Gate4 quadrature.  The marked error is then exactly bounded by that slice's
-- tagged oscillation modulus.
--
-- Feeding this adapter into BalabanCMP119FactorizedDensityApproximationExact
-- propagates the local Eq.(1.71) errors through (2.20), (2.19), and (2.18).
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans)

open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; absℝ; _-ℝ_; _≤ℝ_)
open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanCMP119Equation218FactorizedFunctionalDensityExact as Factor
import DASHI.Physics.YangMills.BalabanCMP119FactorizedDensityApproximationExact as Approx
import DASHI.Physics.YangMills.BalabanCMP122Equation171TOperationSemanticsExact as Eq171
import DASHI.Physics.YangMills.BalabanCMP122Equation171WeightedGate4RefinementLimitExact as Weighted
import DASHI.Physics.YangMills.BalabanCMP122Equation171WeightedGate4QuadratureSliceExact as Slice
import DASHI.Physics.YangMills.BalabanCompactHaarMassExactTaggedPartitionExact as Tagged
import DASHI.Physics.YangMills.BalabanFederbushRationalMatrixRealImageRound208Exact as RingEmbed
import DASHI.Physics.YangMills.BalabanRealSequenceLimitByVanishingErrorExact as Seq
import DASHI.Physics.YangMills.BalabanCMP119FactorizedMarkedBudgetVanishesExact as Budget
import DASHI.Physics.YangMills.BalabanRealVanishingFiniteAlgebraExact as Vanishing

record CMP119Equation171WeightedStepApproximation
    {trajectory split SlowField Sequence Component Step}
    (factorized :
      Factor.CMP119Equation218FactorizedFunctionalData
        {trajectory = trajectory} {split = split}
        SlowField Sequence Component Step)
    {Scale Fine FunctionalValue : Set}
    (embedding :
      RingEmbed.RationalRealRingEmbedding)
    (sequenceLimit :
      Seq.RealSequenceLimitByVanishingError) : Set₂ where
  field
    sourceTAt :
      Sequence → Component → Step →
      Eq171.CMP122Equation171TOperationSemantics Fine SlowField

    quadratureAt :
      (sequence : Sequence) →
      (component : Component) →
      (step : Step) →
      Weighted.Equation171WeightedGate4RefinementLimit
        {Scale = Scale} {Fine = Fine} {SlowField = SlowField}
        {Component = Component} {Functional = FunctionalValue}
        (sourceTAt sequence component step) embedding sequenceLimit

    sourceStepIsEquation171Mass :
      ∀ scale sequence component step slow →
      Factor.oneStepValue factorized
        scale sequence component step slow
      ≡
      Eq171.sourceTOperationMass
        (sourceTAt sequence component step)
        scale slow

    ordinaryMajorant :
      Nat → Sequence → Component → Step → SlowField → ℝ

    ordinaryNonnegative :
      ∀ scale sequence component step slow →
      0ℝ ≤ℝ ordinaryMajorant
        scale sequence component step slow

    sourceStepBound :
      ∀ scale sequence component step slow →
      absℝ
        (Factor.oneStepValue factorized
          scale sequence component step slow)
      ≤ℝ ordinaryMajorant
        scale sequence component step slow

    approximateStepBound :
      ∀ refinement scale sequence component step slow →
      absℝ
        (Weighted.weightedGate4MassAt
          (quadratureAt sequence component step)
          refinement scale slow)
      ≤ℝ ordinaryMajorant
        scale sequence component step slow

    residualMajorant :
      Nat → Sequence → SlowField → ℝ

    residualMajorantNonnegative :
      ∀ scale sequence slow →
      0ℝ ≤ℝ residualMajorant scale sequence slow

    residualBound :
      ∀ scale sequence slow →
      absℝ (Factor.sequenceResidual factorized
        scale sequence slow)
      ≤ℝ residualMajorant scale sequence slow

open CMP119Equation171WeightedStepApproximation public

markedMajorant :
  ∀ {trajectory split SlowField Sequence Component Step factorized
      Scale Fine FunctionalValue embedding sequenceLimit} →
  CMP119Equation171WeightedStepApproximation
    {trajectory = trajectory} {split = split}
    {SlowField = SlowField} {Sequence = Sequence}
    {Component = Component} {Step = Step}
    factorized
    {Scale = Scale} {Fine = Fine} {FunctionalValue = FunctionalValue}
    embedding sequenceLimit →
  Nat → Nat → Sequence → Component → Step → SlowField → ℝ
markedMajorant dataSet refinement scale sequence component step slow =
  Tagged.modulus
    (Slice.taggedAt
      (Weighted.sliceAt
        (quadratureAt dataSet sequence component step)
        refinement)
      scale slow)

markedMajorantNonnegative :
  ∀ {trajectory split SlowField Sequence Component Step factorized
      Scale Fine FunctionalValue embedding sequenceLimit}
    (dataSet :
      CMP119Equation171WeightedStepApproximation
        {trajectory = trajectory} {split = split}
        {SlowField = SlowField} {Sequence = Sequence}
        {Component = Component} {Step = Step}
        factorized
        {Scale = Scale} {Fine = Fine} {FunctionalValue = FunctionalValue}
        embedding sequenceLimit)
    refinement scale sequence component step slow →
  0ℝ ≤ℝ markedMajorant
    dataSet refinement scale sequence component step slow
markedMajorantNonnegative dataSet refinement scale sequence component step slow =
  Tagged.modulusNonnegative
    (Slice.taggedAt
      (Weighted.sliceAt
        (quadratureAt dataSet sequence component step)
        refinement)
      scale slow)

-- Common source error theorem: no coupling-history or all-Nat activity
-- premise is required to transport this one selected component integral.
equation171SelectedStepError :
  ∀ {Scale Fine SlowField Component FunctionalValue : Set}
    {sourceT : Eq171.CMP122Equation171TOperationSemantics Fine SlowField}
    {embedding : RingEmbed.RationalRealRingEmbedding}
    {sequenceLimit : Seq.RealSequenceLimitByVanishingError}
    (quadrature :
      Weighted.Equation171WeightedGate4RefinementLimit
        {Scale = Scale} {Fine = Fine} {SlowField = SlowField}
        {Component = Component} {Functional = FunctionalValue}
        sourceT embedding sequenceLimit)
    (refinement scale : Nat) (slow : SlowField) (selectedStep : ℝ) →
  selectedStep ≡ Eq171.sourceTOperationMass sourceT scale slow →
  absℝ
    (selectedStep -ℝ
      Weighted.weightedGate4MassAt quadrature refinement scale slow)
  ≤ℝ Tagged.modulus
        (Slice.taggedAt (Weighted.sliceAt quadrature refinement) scale slow)
equation171SelectedStepError {sourceT = sourceT}
  quadrature refinement scale slow selectedStep sourceIdentity =
  subst
    (λ sourceValue →
      absℝ
        (sourceValue -ℝ
          Weighted.weightedGate4MassAt quadrature refinement scale slow)
      ≤ℝ Tagged.modulus
        (Slice.taggedAt (Weighted.sliceAt quadrature refinement) scale slow))
    (sym (trans sourceIdentity
      (Eq171.equation171DefinesTOperationMass sourceT scale slow)))
    (Weighted.weightedSliceErrorBound quadrature refinement scale slow)

sourceStepToWeightedQuadratureError :
  ∀ {trajectory split SlowField Sequence Component Step factorized
      Scale Fine FunctionalValue embedding sequenceLimit}
    (dataSet :
      CMP119Equation171WeightedStepApproximation
        {trajectory = trajectory} {split = split}
        {SlowField = SlowField} {Sequence = Sequence}
        {Component = Component} {Step = Step}
        factorized
        {Scale = Scale} {Fine = Fine} {FunctionalValue = FunctionalValue}
        embedding sequenceLimit)
    refinement scale sequence component step slow →
  absℝ
    (Factor.oneStepValue factorized
      scale sequence component step slow
      -ℝ
     Weighted.weightedGate4MassAt
       (quadratureAt dataSet sequence component step)
       refinement scale slow)
  ≤ℝ
  markedMajorant
    dataSet refinement scale sequence component step slow
sourceStepToWeightedQuadratureError
  dataSet refinement scale sequence component step slow =
  equation171SelectedStepError
    (quadratureAt dataSet sequence component step)
    refinement scale slow _
    (sourceStepIsEquation171Mass dataSet scale sequence component step slow)

asFactorizedDensityApproximation :
  ∀ {trajectory split SlowField Sequence Component Step factorized
      Scale Fine FunctionalValue embedding sequenceLimit} →
  CMP119Equation171WeightedStepApproximation
    {trajectory = trajectory} {split = split}
    {SlowField = SlowField} {Sequence = Sequence}
    {Component = Component} {Step = Step}
    factorized
    {Scale = Scale} {Fine = Fine} {FunctionalValue = FunctionalValue}
    embedding sequenceLimit →
  Approx.CMP119FactorizedDensityApproximation
    SlowField Sequence Component Step
asFactorizedDensityApproximation
  {factorized = factorized} dataSet = record
  { Approx.CMP119FactorizedDensityApproximation.admissibleSequences =
      Factor.admissibleSequences factorized
  ; Approx.CMP119FactorizedDensityApproximation.componentsAt =
      Factor.componentsAt factorized
  ; Approx.CMP119FactorizedDensityApproximation.orderedStepsAt =
      Factor.orderedStepsAt factorized
  ; Approx.CMP119FactorizedDensityApproximation.sourceStep =
      Factor.oneStepValue factorized
  ; Approx.CMP119FactorizedDensityApproximation.approximateStep =
      λ refinement scale sequence component step slow →
        Weighted.weightedGate4MassAt
          (quadratureAt dataSet sequence component step)
          refinement scale slow
  ; Approx.CMP119FactorizedDensityApproximation.ordinaryMajorant =
      ordinaryMajorant dataSet
  ; Approx.CMP119FactorizedDensityApproximation.markedMajorant =
      markedMajorant dataSet
  ; Approx.CMP119FactorizedDensityApproximation.residualFactor =
      Factor.sequenceResidual factorized
  ; Approx.CMP119FactorizedDensityApproximation.residualMajorant =
      residualMajorant dataSet
  ; Approx.CMP119FactorizedDensityApproximation.ordinaryNonnegative =
      ordinaryNonnegative dataSet
  ; Approx.CMP119FactorizedDensityApproximation.markedNonnegative =
      markedMajorantNonnegative dataSet
  ; Approx.CMP119FactorizedDensityApproximation.sourceStepBound =
      sourceStepBound dataSet
  ; Approx.CMP119FactorizedDensityApproximation.approximateStepBound =
      approximateStepBound dataSet
  ; Approx.CMP119FactorizedDensityApproximation.stepDifferenceBound =
      sourceStepToWeightedQuadratureError dataSet
  ; Approx.CMP119FactorizedDensityApproximation.residualMajorantNonnegative =
      residualMajorantNonnegative dataSet
  ; Approx.CMP119FactorizedDensityApproximation.residualBound =
      residualBound dataSet
  }

cmp119Equation171WeightedStepErrorCompilerLevel : ProofLevel
cmp119Equation171WeightedStepErrorCompilerLevel = machineChecked

cmp119Equation171ToFactorizedApproximationCompilerLevel : ProofLevel
cmp119Equation171ToFactorizedApproximationCompilerLevel = machineChecked

-- Remaining one-step analytic/source work:
--  * identify each extracted changed source step with the appropriate Eq.(1.71)
--    source T operation (unchanged steps need their own source realization);
--  * produce a refinement-independent ordinary majorant.
literalCMP119StepIsEquation171OperationLevel : ProofLevel
literalCMP119StepIsEquation171OperationLevel = conditional

literalCMP119StepUniformOrdinaryMajorantLevel : ProofLevel
literalCMP119StepUniformOrdinaryMajorantLevel = conditional

------------------------------------------------------------------------
-- Preferred finite-history entry: the existing finite Equation218 evaluator
-- supplies these lists and values directly. No impossible requirement that
-- every Nat lies before a finite terminal scale. Total evaluator data can
-- be extended off the active range without asserting physical admissibility
-- there. The caller must still identify the actual selected source steps.
-- The algebra below is the SAME Approx/Budget consumer, not a second RG.
------------------------------------------------------------------------

module _
    {SlowField Sequence Component Step Scale Fine FunctionalValue : Set}
    (embedding : RingEmbed.RationalRealRingEmbedding)
    (sequenceLimit : Seq.RealSequenceLimitByVanishingError)
    (sequences : Nat → List Sequence)
    (components : Nat → Sequence → List Component)
    (steps : Nat → Sequence → Component → List Step)
    (stepValue : Nat → Sequence → Component → Step → SlowField → ℝ)
    (residual : Nat → Sequence → SlowField → ℝ)
    (sourceT : Sequence → Component → Step →
      Eq171.CMP122Equation171TOperationSemantics Fine SlowField)
    (quadrature : (sequence : Sequence) → (component : Component) →
      (step : Step) →
      Weighted.Equation171WeightedGate4RefinementLimit
        {Scale = Scale} {Fine = Fine} {SlowField = SlowField}
        {Component = Component} {Functional = FunctionalValue}
        (sourceT sequence component step) embedding sequenceLimit)
    (stepIdentity : ∀ scale sequence component step slow →
      stepValue scale sequence component step slow ≡
      Eq171.sourceTOperationMass (sourceT sequence component step) scale slow)
    (ordinary : Nat → Sequence → Component → Step → SlowField → ℝ)
    (ordinaryNN : ∀ scale sequence component step slow →
      0ℝ ≤ℝ ordinary scale sequence component step slow)
    (sourceBound : ∀ scale sequence component step slow →
      absℝ (stepValue scale sequence component step slow) ≤ℝ
      ordinary scale sequence component step slow)
    (approxBound : ∀ refinement scale sequence component step slow →
      absℝ (Weighted.weightedGate4MassAt
        (quadrature sequence component step) refinement scale slow) ≤ℝ
      ordinary scale sequence component step slow)
    (residualMajor : Nat → Sequence → SlowField → ℝ)
    (residualNN : ∀ scale sequence slow → 0ℝ ≤ℝ residualMajor scale sequence slow)
    (residualBounded : ∀ scale sequence slow →
      absℝ (residual scale sequence slow) ≤ℝ residualMajor scale sequence slow)
  where

  finiteWeightedFactorizedApproximation :
    Approx.CMP119FactorizedDensityApproximation SlowField Sequence Component Step
  finiteWeightedFactorizedApproximation = record
    { Approx.CMP119FactorizedDensityApproximation.admissibleSequences = sequences
    ; Approx.CMP119FactorizedDensityApproximation.componentsAt = components
    ; Approx.CMP119FactorizedDensityApproximation.orderedStepsAt = steps
    ; Approx.CMP119FactorizedDensityApproximation.sourceStep = stepValue
    ; Approx.CMP119FactorizedDensityApproximation.approximateStep =
        λ refinement scale sequence component step slow →
          Weighted.weightedGate4MassAt
            (quadrature sequence component step) refinement scale slow
    ; Approx.CMP119FactorizedDensityApproximation.ordinaryMajorant = ordinary
    ; Approx.CMP119FactorizedDensityApproximation.markedMajorant =
        λ refinement scale sequence component step slow →
          Tagged.modulus (Slice.taggedAt
            (Weighted.sliceAt (quadrature sequence component step) refinement)
            scale slow)
    ; Approx.CMP119FactorizedDensityApproximation.residualFactor = residual
    ; Approx.CMP119FactorizedDensityApproximation.residualMajorant = residualMajor
    ; Approx.CMP119FactorizedDensityApproximation.ordinaryNonnegative = ordinaryNN
    ; Approx.CMP119FactorizedDensityApproximation.markedNonnegative =
        λ refinement scale sequence component step slow →
          Tagged.modulusNonnegative (Slice.taggedAt
            (Weighted.sliceAt (quadrature sequence component step) refinement)
            scale slow)
    ; Approx.CMP119FactorizedDensityApproximation.sourceStepBound = sourceBound
    ; Approx.CMP119FactorizedDensityApproximation.approximateStepBound = approxBound
    ; Approx.CMP119FactorizedDensityApproximation.stepDifferenceBound =
        λ refinement scale sequence component step slow →
          equation171SelectedStepError
            (quadrature sequence component step) refinement scale slow _
            (stepIdentity scale sequence component step slow)
    ; Approx.CMP119FactorizedDensityApproximation.residualMajorantNonnegative =
        residualNN
    ; Approx.CMP119FactorizedDensityApproximation.residualBound = residualBounded
    }

  finiteWeightedFactorizedMarkedVanishing :
    (algebra : Vanishing.RealVanishingFiniteAlgebra sequenceLimit) →
    Budget.CMP119FactorizedStepMarkedVanishing
      finiteWeightedFactorizedApproximation sequenceLimit algebra
  finiteWeightedFactorizedMarkedVanishing algebra = record
    { Budget.CMP119FactorizedStepMarkedVanishing.stepMarkedVanishes =
        λ scale sequence component step slow →
          Weighted.oscillationModulusVanishes
            (quadrature sequence component step) scale slow
    }
