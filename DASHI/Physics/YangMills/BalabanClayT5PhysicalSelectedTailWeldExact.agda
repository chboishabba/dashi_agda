{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanClayT5PhysicalSelectedTailWeldExact where

------------------------------------------------------------------------
-- DIRECT T5 -> CMP119 SELECTED-TAIL WELD
--
-- The configured T5 geometry owns a generic tail-controlled convergence
-- object.  The CMP119 carrier consumes an absolute real target/error witness.
-- This module is the direct same-family specialization between those two
-- existing consumers.  It does not assert the physical boundary or continuum
-- estimates; it only transports them when their metric/order/vanishing
-- meanings are supplied on the actual family.
--
-- Sources: Balaban, CMP 116 (1988), DOI 10.1007/BF01239022; Kotecký--Preiss,
-- CMP 103 (1986), DOI 10.1007/BF01211762.  The typed weld is DASHI-owned.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Nat using (Nat)
open import Relation.Binary.PropositionalEquality using (subst)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; absℝ; _-ℝ_; _≤ℝ_)
open import DASHI.Physics.YangMills.CompactLieProofLevel

import DASHI.Physics.YangMills.BalabanClayT5ThermodynamicUniformIntegrabilityExact as T5
import DASHI.Physics.YangMills.YangMillsFinitePhysicalMeasureLimitExact as Limit
import DASHI.Physics.YangMills.BalabanRealSequenceLimitByVanishingErrorExact as Seq
import DASHI.Physics.YangMills.BalabanCanonicalRealLimitAlgebraExact as RealLimit
import DASHI.Physics.YangMills.BalabanNormalizedExpectationConvergenceExact as Quotient
import DASHI.Physics.YangMills.BalabanNormalizedCylinderExpectationLimitExact as Division

record PhysicalAbsoluteTailFamily
    {Configuration sequenceLimit limitLaws quotient division}
    (family : Limit.FinitePhysicalNormalizedFamily
      Configuration {sequenceLimit = sequenceLimit}
      limitLaws quotient division) : Set₁ where
  field
    target : (Configuration → ℝ) → ℝ

    control : ∀ observable →
      T5.TailControlledConvergence ℝ
        (RealLimit.Converges sequenceLimit)
        (λ cutoff → Limit.finiteExpectation family cutoff observable)
        (target observable)

    distanceIsAbsolute : ∀ observable cutoff →
      T5.TailControlledConvergence.Distance
        (control observable)
        (Limit.finiteExpectation family cutoff observable)
        (target observable)
      ≡ absℝ
        (target observable -ℝ
          Limit.finiteExpectation family cutoff observable)

    orderIsReal : ∀ observable {left right : ℝ} →
      T5.TailControlledConvergence.LessEqual
        (control observable) left right →
      left ≤ℝ right

    tailVanishes : ∀ observable →
      Seq.Vanishes sequenceLimit
        (T5.TailControlledConvergence.targetTail
          (control observable))

open PhysicalAbsoluteTailFamily public

asPhysicalSelectedTailWitness :
  ∀ {Configuration sequenceLimit limitLaws quotient division}
    {family : Limit.FinitePhysicalNormalizedFamily
      Configuration {sequenceLimit = sequenceLimit}
      limitLaws quotient division} →
  PhysicalAbsoluteTailFamily family →
  Limit.PhysicalSelectedTailWitness family
asPhysicalSelectedTailWitness data = record
  { Limit.PhysicalSelectedTailWitness.target = target data
  ; Limit.PhysicalSelectedTailWitness.error =
      λ observable →
        T5.TailControlledConvergence.targetTail
          (control data observable)
  ; Limit.PhysicalSelectedTailWitness.errorBound =
      λ observable cutoff →
        orderIsReal data observable
          (subst
            (λ lower →
              T5.TailControlledConvergence.LessEqual
                (control data observable)
                lower
                (T5.TailControlledConvergence.targetTail
                  (control data observable) cutoff))
            (distanceIsAbsolute data observable cutoff)
            (T5.TailControlledConvergence.targetDistanceControlled
              (control data observable) cutoff))
  ; Limit.PhysicalSelectedTailWitness.errorVanishes =
      tailVanishes data
  }

physicalSelectedTailWeldLevel : ProofLevel
physicalSelectedTailWeldLevel = machineChecked

physicalSelectedTailInputsLevel : ProofLevel
physicalSelectedTailInputsLevel = conditional
