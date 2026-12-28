module DASHI.Physics.YangMills.BalabanSu3GaussianCompletionExact where

------------------------------------------------------------------------
-- Exact algebraic Gaussian/tadpole completion surface for the 2^4 SU(3)
-- block.  The carrier is the actual 136-coordinate block fluctuation
-- space (17 link modes x 8 su(3) coordinates).
--
-- The identity is separated from the analytic hypotheses needed to prove
-- coercivity, locality, and a literal Wilson Hessian realization.
------------------------------------------------------------------------

open import Agda.Primitive using (Level)
open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Equality using (_≡_)
open import Relation.Binary.PropositionalEquality using (sym; trans)
open import Agda.Builtin.Nat using (Nat)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (trans; sym)
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ; _+ℝ_)
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  ( ProofLevel; machineChecked; conditional )

BlockFluctuation136 : Set
BlockFluctuation136 = Fin 136 → ℝ

record GaussianCompletionModel (X : Set) : Set₁ where
  field
    quadraticEnergy : X → ℝ
    tadpole : X → ℝ
    inverseTadpoleShift : X → X
    shiftedQuadraticEnergy : X → ℝ
    completedEnergy : X → ℝ

    energyDecomposition :
      ∀ x →
      completedEnergy x ≡
        quadraticEnergy x +ℝ tadpole x

    shiftDefinition :
      ∀ x →
      shiftedQuadraticEnergy x ≡
        quadraticEnergy (inverseTadpoleShift x)

    completionIdentity :
      ∀ x →
      completedEnergy x ≡ shiftedQuadraticEnergy x

open GaussianCompletionModel public

gaussianTadpoleShiftIdentity :
  ∀ {X : Set}
  (model : GaussianCompletionModel X)
  (x : X) →
  quadraticEnergy model x +ℝ tadpole model x
  ≡ shiftedQuadraticEnergy model x
gaussianTadpoleShiftIdentity model x =
  trans
    (sym (energyDecomposition model x))
    (completionIdentity model x)

gaussianTadpoleShiftIdentity136 :
  ∀ (model : GaussianCompletionModel BlockFluctuation136)
  (x : BlockFluctuation136) →
  quadraticEnergy model x +ℝ tadpole model x
  ≡ shiftedQuadraticEnergy model x
gaussianTadpoleShiftIdentity136 =
  gaussianTadpoleShiftIdentity

------------------------------------------------------------------------
-- The actual analytic block theorem must instantiate this model with the
-- literal Wilson Hessian, its inverse, and the tree-background tadpole.
------------------------------------------------------------------------

record LiteralSU3GaussianCompletionInput : Set₁ where
  field
    model : GaussianCompletionModel BlockFluctuation136
    symmetricHessian : Set
    invertibleHessian : Set
    literalTreeBackground : Set
    gaussianCompletionOnLocalChart : Set

open LiteralSU3GaussianCompletionInput public

gaussianTadpoleShiftIdentityLevel : ProofLevel
gaussianTadpoleShiftIdentityLevel = machineChecked

literalSU3GaussianCompletionLevel : ProofLevel
literalSU3GaussianCompletionLevel = conditional

literalSU3GaussianCompletionAnalyticInstantiationLevel : ProofLevel
literalSU3GaussianCompletionAnalyticInstantiationLevel = conditional

clayYangMillsPromoted : Bool
clayYangMillsPromoted = false
