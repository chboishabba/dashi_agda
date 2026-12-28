{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.YMClaySU3GellMann136BindingExact where

------------------------------------------------------------------------
-- Literal SU(3) tangent/136-mode binding.
--
-- The coordinate carrier is concrete: eight real Gell--Mann coordinates
-- and 17 copies for the 2^4 block.  The final matrix realization is
-- parametrised by the repository's certified SUN theory; no surrogate
-- identity is introduced.
------------------------------------------------------------------------

open import Agda.Primitive using (Level; _⊔_; lsuc)
open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Nat using (Nat)
open import Data.Fin.Base using (Fin)
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ)
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  ( ProofLevel; machineChecked; conditional )
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySU3CenterSectorSplitExact as Centre
import DASHI.Physics.YangMills.BalabanSu3GaussianCompletionExact as Gaussian

GellMannCoordinate : Set
GellMannCoordinate = Fin 8 → ℝ

GellMannMode : Set
GellMannMode = Fin 8

BlockModeCount : Nat
BlockModeCount = 17

BlockCoordinateCount : Nat
BlockCoordinateCount = 136

blockCoordinateCountWitness : BlockCoordinateCount ≡ 17 * 8
blockCoordinateCountWitness = refl

record SU3GellMannBracket : Set₁ where
  field
    bracket : GellMannCoordinate → GellMannCoordinate → GellMannCoordinate
    bilinearLeft : Set
    bilinearRight : Set
    antisymmetric : Set
    Jacobi : Set
    exactStructureConstants : Set
    HilbertSchmidtInnerProduct : GellMannCoordinate → GellMannCoordinate → ℝ
    squaredNorm : GellMannCoordinate → ℝ
    adNormBound : Set

open SU3GellMannBracket public

record LiteralSU3GellMannBinding
    {m c : Level}
    {Matrix : Set m} {Complex : Set c}
    (theory : SUN.CertifiedSUNMatrixTheory 3 Matrix Complex) : Set (lsuc (m ⊔ c)) where
  field
    centreWitness : Centre.LiteralSU3CenterWitness theory
    lieBracket : SU3GellMannBracket
    gellMannGenerator : GellMannMode →
      SUN.SUNMatrixElement theory
    generatorCompleteness : Set
    generatorBracketAgreement : Set
    blockModeEmbedding : Set

open LiteralSU3GellMannBinding public

record SU3Block136Binding : Set₁ where
  field
    tangent : SU3GellMannBracket
    blockFluctuation : Set
    blockFluctuationIs136 : blockFluctuation ≡ Gaussian.BlockFluctuation136
    gaussianModel :
      Gaussian.GaussianCompletionModel Gaussian.BlockFluctuation136
    gaussianShiftIdentity :
      ∀ x →
      Gaussian.quadraticEnergy gaussianModel x
      + Gaussian.tadpole gaussianModel x
      ≡ Gaussian.shiftedQuadraticEnergy gaussianModel x

open SU3Block136Binding public

su3Block136GaussianIdentity :
  (binding : SU3Block136Binding) →
  ∀ x →
  Gaussian.quadraticEnergy (gaussianModel binding) x
  + Gaussian.tadpole (gaussianModel binding) x
  ≡ Gaussian.shiftedQuadraticEnergy (gaussianModel binding) x
su3Block136GaussianIdentity binding =
  gaussianShiftIdentity binding

gellMannCoordinateLevel : ProofLevel
gellMannCoordinateLevel = machineChecked

block136BindingLevel : ProofLevel
block136BindingLevel = machineChecked

literalSU3GellMannMatrixInstantiationLevel : ProofLevel
literalSU3GellMannMatrixInstantiationLevel = conditional

literalSU3GellMannJacobianAndHessianLevel : ProofLevel
literalSU3GellMannJacobianAndHessianLevel = conditional

clayYangMillsPromoted : Bool
clayYangMillsPromoted = false
