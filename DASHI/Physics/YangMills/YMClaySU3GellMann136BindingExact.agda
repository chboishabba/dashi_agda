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
open import Data.List.Base using (List; []; _∷_; length)
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ)
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  ( ProofLevel; machineChecked; conditional )
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySU3CenterSectorSplitExact as Centre
import DASHI.Physics.YangMills.BalabanSu3GaussianCompletionExact as Gaussian
import DASHI.Physics.YangMills.YMClaySU3FiniteCoefficientAuditExact as FiniteAudit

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


------------------------------------------------------------------------
-- Explicit finite Gell--Mann support table.
--
-- Standard nonzero supports:
-- f123 = 1; f147=f246=f257=f345 = 1/2;
-- f156=f367 = -1/2; f458=f678 = sqrt(3)/2.
------------------------------------------------------------------------

data SU3StructureConstantSign : Set where
  positive negative : SU3StructureConstantSign

data SU3StructureConstantWeight : Set where
  unitWeight halfWeight rootThreeHalfWeight : SU3StructureConstantWeight

record SU3StructureConstantEntry : Set where
  constructor su3-structure-entry
  field
    entrySign : SU3StructureConstantSign
    entryWeight : SU3StructureConstantWeight
    entryI entryJ entryK : Fin 8

open SU3StructureConstantEntry public

axis1 axis2 axis3 axis4 axis5 axis6 axis7 axis8 : Fin 8
axis1 = Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))
axis2 = Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))
axis3 = Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))
axis4 = Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))
axis5 = Fin.suc (Fin.suc (Fin.suc Fin.zero))
axis6 = Fin.suc (Fin.suc Fin.zero)
axis7 = Fin.suc Fin.zero
axis8 = Fin.zero

gellMann54EntryTable : List SU3StructureConstantEntry
gellMann54EntryTable =
  su3-structure-entry positive unitWeight axis1 axis2 axis3 ∷
  su3-structure-entry negative unitWeight axis1 axis3 axis2 ∷
  su3-structure-entry negative unitWeight axis2 axis1 axis3 ∷
  su3-structure-entry positive unitWeight axis2 axis3 axis1 ∷
  su3-structure-entry positive unitWeight axis3 axis1 axis2 ∷
  su3-structure-entry negative unitWeight axis3 axis2 axis1 ∷
  su3-structure-entry positive halfWeight axis1 axis4 axis7 ∷
  su3-structure-entry negative halfWeight axis1 axis7 axis4 ∷
  su3-structure-entry negative halfWeight axis4 axis1 axis7 ∷
  su3-structure-entry positive halfWeight axis4 axis7 axis1 ∷
  su3-structure-entry positive halfWeight axis7 axis1 axis4 ∷
  su3-structure-entry negative halfWeight axis7 axis4 axis1 ∷
  su3-structure-entry positive halfWeight axis2 axis4 axis6 ∷
  su3-structure-entry negative halfWeight axis2 axis6 axis4 ∷
  su3-structure-entry negative halfWeight axis4 axis2 axis6 ∷
  su3-structure-entry positive halfWeight axis4 axis6 axis2 ∷
  su3-structure-entry positive halfWeight axis6 axis2 axis4 ∷
  su3-structure-entry negative halfWeight axis6 axis4 axis2 ∷
  su3-structure-entry positive halfWeight axis2 axis5 axis7 ∷
  su3-structure-entry negative halfWeight axis2 axis7 axis5 ∷
  su3-structure-entry negative halfWeight axis5 axis2 axis7 ∷
  su3-structure-entry positive halfWeight axis5 axis7 axis2 ∷
  su3-structure-entry positive halfWeight axis7 axis2 axis5 ∷
  su3-structure-entry negative halfWeight axis7 axis5 axis2 ∷
  su3-structure-entry positive halfWeight axis3 axis4 axis5 ∷
  su3-structure-entry negative halfWeight axis3 axis5 axis4 ∷
  su3-structure-entry negative halfWeight axis4 axis3 axis5 ∷
  su3-structure-entry positive halfWeight axis4 axis5 axis3 ∷
  su3-structure-entry positive halfWeight axis5 axis3 axis4 ∷
  su3-structure-entry negative halfWeight axis5 axis4 axis3 ∷
  su3-structure-entry negative halfWeight axis1 axis5 axis6 ∷
  su3-structure-entry positive halfWeight axis1 axis6 axis5 ∷
  su3-structure-entry positive halfWeight axis5 axis1 axis6 ∷
  su3-structure-entry negative halfWeight axis5 axis6 axis1 ∷
  su3-structure-entry negative halfWeight axis6 axis1 axis5 ∷
  su3-structure-entry positive halfWeight axis6 axis5 axis1 ∷
  su3-structure-entry negative halfWeight axis3 axis6 axis7 ∷
  su3-structure-entry positive halfWeight axis3 axis7 axis6 ∷
  su3-structure-entry positive halfWeight axis6 axis3 axis7 ∷
  su3-structure-entry negative halfWeight axis6 axis7 axis3 ∷
  su3-structure-entry negative halfWeight axis7 axis3 axis6 ∷
  su3-structure-entry positive halfWeight axis7 axis6 axis3 ∷
  su3-structure-entry positive rootThreeHalfWeight axis4 axis5 axis8 ∷
  su3-structure-entry negative rootThreeHalfWeight axis4 axis8 axis5 ∷
  su3-structure-entry negative rootThreeHalfWeight axis5 axis4 axis8 ∷
  su3-structure-entry positive rootThreeHalfWeight axis5 axis8 axis4 ∷
  su3-structure-entry positive rootThreeHalfWeight axis8 axis4 axis5 ∷
  su3-structure-entry negative rootThreeHalfWeight axis8 axis5 axis4 ∷
  su3-structure-entry positive rootThreeHalfWeight axis6 axis7 axis8 ∷
  su3-structure-entry negative rootThreeHalfWeight axis6 axis8 axis7 ∷
  su3-structure-entry negative rootThreeHalfWeight axis7 axis6 axis8 ∷
  su3-structure-entry positive rootThreeHalfWeight axis7 axis8 axis6 ∷
  su3-structure-entry positive rootThreeHalfWeight axis8 axis6 axis7 ∷
  su3-structure-entry negative rootThreeHalfWeight axis8 axis7 axis6 ∷
  []

gellMann54EntryCount : length gellMann54EntryTable ≡ 54
gellMann54EntryCount = refl

gellMann54EntryTableLevel : ProofLevel
gellMann54EntryTableLevel = machineChecked

gellMann54TotalAntisymmetryLevel : ProofLevel
gellMann54TotalAntisymmetryLevel = conditional

gellMann54AdjointBoundLevel : ProofLevel
gellMann54AdjointBoundLevel = conditional



------------------------------------------------------------------------
-- Reused finite SU(3) / 369 coefficient audit.
------------------------------------------------------------------------

gellMannFiniteOrbitLevel : ProofLevel
gellMannFiniteOrbitLevel = FiniteAudit.gellMannSupportOrbitsLevel

gellMannFiniteCoefficientAccountingLevel : ProofLevel
gellMannFiniteCoefficientAccountingLevel =
  FiniteAudit.gellMannCoefficientSquareAccountingLevel

gellMannFinitePermutationLevel : ProofLevel
gellMannFinitePermutationLevel = FiniteAudit.gellMannPermutationWitnessLevel

gellMannFinite136MultiplicityLevel : ProofLevel
gellMannFinite136MultiplicityLevel = FiniteAudit.blockModeMultiplicityLevel
