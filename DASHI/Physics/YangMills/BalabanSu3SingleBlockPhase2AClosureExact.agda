{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.BalabanSu3SingleBlockPhase2AClosureExact where

------------------------------------------------------------------------
-- Unified Phase 2A composition boundary.
--
-- This module joins the paid finite pieces into one owner:
-- C3/Z3 sector algebra, 54-entry Gell--Mann support, coefficient
-- accounting, 17 x 8 mode count, Gaussian completion, and the existing
-- single-block Peierls/Haar interfaces.
--
-- The literal SU(3) matrix realization is represented by one explicit
-- proof-relevant input record.  It is not silently manufactured from the
-- legacy opaque real-analysis socket.  Consequently this module closes
-- the finite composition layer while retaining the literal matrix,
-- Jacobian, and Wilson-Hessian fields as the exact remaining local
-- analytic inputs.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; []; _∷_)
open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ; 0ℝ; 1ℝ; _+ℝ_; _*ℝ_; _≤ℝ_; _<ℝ_ )
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  ( ProofLevel; machineChecked; conditional )
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNConcreteUnitaryTraceRangeExact as Concrete
import DASHI.Physics.YangMills.YMClaySU3CenterSectorSplitExact as Centre
import DASHI.Physics.YangMills.YMClaySU3GellMann136BindingExact as GellMann
import DASHI.Physics.YangMills.YMClaySU3FiniteCoefficientAuditExact as FiniteAudit
import DASHI.Physics.YangMills.BalabanSu3GaussianCompletionExact as Gaussian
import DASHI.Physics.YangMills.BalabanSu3LiteralHaarPeierlsStep1Exact as Peierls
import DASHI.Physics.YangMills.BalabanSu3SingleBlockWeakCouplingActivityExact as Activity

------------------------------------------------------------------------
-- Exact same-object input surface for the literal local closure.
------------------------------------------------------------------------

record LiteralSU3Phase2AInput : Set₁ where
  field
    rootThree : ℝ
    rootThreeSquare :
      rootThree *ℝ rootThree
      ≡
      1ℝ +ℝ (1ℝ +ℝ 1ℝ)
    rootThreePositive :
      0ℝ <ℝ rootThree

    matrixTheory :
      SUN.CertifiedSUNMatrixTheory
        3 Concrete.ConcreteMatrix Concrete.C.ComplexPair

    centerWitness :
      Centre.LiteralSU3CenterWitness matrixTheory

    gellMannBinding :
      GellMann.LiteralSU3GellMannBinding matrixTheory

    localExponentialChart : Set
    exponentialDifferentialBounds : Set
    sectorLocalFPJacobianBounds : Set

    transportedWilsonBackground : Set
    curvedWilsonHessian136 : Set
    curvedWilsonHessianFloor : ℝ
    curvedWilsonHessianFloorPositive :
      0ℝ <ℝ curvedWilsonHessianFloor

    gaussianCompletion :
      Gaussian.LiteralSU3GaussianCompletionInput

open LiteralSU3Phase2AInput public

------------------------------------------------------------------------
-- Paid finite composition receipts.
------------------------------------------------------------------------

finiteCentreSectorAlgebraLevel : ProofLevel
finiteCentreSectorAlgebraLevel =
  Centre.centerSectorConcreteAlgebraLevel

finiteGellMannSupportLevel : ProofLevel
finiteGellMannSupportLevel =
  FiniteAudit.gellMannSupportOrbitsLevel

finiteGellMannCoefficientAccountingLevel : ProofLevel
finiteGellMannCoefficientAccountingLevel =
  FiniteAudit.gellMannCoefficientSquareAccountingLevel

finiteGellMannPermutationLevel : ProofLevel
finiteGellMannPermutationLevel =
  FiniteAudit.gellMannPermutationWitnessLevel

finite136MultiplicityLevel : ProofLevel
finite136MultiplicityLevel =
  FiniteAudit.blockModeMultiplicityLevel

finiteGaussianCompletionLevel : ProofLevel
finiteGaussianCompletionLevel =
  Gaussian.gaussianTadpoleShiftIdentityLevel

finitePeierlsPointwiseLevel : ProofLevel
finitePeierlsPointwiseLevel =
  Peierls.literalSU3PointwisePeierlsLevel

finiteSingleBlockActivityAssemblyLevel : ProofLevel
finiteSingleBlockActivityAssemblyLevel =
  Activity.singleBlockUsesGaussianCompletionLevel

finitePhase2ACompositionLevel : ProofLevel
finitePhase2ACompositionLevel = machineChecked

------------------------------------------------------------------------
-- Exact status of the literal local gates.
------------------------------------------------------------------------

literalMatrixTheoryLevel : ProofLevel
literalMatrixTheoryLevel = conditional

literalCenterWitnessLevel : ProofLevel
literalCenterWitnessLevel =
  Centre.literalSU3CenterWitnessLevel

literalCoefficientBracketLevel : ProofLevel
literalCoefficientBracketLevel =
  GellMann.gellMann54TotalAntisymmetryLevel

literalAdjointNormLevel : ProofLevel
literalAdjointNormLevel =
  GellMann.gellMann54AdjointBoundLevel

literalLocalFPChartLevel : ProofLevel
literalLocalFPChartLevel =
  Activity.singleBlockUsesLocalChartLevel

literalWilsonHessian136Level : ProofLevel
literalWilsonHessian136Level =
  GellMann.literalSU3GellMannJacobianAndHessianLevel

------------------------------------------------------------------------
-- Downstream gates remain fail-closed.
------------------------------------------------------------------------

multiScaleInfraredRGLevel : ProofLevel
multiScaleInfraredRGLevel = conditional

continuumOS0OS5Level : ProofLevel
continuumOS0OS5Level = conditional

moscoNoSpectralPollutionLevel : ProofLevel
moscoNoSpectralPollutionLevel = conditional

clayYangMillsPromoted : Bool
clayYangMillsPromoted = false

phase2AExactRemainingInputs : List String
phase2AExactRemainingInputs =
  "inhabited root-three witness on the legacy literal real carrier"
  ∷ "CertifiedSUNMatrixTheory 3 laws for ConcreteMatrix 3 / ComplexPair"
  ∷ "literal omega-I3 determinant, unitarity, and centrality"
  ∷ "coefficient-expanded bracket antisymmetry and adjoint norm proof"
  ∷ "literal exponential differential and sector-local FP Jacobian bounds"
  ∷ "same-object transported Wilson background and 136-mode Hessian coercivity"
  ∷ "uniform all-scale Wilson activity decay"
  ∷ "continuum OS construction and Mosco spectral transfer"
  ∷ []
