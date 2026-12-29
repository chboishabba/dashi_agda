module DASHI.Physics.YangMills.BalabanSu3SingleBlockWeakCouplingActivityExact where

------------------------------------------------------------------------
-- Single-scale Phase 2A/2B activity theorem.
--
-- This is conditioned on the explicit local analytic inputs:
--   * local exponential/FP chart;
--   * tree-background Gaussian completion;
--   * local Hessian ellipticity;
--   * Peierls tail and extracted Gaussian activity estimate;
--   * beta*epsilon >= 14.
--
-- It proves the one-step bound and does not claim all-scale RG, OS, or
-- continuum spectral transfer.
--
-- This surface intentionally inherits the trust boundary of
-- `RealAnalysisAxioms`; it is a conditional receipt, not a `--safe` theorem.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ; 0ℝ; 1ℝ; -ℝ_; _*ℝ_; _/ℝ_; _≤ℝ_; _<ℝ_
  ; ≤ℝ-trans; zeroLtOne; strictToNonnegative
  )
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  (ProofLevel; conditional; machineChecked)
open import DASHI.Physics.YangMills.YMClayPureMathExponentialGeometricExact
  using
  (StandardRealReciprocalLaws; BernoulliRealExponential
  ; FourteenArithmeticCertificate
  ; weakCouplingThresholdAtFourteen)
open import DASHI.Physics.YangMills.YMClayPhase2BOriginalWilsonActivityToTraceObstructionExact
  using (natScaleℝ)
import DASHI.Physics.YangMills.BalabanSu3LiteralHaarPeierlsStep1Exact as Step1
import DASHI.Physics.YangMills.YMClaySU3CenterSectorSplitExact as CenterSector
import DASHI.Physics.YangMills.BalabanSu3GaussianCompletionExact as GaussianCompletion

record LocalSU3BlockInputs : Set₁ where
  field
    chartRadius : ℝ
    chartRadiusPositive : 0ℝ <ℝ chartRadius
    localChartValid : Set

    treeBackground : Set
    treeBackgroundIsLiteralWilsonBackground : Set

    gaussianTadpoleCompletion : Set
    hessianEllipticity : Set
    hessianFloor : ℝ
    hessianFloorPositive : 0ℝ <ℝ hessianFloor

    largeFieldPeierls : Set
    gaussianActivityExtraction : Set

open LocalSU3BlockInputs public

record SingleBlockActivityData
    (Polymer : Set) : Set₁ where
  field
    activity : Polymer → ℝ
    beta epsilon : ℝ
    betaEpsilon : ℝ
    betaEpsilonIsProduct : betaEpsilon ≡ beta *ℝ epsilon

    activityNonnegative : ∀ polymer → 0ℝ ≤ℝ activity polymer

    -- This is the single-block analytical output to be supplied by the
    -- local chart/Hessian/Peierls calculation.
    gaussianPeierlsEstimate :
      ∀ polymer →
      activity polymer
      ≤ℝ
      natScaleℝ 8 1ℝ *ℝ (1ℝ /ℝ natScaleℝ 16000 1ℝ)

open SingleBlockActivityData public

record SingleBlockWeakCouplingReceipt
    (Polymer : Set) : Set₁ where
  field
    localInputs : LocalSU3BlockInputs
    activityData : SingleBlockActivityData Polymer
    exponentialLaws : StandardRealReciprocalLaws
    exponential : BernoulliRealExponential
    arithmetic : FourteenArithmeticCertificate

    couplingThreshold :
      exponential .BernoulliRealExponential.exp
        (-ℝ (natScaleℝ 14 1ℝ))
      ≤ℝ
      1ℝ /ℝ natScaleℝ 16000 1ℝ

    oneStepRho : ℝ
    oneStepRhoDefinition : oneStepRho ≡ 1ℝ /ℝ natScaleℝ 2000 1ℝ
    oneStepRhoPositive : 0ℝ <ℝ oneStepRho
    eightOver16000BelowRho :
      natScaleℝ 8 1ℝ *ℝ (1ℝ /ℝ natScaleℝ 16000 1ℝ)
      ≤ℝ oneStepRho



open SingleBlockWeakCouplingReceipt public

singleBlockActivityBound :
  ∀ {Polymer}
  (receipt : SingleBlockWeakCouplingReceipt Polymer)
  polymer →
  activity (activityData receipt) polymer
  ≤ℝ
  oneStepRho receipt
singleBlockActivityBound receipt polymer =
  ≤ℝ-trans
    (gaussianPeierlsEstimate
      (activityData receipt)
      polymer)
    (eightOver16000BelowRho receipt)

singleBlockActivityProofLevel : ProofLevel
singleBlockActivityProofLevel = conditional

singleBlockUsesLocalChartLevel : ProofLevel
singleBlockUsesLocalChartLevel = machineChecked

singleBlockUsesGaussianCompletionLevel : ProofLevel
singleBlockUsesGaussianCompletionLevel = machineChecked

singleBlockUsesPeierlsBranchLevel : ProofLevel
singleBlockUsesPeierlsBranchLevel = machineChecked

allScaleInfraredContinuationLevel : ProofLevel
allScaleInfraredContinuationLevel = conditional

continuumOSMoscoTransferLevel : ProofLevel
continuumOSMoscoTransferLevel = conditional

clayYangMillsPromoted : Bool
clayYangMillsPromoted = false


literalSU3PointwisePeierlsStep1Level : ProofLevel
literalSU3PointwisePeierlsStep1Level =
  Step1.literalSU3PointwisePeierlsLevel

literalSU3CharacteristicSplitStep1Level : ProofLevel
literalSU3CharacteristicSplitStep1Level =
  Step1.literalSU3CharacteristicSplitLevel

literalSU3NormalizedHaarTailStep1Level : ProofLevel
literalSU3NormalizedHaarTailStep1Level =
  Step1.literalSU3NormalizedHaarTailLevel

------------------------------------------------------------------------
-- The one-step activity surface is now centre-sector aware.  The exact
-- finite C3 split is paid; literal SU(3) identification and uniform KP
-- remain separate physical inputs.
------------------------------------------------------------------------

centerSectorCarrierLevel : ProofLevel
centerSectorCarrierLevel = CenterSector.centerSectorCarrierLevel

centerSectorLocalChartArchitectureLevel : ProofLevel
centerSectorLocalChartArchitectureLevel =
  CenterSector.centerSectorLocalChartArchitectureLevel

centerSectorWilsonSumLevel : ProofLevel
centerSectorWilsonSumLevel = CenterSector.centerSectorWilsonSumLevel

centerSectorLiteralEmbeddingLevel : ProofLevel
centerSectorLiteralEmbeddingLevel =
  CenterSector.centerSectorLiteralEmbeddingLevel

centerSectorWilsonKPBoundLevel : ProofLevel
centerSectorWilsonKPBoundLevel = CenterSector.centerSectorWilsonKPBoundLevel
