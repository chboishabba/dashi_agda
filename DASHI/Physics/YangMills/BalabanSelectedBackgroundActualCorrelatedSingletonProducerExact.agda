module DASHI.Physics.YangMills.BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact where

------------------------------------------------------------------------
-- PRIMARY SOURCES
--
-- Tadeusz Bałaban,
-- "The Variational Problem and Background Fields in Renormalization Group
-- Method for Lattice Gauge Theories",
-- Communications in Mathematical Physics 102 (1985), 277--309.
-- DOI: 10.1007/BF01229381.
--
-- Tadeusz Bałaban,
-- "Propagators for Lattice Gauge Theories in a Background Field",
-- Communications in Mathematical Physics 99 (1985), 389--434.
--
-- Kenneth G. Wilson,
-- "Confinement of Quarks", Physical Review D 10 (1974), 2445--2459.
-- DOI: 10.1103/PhysRevD.10.2445.
--
-- DASHI CONTRIBUTION
--
-- Rename the remaining P3 seam by its actual mathematical content.  The
-- finite pair/deep estimates are already closed.  What the endpoint needs is a
-- family of literal selected single-plaquette witnesses at the SAME selected
-- background and tangent field.  Such a family is converted, without any
-- extra scalar receipt, through
--
--   literal plaquette family
--     -> correlated singleton selector
--     -> PhysicalWilsonSignedLocal
--     -> physical tangent Wilson Hessian >= 1/32 ||h||^2.
--
-- Thus the source-level leaf is exactly construction of
-- `LiteralSelectedPlaquetteFamily`; no caller can reopen the six-pair or deep
-- remainder budgets or substitute a second local Wilson object afterwards.
------------------------------------------------------------------------

open import DASHI.Physics.YangMills.CompactLieProofLevel
open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _*_; _/_)
import Data.Rational.Properties as ℚP
import Data.Rational.Tactic.RingSolver as ℚRing
open import Relation.Binary.PropositionalEquality using (subst; sym; trans)
import DASHI.Physics.YangMills.BalabanP33PhysicalBackgroundGaugeParameterizedYoungExact as Radius
import DASHI.Physics.YangMills.BalabanP33PhysicalBackgroundGaugeResidualExact as GaugeResidual
import DASHI.Physics.YangMills.BalabanP33PhysicalBackgroundGaugeSignedLowerExact as GaugeSigned
import DASHI.Physics.YangMills.BalabanP33PhysicalWilsonSignedGlobalExact as Wilson
import DASHI.Physics.YangMills.BalabanP33WilsonSharpDuhamelBudgetExact as Sharp
import DASHI.Physics.YangMills.BalabanSelectedBackgroundVariationSelectorExact as Selector
import DASHI.Physics.YangMills.BalabanSelectedSinglePlaquetteWitnessExact as Plaquette
import DASHI.Physics.YangMills.BalabanSelectedPhysicalTangentHessianExact as Tangent
import DASHI.Physics.YangMills.BalabanP33SelectedBackgroundFiniteCoercivityExact as Selected
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Coordinates
import DASHI.Physics.YangMills.BalabanP33LiteralGaugeConstraintSecondVariationExact as Jets
import DASHI.Physics.YangMills.BalabanP33Path4SignedRemainderCoercivityExact as P33
import DASHI.Physics.YangMills.BalabanP408WilsonSignedCurlReserveExact as SignedCurl
import DASHI.Physics.YangMills.BalabanP33UniformSelectedMinimizerJointProducerExact as UniformJoint

actualCorrelatedSingletonFamilyGivesPhysicalWilsonSignedLocal :
  ∀ {background bondField} →
  Radius.RelaxedInverseLinkRadius background →
  Plaquette.LiteralSelectedPlaquetteFamily background bondField →
  Wilson.PhysicalWilsonSignedLocal background bondField
actualCorrelatedSingletonFamilyGivesPhysicalWilsonSignedLocal radius family =
  Selector.selectorAndRadiusGivePhysicalWLocal
    radius
    (Plaquette.literalSelectedPlaquetteFamilyToPhysicalSelector family)

selectedActualCorrelatedSingletonPhysicalWilsonOneThirtySecond :
  ∀ {Perturbation ConstraintIndex}
    (model : Selected.SelectedBackgroundPerturbationModel
      Perturbation ConstraintIndex)
    h →
  Radius.RelaxedInverseLinkRadius (Selected.backgroundOf model h) →
  Plaquette.LiteralSelectedPlaquetteFamily
    (Selected.backgroundOf model h)
    (Selected.physicalFieldOf model h) →
  Tangent.SelectedPhysicalConstraintTangent model h →
  P33.p33PhysicalFloor
      * Coordinates.physicalSU2BondNormSq (Selected.physicalFieldOf model h)
  ≤ Jets.wilsonSecondVariation
      (Selected.selectedLiteralSecondVariation model h)
selectedActualCorrelatedSingletonPhysicalWilsonOneThirtySecond
    model h radius family tangent =
  Tangent.selectedPhysicalWilsonHessianOneThirtySecond
    model h radius
    (actualCorrelatedSingletonFamilyGivesPhysicalWilsonSignedLocal radius family)
    tangent

-- Direct source-owner composition.  The shared-minimizer compiler supplies
-- the literal family at one selected background/tangent; this theorem feeds
-- it straight into the existing physical signed-local consumer.
uniformJointFamilyGivesPhysicalWilsonSignedLocal :
  ∀ {Configuration backgroundAt bondFieldAt}
    (dataSet :
      UniformJoint.UniformLiteralJointPlaquetteFamilyProducer
        Configuration backgroundAt bondFieldAt) →
  Radius.RelaxedInverseLinkRadius
    (backgroundAt (UniformJoint.selectedConfiguration dataSet)) →
  Wilson.PhysicalWilsonSignedLocal
    (backgroundAt (UniformJoint.selectedConfiguration dataSet))
    (bondFieldAt (UniformJoint.selectedConfiguration dataSet))
uniformJointFamilyGivesPhysicalWilsonSignedLocal dataSet radius =
  actualCorrelatedSingletonFamilyGivesPhysicalWilsonSignedLocal
    radius
    (UniformJoint.uniformLiteralJointFamilyAtSharedMinimizer dataSet)

------------------------------------------------------------------------
-- Direct physical reserve constructor for the selected same tangent.
------------------------------------------------------------------------
--
-- The selected tangent's gauge-first-zero witness is stronger than a generic
-- residual exactness receipt: its residual first norm is literally zero.
-- The residual-to-energy identity therefore supplies the zero gauge-energy
-- premise required by the existing signed curl reserve theorem.  This keeps
-- the background, field, radius, local Wilson witness, and P.33 tangent in
-- one object; no scalar floor is imported from a different carrier.

selectedPhysicalConstraintTangentGaugeEnergyZero :
  ∀ {Perturbation ConstraintIndex}
    (model : Selected.SelectedBackgroundPerturbationModel
      Perturbation ConstraintIndex)
    h →
  Tangent.SelectedPhysicalConstraintTangent model h →
  GaugeSigned.backgroundGaugeEnergy
      (Selected.backgroundOf model h)
      (Selected.physicalFieldOf model h)
    ≡ 0ℚ
selectedPhysicalConstraintTangentGaugeEnergyZero model h tangent =
  trans
    (sym
      (GaugeResidual.backgroundGaugeResidualFirstNormIsEnergy
        (Selected.backgroundOf model h)
        (Selected.physicalFieldOf model h)))
    (Tangent.residualFirstNormSquaredZero
      (GaugeResidual.backgroundGaugeResidual
        (Selected.backgroundOf model h)
        (Selected.physicalFieldOf model h))
      (Tangent.gaugeFirstZero tangent))

selectedPhysicalConstraintTangentSignedCurlReserveInput :
  ∀ {Perturbation ConstraintIndex}
    (model : Selected.SelectedBackgroundPerturbationModel
      Perturbation ConstraintIndex)
    h →
  Radius.RelaxedInverseLinkRadius (Selected.backgroundOf model h) →
  Plaquette.LiteralSelectedPlaquetteFamily
    (Selected.backgroundOf model h)
    (Selected.physicalFieldOf model h) →
  Tangent.SelectedPhysicalConstraintTangent model h →
  SignedCurl.PhysicalWilsonSignedCurlReserveInput
selectedPhysicalConstraintTangentSignedCurlReserveInput
    model h radius family tangent =
  let
    background = Selected.backgroundOf model h
    fieldValue = Selected.physicalFieldOf model h
    normSq = Coordinates.physicalSU2BondNormSq fieldValue
    gaugeEnergyZero =
      selectedPhysicalConstraintTangentGaugeEnergyZero model h tangent
    local = actualCorrelatedSingletonFamilyGivesPhysicalWilsonSignedLocal
      radius family

    defectLower :
      - (Sharp.sharpSixteenAtomBudget * normSq)
      ≤ Wilson.physicalWilsonDefect background fieldValue
    budgetCoefficient :
      (+ 13 / 24) * GaugeSigned.rho * normSq
      ≡ Sharp.sharpSixteenAtomBudget * normSq
    budgetCoefficient = ℚRing.solve []

    defectLower =
      subst
        (λ coefficient →
          - (coefficient * normSq)
          ≤ Wilson.physicalWilsonDefect background fieldValue)
        budgetCoefficient
        (Wilson.physicalWilsonSignedGlobalThirteenTwentyFourths
          background fieldValue local)

    marginPositive :
      0ℚ ≤ (+ 7 / 128) - Sharp.sharpSixteenAtomBudget
    marginPositive = ℚRing.solve []
  in record
    { SignedCurl.PhysicalWilsonSignedCurlReserveInput.background = background
    ; SignedCurl.PhysicalWilsonSignedCurlReserveInput.fieldValue = fieldValue
    ; SignedCurl.PhysicalWilsonSignedCurlReserveInput.normSq = normSq
    ; SignedCurl.PhysicalWilsonSignedCurlReserveInput.curlFloor = + 7 / 128
    ; SignedCurl.PhysicalWilsonSignedCurlReserveInput.defectBudget =
        Sharp.sharpSixteenAtomBudget
    ; SignedCurl.PhysicalWilsonSignedCurlReserveInput.normSqIsPhysical = refl
    ; SignedCurl.PhysicalWilsonSignedCurlReserveInput.flatCurlLower =
        SignedCurl.physicalFlatCurlFloorFromGaugeKernel
          background fieldValue radius
          (Selected.meanZero model h)
          gaugeEnergyZero
    ; SignedCurl.PhysicalWilsonSignedCurlReserveInput.signedDefectLower =
        defectLower
    ; SignedCurl.PhysicalWilsonSignedCurlReserveInput.curlMinusDefectPositive =
        marginPositive
    }

selectedPhysicalConstraintTangentSignedCurlReserveToP33 :
  ∀ {Perturbation ConstraintIndex}
    (model : Selected.SelectedBackgroundPerturbationModel
      Perturbation ConstraintIndex)
    h →
  Radius.RelaxedInverseLinkRadius (Selected.backgroundOf model h) →
  Plaquette.LiteralSelectedPlaquetteFamily
    (Selected.backgroundOf model h)
    (Selected.physicalFieldOf model h) →
  Tangent.SelectedPhysicalConstraintTangent model h →
  P33.p33PhysicalFloor
    * Coordinates.physicalSU2BondNormSq (Selected.physicalFieldOf model h)
  ≤ Wilson.physicalWilsonSecondVariation
      (Selected.backgroundOf model h)
      (Selected.physicalFieldOf model h)
selectedPhysicalConstraintTangentSignedCurlReserveToP33
    model h radius family tangent =
  SignedCurl.physicalWilsonGaugeKernelReserveImpliesP33
    (Selected.backgroundOf model h)
    (Selected.physicalFieldOf model h)
    radius
    (Selected.meanZero model h)
    (selectedPhysicalConstraintTangentGaugeEnergyZero model h tangent)
    (actualCorrelatedSingletonFamilyGivesPhysicalWilsonSignedLocal
      radius family)

selectedActualCorrelatedSingletonToWLocalLevel : ProofLevel
selectedActualCorrelatedSingletonToWLocalLevel = machineChecked

selectedActualCorrelatedSingletonPhysicalWilsonHessianLevel : ProofLevel
selectedActualCorrelatedSingletonPhysicalWilsonHessianLevel = machineChecked

-- The remaining source leaf is now deliberately singular: construct the
-- literal selected plaquette family at the selected minimizer.  All downstream
-- Wilson coefficients and tangent collapse are already owned by this module.
selectedActualCorrelatedSingletonFamilyProducerLevel : ProofLevel
selectedActualCorrelatedSingletonFamilyProducerLevel = conditional

selectedPhysicalConstraintTangentSignedCurlReserveLevel : ProofLevel
selectedPhysicalConstraintTangentSignedCurlReserveLevel = machineChecked
