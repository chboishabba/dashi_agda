{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408WilsonTerminalHessianBidiExact where

------------------------------------------------------------------------
-- P.408 -> P.33 TERMINAL HESSIAN BIDI JUNCTION
--
-- Primary sources:
--
-- * K. G. Wilson, "Confinement of Quarks", Physical Review D 10 (1974),
--   2445--2459. DOI: 10.1103/PhysRevD.10.2445.
-- * T. Bałaban, "Propagators for Lattice Gauge Theories in a Background
--   Field", Communications in Mathematical Physics 99 (1985), 389--434.
--   DOI: 10.1007/BF01240355.
--
-- DASHI contribution:
--
-- This module starts the terminal-consumer BIDI at the first real consumer
-- after the P.408 transfer square: the literal P.33 Hessian.  The middle is
-- the same physical Wilson energy.  The forward edge is accepted by the
-- transfer Gram; the backward edge is accepted by the literal Hessian
-- consumer.  The field equalities are explicit, so this module cannot join a
-- P.408 witness to an unrelated terminal jet by scalar-name coincidence.
--
-- This is a junction, not the Clay theorem.  It does not manufacture the
-- selected physical perturbation, the uniform RG step, the continuum OS
-- limit, or the Hamiltonian mass gap.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; _≤_; _*)
open import Relation.Binary.PropositionalEquality using (cong; subst; sym; trans)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanP33Path4SignedRemainderCoercivityExact as P33
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Coordinates
import DASHI.Physics.YangMills.BalabanP33LiteralGaugeConstraintSecondVariationExact as Jets
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2MatrixCoercivityExact as WilsonMatrix
import DASHI.Physics.YangMills.BalabanP33PhysicalRationalWilsonPlaquetteJetExact as Physical
import DASHI.Physics.YangMills.BalabanP33PhysicalFlatGaugeDivergenceIdentificationExact as FlatGauge
import DASHI.Physics.YangMills.BalabanP33PhysicalBackgroundGaugeParameterizedYoungExact as Relaxed
import DASHI.Physics.YangMills.BalabanP33PhysicalWilsonSignedGlobalExact as WilsonGlobal
import DASHI.Physics.YangMills.BalabanP33SelectedBackgroundFiniteCoercivityExact as Selected
import DASHI.Physics.YangMills.BalabanSelectedPhysicalTangentHessianExact as SelectedTangent
import DASHI.Physics.YangMills.BalabanP408WilsonFeatureGramIdentificationExact as P408

------------------------------------------------------------------------
-- Terminal transfer-square interface.
------------------------------------------------------------------------

record P408TerminalTransferSquare (Multiplier : Set) : Set₁ where
  field
    calibration : P408.WilsonFeatureGramCalibration Multiplier
    transferFeatureCost : ℚ
    transferFeatureCostIsP408Gram :
      transferFeatureCost ≡ P408.featureGramCost calibration

open P408TerminalTransferSquare public

terminalSquareFromCurl :
  ∀ {Multiplier : Set} →
  P408.PhysicalWilsonTransferCurlSquare Multiplier →
  P408TerminalTransferSquare Multiplier
terminalSquareFromCurl square = record
  { calibration = P408.calibration square
  ; transferFeatureCost = P408.transferFeatureCost square
  ; transferFeatureCostIsP408Gram =
      P408.transferFeatureCostIsP408Gram square
  }

terminalSquareFromBackground :
  ∀ {Multiplier : Set} →
  P408.PhysicalWilsonBackgroundTransferSquare Multiplier →
  P408TerminalTransferSquare Multiplier
terminalSquareFromBackground square = record
  { calibration = P408.calibration square
  ; transferFeatureCost = P408.transferFeatureCost square
  ; transferFeatureCostIsP408Gram =
      P408.transferFeatureCostIsP408Gram square
  }

------------------------------------------------------------------------
-- The shared middle and its two terminal edges.
------------------------------------------------------------------------

record P408TerminalHessianBidi
    (Multiplier Plaquette GaugeIndex ConstraintIndex : Set) : Set₁ where
  field
    physical : P408.PhysicalWilsonFeatureGramCalibration Multiplier
    square : P408TerminalTransferSquare Multiplier

    -- The square and the physical Hessian are the same calibrated witness.
    squareCalibrationIsPhysical :
      calibration square ≡ P408.finiteCalibration physical

    literalVariation :
      Jets.LiteralPhysicalSecondVariation
        Plaquette GaugeIndex ConstraintIndex
    literalField : Coordinates.PhysicalSU2BondField4

    -- The literal terminal jet is required to use the same field, not merely
    -- a field with the same norm.
    literalFieldIsPhysical :
      literalField ≡ P408.physicalField physical

    -- The terminal floor is witness-local.  This is intentionally weaker
    -- than a full-carrier matrix coercivity field and is the correct shape
    -- for a selected constrained tangent.
    physicalP33FloorAtWitness :
      P33.p33PhysicalFloor
        * Coordinates.physicalSU2BondNormSq
            (P408.physicalField physical)
      ≤ WilsonMatrix.physicalEnergy
          (P408.physicalHessian physical)
          (P408.physicalField physical)

    -- This is the terminal-consumer identification.  It is the only scalar
    -- equality used below, and it is indexed by the same physical witness.
    physicalEnergyIsLiteralHessian :
      WilsonMatrix.physicalEnergy
        (P408.physicalHessian physical)
        (P408.physicalField physical)
      ≡ Jets.literalTotalSecondVariation literalVariation

open P408TerminalHessianBidi public

-- The cost received from P.408 is exactly the shared physical Hessian energy
-- and therefore exactly the literal terminal Hessian value.
terminalHessianMiddleIdentity :
  ∀ {Multiplier Plaquette GaugeIndex ConstraintIndex : Set}
    (data : P408TerminalHessianBidi
      Multiplier Plaquette GaugeIndex ConstraintIndex) →
  transferFeatureCost (square data)
    ≡ Jets.literalTotalSecondVariation (literalVariation data)
terminalHessianMiddleIdentity data =
  trans
    (transferFeatureCostIsP408Gram (square data))
    (trans
      (cong P408.featureGramCost
        (squareCalibrationIsPhysical data))
      (trans
        (P408.featureGramCostIsWilsonHessianEnergy (physical data))
        (physicalEnergyIsLiteralHessian data)))

-- Forward edge: the physical P.33 floor reaches the shared P.408 transfer
-- cost on the same calibrated field.
terminalHessianForwardEdge :
  ∀ {Multiplier Plaquette GaugeIndex ConstraintIndex : Set}
    (data : P408TerminalHessianBidi
      Multiplier Plaquette GaugeIndex ConstraintIndex) →
  P33.p33PhysicalFloor
    * Coordinates.physicalSU2BondNormSq
        (P408.physicalField (physical data))
  ≤ transferFeatureCost (square data)
terminalHessianForwardEdge data =
  subst
    (λ value →
      P33.p33PhysicalFloor
        * Coordinates.physicalSU2BondNormSq
            (P408.physicalField (physical data))
      ≤ value)
      (sym (transferFeatureCostIsP408Gram (square data)))
    (subst
      (λ value →
        P33.p33PhysicalFloor
          * Coordinates.physicalSU2BondNormSq
              (P408.physicalField (physical data))
        ≤ value)
      (cong P408.featureGramCost
        (squareCalibrationIsPhysical data))
    (P408.physicalFeatureGramCostHasP33FloorAtWitness
      (physical data)
      (physicalP33FloorAtWitness data)))

-- Backward edge: the literal P.33 terminal consumer accepts the same middle.
terminalHessianBackwardEdge :
  ∀ {Multiplier Plaquette GaugeIndex ConstraintIndex : Set}
    (data : P408TerminalHessianBidi
      Multiplier Plaquette GaugeIndex ConstraintIndex) →
  P33.p33PhysicalFloor
    * Coordinates.physicalSU2BondNormSq (literalField data)
  ≤ Jets.literalTotalSecondVariation (literalVariation data)
terminalHessianBackwardEdge data =
  subst
    (λ value →
      P33.p33PhysicalFloor
        * Coordinates.physicalSU2BondNormSq (literalField data)
      ≤ value)
    (physicalEnergyIsLiteralHessian data)
    (subst
      (λ value →
        P33.p33PhysicalFloor
          * Coordinates.physicalSU2BondNormSq (literalField data)
        ≤ value)
      (sym (literalFieldIsPhysical data))
      (physicalP33FloorAtWitness data))

-- The actual BIDI weld: both terminal edges meet at one scalar middle.
terminalHessianBidiWeld :
  ∀ {Multiplier Plaquette GaugeIndex ConstraintIndex : Set}
    (data : P408TerminalHessianBidi
      Multiplier Plaquette GaugeIndex ConstraintIndex) →
  transferFeatureCost (square data)
    ≡ Jets.literalTotalSecondVariation (literalVariation data)
terminalHessianBidiWeld = terminalHessianMiddleIdentity

------------------------------------------------------------------------
-- Selected-background adapter.
------------------------------------------------------------------------
--
-- The selected-background route already owns the literal second variation of
-- one physical perturbation.  Reuse it directly here.  This constructor
-- removes the possibility of silently choosing a second literal jet, while
-- retaining the one genuine source-side premise: the calibrated physical
-- Hessian energy must equal that selected literal Hessian on the same h.

record SelectedP408TerminalHessianInput
    (Perturbation ConstraintIndex Multiplier : Set) : Set₁ where
  field
    selectedModel :
      Selected.SelectedBackgroundPerturbationModel
        Perturbation ConstraintIndex
    selectedPerturbation : Perturbation
    physical : P408.PhysicalWilsonFeatureGramCalibration Multiplier
    square : P408TerminalTransferSquare Multiplier

    squareCalibrationIsPhysical :
      calibration square ≡ P408.finiteCalibration physical

    physicalFieldMatchesSelected :
      P408.physicalField physical
      ≡ Selected.physicalFieldOf selectedModel selectedPerturbation

    physicalEnergyIsSelectedLiteralHessian :
      WilsonMatrix.physicalEnergy
        (P408.physicalHessian physical)
        (P408.physicalField physical)
      ≡ Jets.literalTotalSecondVariation
          (Selected.selectedLiteralSecondVariation
            selectedModel selectedPerturbation)

    physicalP33FloorAtWitness :
      P33.p33PhysicalFloor
        * Coordinates.physicalSU2BondNormSq
            (P408.physicalField physical)
      ≤ WilsonMatrix.physicalEnergy
          (P408.physicalHessian physical)
          (P408.physicalField physical)

open SelectedP408TerminalHessianInput public

selectedP408TerminalHessianBidi :
  ∀ {Perturbation ConstraintIndex Multiplier : Set}
    (data : SelectedP408TerminalHessianInput
      Perturbation ConstraintIndex Multiplier) →
  P408TerminalHessianBidi
    Multiplier Physical.Plaquette4 FlatGauge.GaugeCoordinate4 ConstraintIndex
selectedP408TerminalHessianBidi data = record
  { physical = physical data
  ; square = square data
  ; squareCalibrationIsPhysical = squareCalibrationIsPhysical data
  ; literalVariation =
      Selected.selectedLiteralSecondVariation
        (selectedModel data) (selectedPerturbation data)
  ; literalField =
      Selected.physicalFieldOf
        (selectedModel data) (selectedPerturbation data)
  ; literalFieldIsPhysical = sym (physicalFieldMatchesSelected data)
  ; physicalEnergyIsLiteralHessian =
      physicalEnergyIsSelectedLiteralHessian data
  ; physicalP33FloorAtWitness =
      physicalP33FloorAtWitness data
  }

selectedP408TerminalHessianBidiLevel : ProofLevel
selectedP408TerminalHessianBidiLevel = conditional

------------------------------------------------------------------------
-- Selected constrained-tangent producer adapter.
------------------------------------------------------------------------

record SelectedP408WilsonTangentInput
    (Perturbation ConstraintIndex Multiplier : Set) : Set₁ where
  field
    selectedModel :
      Selected.SelectedBackgroundPerturbationModel
        Perturbation ConstraintIndex
    selectedPerturbation : Perturbation
    radius :
      Relaxed.RelaxedInverseLinkRadius
        (Selected.backgroundOf selectedModel selectedPerturbation)
    local :
      WilsonGlobal.PhysicalWilsonSignedLocal
        (Selected.backgroundOf selectedModel selectedPerturbation)
        (Selected.physicalFieldOf selectedModel selectedPerturbation)
    tangent :
      SelectedTangent.SelectedPhysicalConstraintTangent
        selectedModel selectedPerturbation
    physical : P408.PhysicalWilsonFeatureGramCalibration Multiplier

    squareCalibrationIsPhysical :
      P408.calibration square ≡ P408.finiteCalibration physical
    physicalFieldMatchesSelected :
      P408.physicalField physical
      ≡ Selected.physicalFieldOf selectedModel selectedPerturbation

    physicalEnergyIsSelectedWilsonHessian :
      WilsonMatrix.physicalEnergy
        (P408.physicalHessian physical)
        (P408.physicalField physical)
      ≡ Jets.wilsonSecondVariation
          (Selected.selectedLiteralSecondVariation
            selectedModel selectedPerturbation)

open SelectedP408WilsonTangentInput public

selectedTangentFloorAtPhysicalWitness :
  ∀ {Perturbation ConstraintIndex Multiplier : Set}
    (data : SelectedP408WilsonTangentInput
      Perturbation ConstraintIndex Multiplier) →
  P33.p33PhysicalFloor
    * Coordinates.physicalSU2BondNormSq
        (P408.physicalField (physical data))
  ≤ WilsonMatrix.physicalEnergy
      (P408.physicalHessian (physical data))
      (P408.physicalField (physical data))
selectedTangentFloorAtPhysicalWitness data =
  let
    selectedFloor :
      P33.p33PhysicalFloor
      * Coordinates.physicalSU2BondNormSq
          (Selected.physicalFieldOf
            (selectedModel data) (selectedPerturbation data))
      ≤ Jets.wilsonSecondVariation
          (Selected.selectedLiteralSecondVariation
            (selectedModel data) (selectedPerturbation data))
    selectedFloor =
      SelectedTangent.selectedPhysicalWilsonHessianOneThirtySecond
        (selectedModel data) (selectedPerturbation data)
        (radius data) (local data) (tangent data)

    physicalFloor :
      P33.p33PhysicalFloor
      * Coordinates.physicalSU2BondNormSq
          (P408.physicalField (physical data))
      ≤ Jets.wilsonSecondVariation
          (Selected.selectedLiteralSecondVariation
            (selectedModel data) (selectedPerturbation data))
    physicalFloor =
      subst
        (λ value →
          P33.p33PhysicalFloor
          * Coordinates.physicalSU2BondNormSq value
          ≤ Jets.wilsonSecondVariation
              (Selected.selectedLiteralSecondVariation
                (selectedModel data) (selectedPerturbation data)))
        (physicalFieldMatchesSelected data)
        selectedFloor
  in
  subst
    (λ value →
      P33.p33PhysicalFloor
      * Coordinates.physicalSU2BondNormSq
          (P408.physicalField (physical data))
      ≤ value)
    (sym (physicalEnergyIsSelectedWilsonHessian data))
    physicalFloor

selectedP408WilsonTangentToTerminalBidi :
  ∀ {Perturbation ConstraintIndex Multiplier : Set}
    (data : SelectedP408WilsonTangentInput
      Perturbation ConstraintIndex Multiplier) →
  P408TerminalHessianBidi
    Multiplier Physical.Plaquette4 FlatGauge.GaugeCoordinate4 ConstraintIndex
selectedP408WilsonTangentToTerminalBidi data = record
  { physical = physical data
  ; square =
      terminalSquareFromBackground
        (P408.physicalFeatureCalibrationToBackgroundTransferSquare
          (physical data))
  ; squareCalibrationIsPhysical = squareCalibrationIsPhysical data
  ; literalVariation =
      Selected.selectedLiteralSecondVariation
        (selectedModel data) (selectedPerturbation data)
  ; literalField =
      Selected.physicalFieldOf
        (selectedModel data) (selectedPerturbation data)
  ; literalFieldIsPhysical = sym (physicalFieldMatchesSelected data)
  ; physicalP33FloorAtWitness =
      selectedTangentFloorAtPhysicalWitness data
  ; physicalEnergyIsLiteralHessian =
      trans
        (physicalEnergyIsSelectedWilsonHessian data)
        (sym
          (SelectedTangent.selectedTangentTotalEqualsWilson
            (selectedModel data) (selectedPerturbation data)
            (tangent data)))
  }

selectedP408WilsonTangentBidiLevel : ProofLevel
selectedP408WilsonTangentBidiLevel = conditional

-- Canonical producer-facing constructor.  The caller supplies the selected
-- physical/KKT calibration and the terminal physical hypotheses; the
-- non-flat transfer square is built here, so it cannot drift from the
-- calibrated feature witness.  The signed background decomposition remains a
-- separate input to `BidiPhysicalWilsonBackgroundMiddle`.
selectedP408WilsonTangentToTerminalBidiCanonical :
  ∀ {Perturbation ConstraintIndex Multiplier : Set}
    (data : SelectedP408WilsonTangentInput
      Perturbation ConstraintIndex Multiplier) →
  P408TerminalHessianBidi
    Multiplier Physical.Plaquette4 FlatGauge.GaugeCoordinate4 ConstraintIndex
selectedP408WilsonTangentToTerminalBidiCanonical data =
  selectedP408WilsonTangentToTerminalBidi data

p408TerminalHessianBidiLevel : ProofLevel
p408TerminalHessianBidiLevel = conditional

