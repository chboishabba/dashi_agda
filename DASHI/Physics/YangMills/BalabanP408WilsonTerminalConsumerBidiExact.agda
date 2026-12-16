{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408WilsonTerminalConsumerBidiExact where

------------------------------------------------------------------------
-- P.408 TERMINAL-CONSUMER BIDI
--
-- PRIMARY SOURCES
--
-- Kenneth G. Wilson, "Confinement of Quarks", Physical Review D 10
-- (1974), 2445--2459. DOI: 10.1103/PhysRevD.10.2445.
--
-- Tadeusz Bałaban, "Spaces of Regular Gauge Field Configurations on a
-- Lattice and Gauge Fixing Conditions", Communications in Mathematical
-- Physics 99 (1985), 75--102. DOI: 10.1007/BF01466594.
--
-- Tadeusz Bałaban, "Propagators for Lattice Gauge Theories in a Background
-- Field", Communications in Mathematical Physics 99 (1985), 389--434.
-- DOI: 10.1007/BF01240355.
--
-- DASHI CONTRIBUTION
--
-- The preceding terminal BIDI joined the calibrated Wilson transfer square
-- to one literal terminal jet.  This module makes the actual P.33 terminal
-- coercivity theorem a consumer of that same object.  The consumer keeps its
-- real premises (mean-zero field, exact gauge/constraint residuals, and the
-- signed coupled remainder lower bound); it is not replaced by a copied
-- witness-local floor.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; _≤_)
open import Relation.Binary.PropositionalEquality using (subst; sym)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Coordinates
import DASHI.Physics.YangMills.BalabanP33PhysicalRationalWilsonPlaquetteJetExact as Physical
import DASHI.Physics.YangMills.BalabanP33PhysicalFlatGaugeDivergenceIdentificationExact as FlatGauge
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2HodgeCoercivityExact as PhysicalHodge
import DASHI.Physics.YangMills.BalabanP33LiteralGaugeConstraintSecondVariationExact as Jets
import DASHI.Physics.YangMills.BalabanP33LiteralGaugeConstraintCancellationExact as Cancel
import DASHI.Physics.YangMills.BalabanP33Path4SignedRemainderCoercivityExact as P33
import DASHI.Physics.YangMills.BalabanP33WilsonSharpBudgetCoercivityExact as Budget
import DASHI.Physics.YangMills.BalabanP33SelectedBackgroundFiniteCoercivityExact as Selected
import DASHI.Physics.YangMills.BalabanP33PhysicalBackgroundGaugeResidualExact as GaugeResidual
import DASHI.Physics.YangMills.BalabanP33PhysicalWilsonGaugeBoundaryCoercivityExact as Boundary
import DASHI.Physics.YangMills.BalabanP33PhysicalTerminalHessianCoercivityExact as Terminal
import DASHI.Physics.YangMills.BalabanP408WilsonTerminalHessianBidiExact as TerminalBidi

------------------------------------------------------------------------
-- The actual terminal consumer's input, indexed by the BIDI witness.
------------------------------------------------------------------------

record P408TerminalConsumerInput
    (Multiplier Plaquette GaugeIndex ConstraintIndex : Set) : Set₁ where
  field
    bidi : TerminalBidi.P408TerminalHessianBidi
      Multiplier Plaquette GaugeIndex ConstraintIndex

    -- These are the premises consumed by the existing P.33 theorem, on the
    -- literal field and literal jet carried by the same BIDI object.
    meanZero :
      PhysicalHodge.PhysicalBondComponentMeanZero
        (TerminalBidi.literalField bidi)
    gaugeExact :
      Jets.ExactResidualBackground
        (Jets.gaugeResidual (TerminalBidi.literalVariation bidi))
    constraintExact :
      Jets.ExactResidualBackground
        (Jets.constraintResidual (TerminalBidi.literalVariation bidi))
    coupledLower :
      - (Budget.sharpWilsonGaugeBudget
          * Coordinates.physicalSU2BondNormSq
              (TerminalBidi.literalField bidi))
      ≤ Jets.wilsonSecondVariation
          (TerminalBidi.literalVariation bidi)
        + Cancel.gaugeFirstEnergy (TerminalBidi.literalVariation bidi)
        - PhysicalHodge.physicalReferenceDifferenceEnergy
            (TerminalBidi.literalField bidi)

open P408TerminalConsumerInput public

------------------------------------------------------------------------
-- Backward edge: the literal P.33 terminal consumer accepts the same jet.
------------------------------------------------------------------------

terminalConsumerBackwardEdge :
  ∀ {Multiplier Plaquette GaugeIndex ConstraintIndex : Set}
    (data : P408TerminalConsumerInput
      Multiplier Plaquette GaugeIndex ConstraintIndex) →
  P33.p33PhysicalFloor
    * Coordinates.physicalSU2BondNormSq
        (TerminalBidi.literalField (bidi data))
  ≤ Jets.literalTotalSecondVariation
      (TerminalBidi.literalVariation (bidi data))
terminalConsumerBackwardEdge data =
  Terminal.literalHessianCoerciveAtOneThirtySecond
    (TerminalBidi.literalField (bidi data))
    (TerminalBidi.literalVariation (bidi data))
    (meanZero data)
    (gaugeExact data)
    (constraintExact data)
    (coupledLower data)

------------------------------------------------------------------------
-- Forward edge and middle identity, retained from the canonical terminal
-- BIDI.  The consumer cannot silently choose another field or jet.
------------------------------------------------------------------------

terminalConsumerForwardEdge :
  ∀ {Multiplier Plaquette GaugeIndex ConstraintIndex : Set}
    (data : P408TerminalConsumerInput
      Multiplier Plaquette GaugeIndex ConstraintIndex) →
  P33.p33PhysicalFloor
    * Coordinates.physicalSU2BondNormSq
        (TerminalBidi.literalField (bidi data))
  ≤ TerminalBidi.transferFeatureCost
      (TerminalBidi.square (bidi data))
terminalConsumerForwardEdge data =
  TerminalBidi.terminalHessianForwardEdge (bidi data)

terminalConsumerMiddleIdentity :
  ∀ {Multiplier Plaquette GaugeIndex ConstraintIndex : Set}
    (data : P408TerminalConsumerInput
      Multiplier Plaquette GaugeIndex ConstraintIndex) →
  TerminalBidi.transferFeatureCost
      (TerminalBidi.square (bidi data))
  ≡ Jets.literalTotalSecondVariation
      (TerminalBidi.literalVariation (bidi data))
terminalConsumerMiddleIdentity data =
  TerminalBidi.terminalHessianMiddleIdentity (bidi data)

------------------------------------------------------------------------
-- Normalized consumer-facing weld.
------------------------------------------------------------------------

terminalConsumerBidiWeld :
  ∀ {Multiplier Plaquette GaugeIndex ConstraintIndex : Set}
    (data : P408TerminalConsumerInput
      Multiplier Plaquette GaugeIndex ConstraintIndex) →
  TerminalBidi.transferFeatureCost
      (TerminalBidi.square (bidi data))
  ≡ Jets.literalTotalSecondVariation
      (TerminalBidi.literalVariation (bidi data))
terminalConsumerBidiWeld = terminalConsumerMiddleIdentity

------------------------------------------------------------------------
-- Existing selected-background producer -> actual terminal consumer.
------------------------------------------------------------------------

-- This is the concrete forward construction for the selected route.  The
-- selected model already owns the mean-zero field and exact residuals; its
-- Wilson and gauge lower bounds are combined by the existing boundary
-- reduction into precisely the signed coupled lower bound required above.

selectedP408WilsonTangentToTerminalConsumer :
  ∀ {Perturbation ConstraintIndex Multiplier : Set}
    (data : TerminalBidi.SelectedP408WilsonTangentInput
      Perturbation ConstraintIndex Multiplier) →
  P408TerminalConsumerInput
    Multiplier Physical.Plaquette4
      FlatGauge.GaugeCoordinate4 ConstraintIndex
selectedP408WilsonTangentToTerminalConsumer data =
  let
    model = TerminalBidi.selectedModel data
    h = TerminalBidi.selectedPerturbation data
    fieldValue = Selected.physicalFieldOf model h
    dataSet = Selected.selectedLiteralSecondVariation model h
    wilsonLower = Selected.selectedWilsonLower model h
      (TerminalBidi.local data)
    gaugeLower = Selected.selectedGaugeFirstLower model h
      (TerminalBidi.radius data)
    coupled = Boundary.boundaryAssistedSharpLower
      fieldValue dataSet wilsonLower gaugeLower
  in
  record
  { bidi = TerminalBidi.selectedP408WilsonTangentToTerminalBidi data
  ; meanZero = Selected.meanZero model h
  ; gaugeExact = GaugeResidual.backgroundGaugeResidualExact
      (Selected.backgroundOf model h) fieldValue
  ; constraintExact = Selected.constraintExact model h
  ; coupledLower = coupled
  }

terminalConsumerBidiLevel : ProofLevel
terminalConsumerBidiLevel = conditional

