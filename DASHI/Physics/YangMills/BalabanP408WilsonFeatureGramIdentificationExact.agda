{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408WilsonFeatureGramIdentificationExact where

------------------------------------------------------------------------
-- P.408 WILSON / FEATURE-GRAM IDENTIFICATION
--
-- Primary sources:
--
-- * R. Penrose, "A Generalized Inverse for Matrices", Proceedings of the
--   Cambridge Philosophical Society 51 (1955), 406--413.
--   DOI: 10.1017/S0305004100030401.
-- * K. G. Wilson, "Confinement of Quarks", Physical Review D 10 (1974),
--   2445--2459. DOI: 10.1103/PhysRevD.10.2445.
-- * T. Bałaban, "Propagators for Lattice Gauge Theories in a Background
--   Field", Communications in Mathematical Physics 99 (1985), 389--434.
--   DOI: 10.1007/BF01240355.
--
-- DASHI contribution:
--
-- This is the exact finite carrier bridge needed by the P.408 same-object
-- weld.  If the literal feature response is m = L h, C = L L*, and the
-- Wilson tangent h lies in im(L*), then the Moore--Penrose cost
--
--                 m* C+ m
--
-- is exactly the Wilson tangent quadratic ||h||^2.  The proof uses the
-- existing KKT pseudoinverse action law and the existing constraint-image
-- energy identity; it does not identify an arbitrary feature Gram with a
-- Wilson Hessian by notation.
--
-- The remaining physical work is now sharply localized: instantiate the
-- abstract constraint carrier with the actual moving P.408 feature map,
-- prove its metric is the literal Wilson/KKT metric, and prove the selected
-- Wilson tangent is in the adjoint range on the same witness.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ)
open import Relation.Binary.PropositionalEquality using (sym; trans)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanP33FiniteKKTAdmissibleProjectorExact as KKT
import DASHI.Physics.YangMills.BalabanP33FiniteKKTPseudoinverseProjectorExact as Pseudo
import DASHI.Physics.YangMills.BalabanKKTConstraintImageEnergyContractionExact as Image
import DASHI.Physics.YangMills.BalabanKKTGramPseudoinversePositiveExact as Positive
import DASHI.Physics.YangMills.BalabanSelectedVariationKKTMultiplierExact as Stationary
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Coordinates
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2MatrixCoercivityExact as WilsonMatrix

record WilsonFeatureGramCalibration (Multiplier : Set) : Set₁ where
  field
    pseudoData : Pseudo.FiniteKKTPseudoinverseData Multiplier
    tangent : KKT.StateVector
    tangentInAdjointRange : Pseudo.AdjointRange pseudoData tangent

    physicalWilsonQuadratic : ℚ
    physicalWilsonQuadraticIsTangentNorm :
      physicalWilsonQuadratic ≡ KKT.stateNormSq tangent

open WilsonFeatureGramCalibration public

-- The adjoint-range premise is already available for the selected stationary
-- covector.  Converting the full finite KKT projector to its pseudoinverse
-- presentation preserves the literal constraint matrix, so this is not a
-- second carrier or a re-normalized feature map.
selectedStationaryAdjointRange :
  ∀ {Multiplier : Set}
    (data : Stationary.SelectedKKTStationaryData Multiplier) →
  Pseudo.AdjointRange
    (Pseudo.fullInverseToPseudoinverse (Stationary.projectorData data))
    (Stationary.firstVariationCovector data)
selectedStationaryAdjointRange data = record
  { Pseudo.AdjointRange.multiplier = Stationary.kktMultiplier data
  ; Pseudo.AdjointRange.representedByAdjoint =
      Stationary.firstVariationIsConstraintAdjoint data }

featureResponse :
  ∀ {Multiplier : Set} →
  WilsonFeatureGramCalibration Multiplier →
  Pseudo.MultiplierVector Multiplier
featureResponse data =
  Pseudo.constraintApply (pseudoData data) (tangent data)

featureGramCost :
  ∀ {Multiplier : Set} →
  WilsonFeatureGramCalibration Multiplier → ℚ
featureGramCost data =
  Positive.pseudoQuadratic
    (pseudoData data)
    (featureResponse data)

repairEqualsTangentOnCalibration :
  ∀ {Multiplier : Set}
    (data : WilsonFeatureGramCalibration Multiplier) coordinate →
  Pseudo.constraintRepair (pseudoData data) (tangent data) coordinate
    ≡ tangent data coordinate
repairEqualsTangentOnCalibration data coordinate =
  let
    range = tangentInAdjointRange data
    repairIsAdjoint = Pseudo.repairOfAdjointExact
      (pseudoData data) (Pseudo.multiplier range) coordinate
  in
  trans repairIsAdjoint (sym (Pseudo.representedByAdjoint range coordinate))

featureGramCostIsWilsonQuadratic :
  ∀ {Multiplier : Set}
    (data : WilsonFeatureGramCalibration Multiplier) →
  featureGramCost data ≡ physicalWilsonQuadratic data
featureGramCostIsWilsonQuadratic data =
  let
    imageIdentity :
      featureGramCost data
      ≡ KKT.stateNormSq
          (Pseudo.constraintRepair (pseudoData data) (tangent data))
    imageIdentity = Image.constraintImagePseudoEnergyExact
      (pseudoData data) (tangent data)

    normIdentity :
      KKT.stateNormSq
          (Pseudo.constraintRepair (pseudoData data) (tangent data))
      ≡ KKT.stateNormSq (tangent data)
    normIdentity = KKT.stateNormPointwiseCong
      (repairEqualsTangentOnCalibration data)
  in
  trans imageIdentity
    (trans normIdentity (sym (physicalWilsonQuadraticIsTangentNorm data)))

-- This is the exact same-object identity consumed by the P.408 reduction.
-- It is intentionally a theorem over the physical calibration record, not a
-- fabricated inhabitant of that record.
sameObjectWilsonFeatureGramIdentity :
  ∀ {Multiplier : Set}
    (data : WilsonFeatureGramCalibration Multiplier) →
  featureGramCost data ≡ physicalWilsonQuadratic data
sameObjectWilsonFeatureGramIdentity = featureGramCostIsWilsonQuadratic

-- Anchor the scalar quadratic in the preceding calibration to the actual
-- physical Wilson matrix carrier.  This removes an otherwise easy-to-miss
-- loophole in which a caller could supply an unrelated rational quadratic.
record PhysicalWilsonFeatureGramCalibration (Multiplier : Set) : Set₁ where
  field
    finiteCalibration : WilsonFeatureGramCalibration Multiplier
    physicalHessian : WilsonMatrix.PhysicalSU2MatrixHessian
    physicalField : Coordinates.PhysicalSU2BondField4

    coordinateTangentIsPhysicalField :
      tangent (finiteCalibration) ≡
        Coordinates.encodePhysicalSU2 physicalField

    calibrationQuadraticIsPhysicalHessian :
      physicalWilsonQuadratic (finiteCalibration)
      ≡ WilsonMatrix.physicalEnergy physicalHessian physicalField

open PhysicalWilsonFeatureGramCalibration public

physicalFeatureGramCostIsWilsonHessianEnergy :
  ∀ {Multiplier : Set}
    (data : PhysicalWilsonFeatureGramCalibration Multiplier) →
  featureGramCost (finiteCalibration data)
  ≡ WilsonMatrix.physicalEnergy
      (physicalHessian data) (physicalField data)
physicalFeatureGramCostIsWilsonHessianEnergy data =
  trans
    (featureGramCostIsWilsonQuadratic (finiteCalibration data))
    (calibrationQuadraticIsPhysicalHessian data)

physicalWilsonFeatureGramCalibrationLevel : ProofLevel
physicalWilsonFeatureGramCalibrationLevel = conditional

wilsonFeatureGramIdentificationLevel : ProofLevel
wilsonFeatureGramIdentificationLevel = machineChecked

