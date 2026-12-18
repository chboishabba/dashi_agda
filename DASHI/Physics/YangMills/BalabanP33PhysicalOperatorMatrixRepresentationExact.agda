{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP33PhysicalOperatorMatrixRepresentationExact where

------------------------------------------------------------------------
-- FINITE PHYSICAL HESSIAN OPERATOR -> MATRIX REPRESENTATION
--
-- Primary sources:
--
-- * R. A. Horn and C. R. Johnson, Matrix Analysis, 2nd ed. (2012).
--   DOI: 10.1017/CBO9781139020411.
-- * T. Bałaban, "Propagators for Lattice Gauge Theories in a Background
--   Field", Communications in Mathematical Physics 99 (1985), 389--434.
--   DOI: 10.1007/BF01240355.
--
-- DASHI contribution:
--
-- The repository already has the literal finite Kronecker basis and selector
-- for the 3072-coordinate SU(2) bond carrier.  This module supplies the
-- missing finite representation theorem: an operator with an explicit basis
-- expansion is converted to a literal rational matrix, and its quadratic
-- energy is transported to that matrix exactly.  The construction is
-- source-neutral and does not invent a Hessian operator; the operator and its
-- expansion remain the physical producer input.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; _+_; _*_; _≤_)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Physical
import DASHI.Physics.YangMills.BalabanP33PhysicalCoordinateBasisExact as Basis
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2MatrixCoercivityExact as Matrix
import DASHI.Physics.YangMills.BalabanP33Path4SignedRemainderCoercivityExact as P33

------------------------------------------------------------------------
-- A linear operator is represented by its literal basis expansion.
------------------------------------------------------------------------

record PhysicalLinearOperator : Set₁ where
  field
    operator :
      (Physical.PhysicalSU2Coordinate4 → ℚ)
      → (Physical.PhysicalSU2Coordinate4 → ℚ)

    basisExpansion :
      ∀ vector row →
      operator vector row
      ≡ Physical.sumRational Physical.physicalSU2Coordinates4
          (λ column →
            vector column * operator (Basis.physicalBasis column) row)

open PhysicalLinearOperator public

operatorMatrix :
  PhysicalLinearOperator → Physical.PhysicalSU2Matrix4
operatorMatrix data row column =
  operator data (Basis.physicalBasis column) row

operatorMatrixApplyExact :
  ∀ (data : PhysicalLinearOperator) vector row →
  Physical.physicalMatrixApply
    (operatorMatrix data) vector row
  ≡ operator data vector row
operatorMatrixApplyExact data vector row =
  trans
    (Physical.sumRationalCong
      Physical.physicalSU2Coordinates4
      (λ column →
        operatorMatrix data row column * vector column)
      (λ column →
        vector column * operator data (Basis.physicalBasis column) row)
      pointwise)
    (sym (basisExpansion data vector row))
  where
  pointwise : ∀ column →
    operatorMatrix data row column * vector column
    ≡ vector column * operator data (Basis.physicalBasis column) row
  pointwise column =
    trans
      (cong₂ _*_ (PhysicalBasisMatrixEntry data row column) refl)
      (ℚP.*-comm
        (operator data (Basis.physicalBasis column) row)
        (vector column))

  PhysicalBasisMatrixEntry :
    ∀ (data : PhysicalLinearOperator) row column →
    operatorMatrix data row column
      ≡ operator data (Basis.physicalBasis column) row
  PhysicalBasisMatrixEntry data row column = refl

-- The finite realization theorem used by the P.408 physical Hessian carrier.
record PhysicalQuadraticOperator : Set₁ where
  field
    linear : PhysicalLinearOperator
    physicalEnergy : Physical.PhysicalSU2BondField4 → ℚ
    energyIsOperatorQuadratic : ∀ fieldValue →
      physicalEnergy fieldValue
      ≡ Physical.physicalCoordinateDot
          (Physical.encodePhysicalSU2 fieldValue)
          (operator linear (Physical.encodePhysicalSU2 fieldValue))
    physicalP33Floor : ∀ fieldValue →
      P33.p33PhysicalFloor
        * Physical.physicalSU2BondNormSq fieldValue
      ≤ physicalEnergy fieldValue

open PhysicalQuadraticOperator public

energyIsMatrixQuadratic :
  ∀ (data : PhysicalQuadraticOperator) fieldValue →
  physicalEnergy data fieldValue
  ≡ Physical.physicalMatrixQuadratic
      (operatorMatrix (linear data))
      (Physical.encodePhysicalSU2 fieldValue)
energyIsMatrixQuadratic data fieldValue =
  trans
    (energyIsOperatorQuadratic data fieldValue)
    (cong
      (Physical.physicalCoordinateDot
        (Physical.encodePhysicalSU2 fieldValue))
      (operatorMatrixApplyExact
        (linear data)
        (Physical.encodePhysicalSU2 fieldValue)))

quadraticOperatorToPhysicalMatrixHessian :
  PhysicalQuadraticOperator → Matrix.PhysicalSU2MatrixHessian
quadraticOperatorToPhysicalMatrixHessian data = record
  { matrix = operatorMatrix (linear data)
  ; physicalEnergy = physicalEnergy data
  ; energyIsMatrixQuadratic = energyIsMatrixQuadratic data
  ; physicalP33Floor = physicalP33Floor data
  }

physicalOperatorMatrixRepresentationLevel : ProofLevel
physicalOperatorMatrixRepresentationLevel = machineChecked

physicalQuadraticOperatorProducerLevel : ProofLevel
physicalQuadraticOperatorProducerLevel = conditional

