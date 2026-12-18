{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP33PhysicalMatrixCarrierExact where

------------------------------------------------------------------------
-- THE LITERAL SIDE-FOUR MATRIX CARRIER
--
-- PRIMARY SOURCES
--
-- Roger A. Horn and Charles R. Johnson, Matrix Analysis, second edition,
-- Cambridge University Press (2012). DOI: 10.1017/CBO9781139020411.
--
-- DASHI CONTRIBUTION
--
-- The physical matrix API and the constructive rational inverse API use the
-- same 3072 coordinate index but historically exposed different finite-carrier
-- surfaces.  The existing physical-coordinate basis already proves the
-- complete Kronecker selector.  This module packages that selector as the
-- `FiniteRationalCoordinates` carrier consumed by exact matrix inversion.
-- No new matrix, inverse, or coercivity premise is introduced.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (sym; trans)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanConstructiveRationalMatrixInverseExact as Matrix
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Physical
import DASHI.Physics.YangMills.BalabanP33PhysicalCoordinateBasisExact as Basis
import DASHI.Physics.YangMills.BalabanP33LiteralResidualKernelNumericalCalibrationExact as Calibration
import DASHI.Physics.YangMills.BalabanPhysicalBlockFibreSumsExact as Sums

physicalMatrixDelta :
  Physical.PhysicalSU2Coordinate4 →
  Physical.PhysicalSU2Coordinate4 → ℚ
physicalMatrixDelta row column = Calibration.identityEntry column row

physicalMatrixDeltaActsAsIdentity :
  ∀ (vector : Physical.PhysicalSU2Coordinate4 → ℚ)
    row →
  Sums.sumRational Physical.physicalSU2Coordinates4
    (λ column → physicalMatrixDelta row column * vector column)
  ≡ vector row
physicalMatrixDeltaActsAsIdentity vector row =
  trans transposedSelector selector
  where
  transposedSelector :
    Sums.sumRational Physical.physicalSU2Coordinates4
      (λ column → physicalMatrixDelta row column * vector column)
    ≡ Sums.sumRational Physical.physicalSU2Coordinates4
        (λ column → vector column * Calibration.identityEntry column row)
  transposedSelector =
    Sums.sumRationalCong
      Physical.physicalSU2Coordinates4
      (λ column → physicalMatrixDelta row column * vector column)
      (λ column → vector column * Calibration.identityEntry column row)
      (λ column →
        sym (ℚP.*-comm
          (physicalMatrixDelta row column)
          (vector column)))

  selector :
    Sums.sumRational Physical.physicalSU2Coordinates4
      (λ column → vector column * Calibration.identityEntry column row)
    ≡ vector row
  selector = Basis.physicalIdentitySelectorExact vector row

physicalRationalCoordinates4 :
  Matrix.FiniteRationalCoordinates Physical.PhysicalSU2Coordinate4
physicalRationalCoordinates4 = record
  { coordinates = Physical.physicalSU2Coordinates4
  ; delta = physicalMatrixDelta
  ; deltaActsAsIdentity = physicalMatrixDeltaActsAsIdentity
  }

-- The raw physical matrix application and the generic inverse carrier's
-- application are definitionally the same finite sum.
physicalMatrixApplyMatchesCarrier :
  ∀ (matrix : Physical.PhysicalSU2Matrix4)
    (vector : Physical.PhysicalSU2Coordinate4 → ℚ)
    row →
  Matrix.applyMatrix physicalRationalCoordinates4 matrix vector row
  ≡ Physical.physicalMatrixApply matrix vector row
physicalMatrixApplyMatchesCarrier matrix vector row = refl

physicalMatrixCarrierLevel : ProofLevel
physicalMatrixCarrierLevel = machineChecked

