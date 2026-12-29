{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408WilsonProjectedGreenBidiExact where

------------------------------------------------------------------------
-- P.408 PROJECTED HAMILTONIAN -> FINITE GREEN BIDI
--
-- PRIMARY SOURCES
--
-- Roger A. Horn and Charles R. Johnson, Matrix Analysis, second edition,
-- Cambridge University Press (2012). DOI: 10.1017/CBO9781139020411.
--
-- Tadeusz Bałaban, "Propagators for Lattice Gauge Theories in a Background
-- Field", Communications in Mathematical Physics 99 (1985), 389--434.
-- DOI: 10.1007/BF01240355.
--
-- DASHI CONTRIBUTION
--
-- Feed the projected Hamiltonian matrix into the existing exact rational
-- inverse consumer.  The inverse certificate is retained as a real input;
-- this module derives the two-sided finite Green identities on the canonical
-- physical carrier and does not infer an inverse merely from a floor.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanConstructiveRationalMatrixInverseExact as Matrix
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Physical
import DASHI.Physics.YangMills.BalabanP33PhysicalMatrixCarrierExact as Carrier
import DASHI.Physics.YangMills.BalabanP33ProjectedHamiltonianDomainExact as Projected
import DASHI.Physics.YangMills.BalabanP408WilsonProjectedHamiltonianBidiExact as ProjectedBidi

projectedMatrixOf :
  ∀ {Mask : Projected.PhysicalCoordinateMask}
    {Multiplier ConstraintIndex : Set}
    (data : ProjectedBidi.P408WilsonProjectedHamiltonianBidi
      Mask Multiplier ConstraintIndex) →
  Physical.PhysicalSU2Matrix4
projectedMatrixOf data =
  Projected.projectedHamiltonianMatrix
    (Projected.coerciveProjectedHamiltonian
      (ProjectedBidi.projectedCoercivePackage
        (ProjectedBidi.quadratic data)
        (ProjectedBidi.matrixSymmetric data)))

------------------------------------------------------------------------
-- The exact inverse certificate is indexed by the same projected matrix.
------------------------------------------------------------------------

record P408WilsonProjectedGreenBidi
    (Mask : Projected.PhysicalCoordinateMask)
    (Multiplier ConstraintIndex : Set) : Set₁ where
  field
    projected :
      ProjectedBidi.P408WilsonProjectedHamiltonianBidi
        Mask Multiplier ConstraintIndex
    inverseCertificate :
      Matrix.RationalMatrixInverseCertificate
        Carrier.physicalRationalCoordinates4
        (projectedMatrixOf projected)

open P408WilsonProjectedGreenBidi public

projectedGreen :
  ∀ {Mask : Projected.PhysicalCoordinateMask}
    {Multiplier ConstraintIndex : Set}
    (data : P408WilsonProjectedGreenBidi
      Mask Multiplier ConstraintIndex) →
  (Physical.PhysicalSU2Coordinate4 → ℚ) →
  Physical.PhysicalSU2Coordinate4 → ℚ
projectedGreen data vector =
  Matrix.applyMatrix
    Carrier.physicalRationalCoordinates4
    (Matrix.inverseMatrix (inverseCertificate data))
    vector

projectedGreenLeftExact :
  ∀ {Mask : Projected.PhysicalCoordinateMask}
    {Multiplier ConstraintIndex : Set}
    (data : P408WilsonProjectedGreenBidi
      Mask Multiplier ConstraintIndex)
    vector row →
  projectedGreen data
    (Matrix.applyMatrix
      Carrier.physicalRationalCoordinates4
      (projectedMatrixOf (projected data))
      vector)
    row
  ≡ vector row
projectedGreenLeftExact data =
  Matrix.matrixInverseLeftExact (inverseCertificate data)

projectedGreenRightExact :
  ∀ {Mask : Projected.PhysicalCoordinateMask}
    {Multiplier ConstraintIndex : Set}
    (data : P408WilsonProjectedGreenBidi
      Mask Multiplier ConstraintIndex)
    vector row →
  Matrix.applyMatrix
    Carrier.physicalRationalCoordinates4
    (projectedMatrixOf (projected data))
    (projectedGreen data vector)
    row
  ≡ vector row
projectedGreenRightExact data =
  Matrix.matrixInverseRightExact (inverseCertificate data)

-- The terminal-to-Hamiltonian scalar middle remains available on the same
-- projected witness carried by this inverse package.
projectedGreenSharesProjectedBidi :
  ∀ {Mask : Projected.PhysicalCoordinateMask}
    {Multiplier ConstraintIndex : Set}
    (data : P408WilsonProjectedGreenBidi
      Mask Multiplier ConstraintIndex) →
  ProjectedBidi.P408WilsonProjectedHamiltonianBidi
    Mask Multiplier ConstraintIndex
projectedGreenSharesProjectedBidi data = projected data

projectedGreenBidiLevel : ProofLevel
projectedGreenBidiLevel = conditional

