{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408WilsonPhysicalCombesThomasBidiExact where

------------------------------------------------------------------------
-- P.408 PROJECTED HAMILTONIAN -> PHYSICAL COMBES--THOMAS BIDI
--
-- PRIMARY SOURCES
--
-- J. M. Combes and L. Thomas, "Asymptotic Behaviour of Eigenfunctions for
-- Multiparticle Schrödinger Operators", Communications in Mathematical
-- Physics 34 (1973), 251--270. DOI: 10.1007/BF01646473.
--
-- Tadeusz Bałaban, "Propagators for Lattice Gauge Theories in a Background
-- Field", Communications in Mathematical Physics 99 (1985), 389--434.
-- DOI: 10.1007/BF01240355.
--
-- DASHI CONTRIBUTION
--
-- Join the projected P.408 matrix with the existing physical finite
-- Combes--Thomas endgame.  The endgame package retains the same Hessian,
-- Green matrix, coercivity, and inverse relation; the projected-matrix
-- equality is explicit, so a fixed-side decay theorem cannot be mistaken for
-- the missing scale-uniform RG estimate.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; ∣_∣; _≤_; _*)
open import Relation.Binary.PropositionalEquality using (subst; sym)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Physical
import DASHI.Physics.YangMills.BalabanP33PhysicalCombesThomasQuadraticEndgameExact as Endgame
import DASHI.Physics.YangMills.BalabanP33PhysicalCombesThomasPromotionExact as Promotion
import DASHI.Physics.YangMills.BalabanP33PhysicalQuadraticToSquaredCoercivityExact as Quadratic
import DASHI.Physics.YangMills.BalabanP33Path4SignedRemainderCoercivityExact as P33
import DASHI.Physics.YangMills.BalabanP408WilsonProjectedHamiltonianBidiExact as ProjectedBidi
import DASHI.Physics.YangMills.BalabanConstructiveRationalMatrixInverseExact as Matrix
import DASHI.Physics.YangMills.BalabanP33PhysicalMatrixCarrierExact as Carrier
import DASHI.Physics.YangMills.BalabanP33LiteralResidualKernelNumericalCalibrationExact as Calibration
import DASHI.Physics.YangMills.BalabanP33FiniteCombesThomasConjugationExact as CT

projectedMatrixOf :
  ∀ {Mask : ProjectedBidi.Projected.PhysicalCoordinateMask}
    {Multiplier ConstraintIndex : Set}
    (data : ProjectedBidi.P408WilsonProjectedHamiltonianBidi
      Mask Multiplier ConstraintIndex) →
  Physical.PhysicalSU2Matrix4
projectedMatrixOf data =
  ProjectedBidi.Projected.projectedHamiltonianMatrix
    (ProjectedBidi.Projected.coerciveProjectedHamiltonian
      (ProjectedBidi.projectedCoercivePackage
        (ProjectedBidi.quadratic data)
        (ProjectedBidi.matrixSymmetric data)))

record P408WilsonPhysicalCombesThomasBidi
    (Mask : ProjectedBidi.Projected.PhysicalCoordinateMask)
    (Multiplier ConstraintIndex : Set) : Set₁ where
  field
    projected :
      ProjectedBidi.P408WilsonProjectedHamiltonianBidi
        Mask Multiplier ConstraintIndex
    physicalHessian physicalGreen : Physical.PhysicalSU2Matrix4

    -- The matrix handed to the physical endgame is exactly the projected
    -- matrix of the same P.408 witness.
    hessianIsProjected :
      physicalHessian
      ≡ projectedMatrixOf projected

    inverseCertificate :
      Matrix.RationalMatrixInverseCertificate
        Carrier.physicalRationalCoordinates4
        (projectedMatrixOf projected)

    greenIsInverseCertificate : ∀ row column →
      physicalGreen row column
      ≡ Matrix.inverseMatrix inverseCertificate row column

    -- This is the actual physical Combes--Thomas producer/endgame input.
    endgame :
      Endgame.PhysicalQuadraticCombesThomasData
        physicalHessian physicalGreen

open P408WilsonPhysicalCombesThomasBidi public

-- The backward consumer is the existing fixed-side physical decay theorem.
physicalCombesThomasBackwardEdge :
  ∀ {Mask : ProjectedBidi.Projected.PhysicalCoordinateMask}
    {Multiplier ConstraintIndex : Set}
    (data : P408WilsonPhysicalCombesThomasBidi
      Mask Multiplier ConstraintIndex)
    target →
  ∣ physicalGreen data target ∣
  ≤ Promotion.physicalWeight
      (Endgame.quadraticGeometry (endgame data)) target
physicalCombesThomasBackwardEdge data =
  Endgame.physicalGreenKernelDecayFromQuadraticCoercivity
    (endgame data)

-- The forward edge remains the already-welded projected Hamiltonian floor.
physicalCombesThomasForwardEdge :
  ∀ {Mask : ProjectedBidi.Projected.PhysicalCoordinateMask}
    {Multiplier ConstraintIndex : Set}
    (data : P408WilsonPhysicalCombesThomasBidi
      Mask Multiplier ConstraintIndex) →
  P33.p33PhysicalFloor
    * Physical.physicalSU2BondNormSq
        (ProjectedBidi.Terminal.TerminalBidi.literalField
          (ProjectedBidi.Terminal.bidi
              (ProjectedBidi.terminal (projected data))))
  ≤ ProjectedBidi.Projected.projectedHamiltonianQuadratic
      (ProjectedBidi.Projected.coerciveProjectedHamiltonian
        (ProjectedBidi.projectedCoercivePackage
          (ProjectedBidi.quadratic (projected data))
          (ProjectedBidi.matrixSymmetric (projected data))))
      (Physical.encodePhysicalSU2
        (ProjectedBidi.Terminal.TerminalBidi.literalField
          (ProjectedBidi.Terminal.bidi
            (ProjectedBidi.terminal (projected data)))))
physicalCombesThomasForwardEdge data =
  ProjectedBidi.projectedHamiltonianForwardEdge (projected data)

physicalCombesThomasMiddleHessianIdentity :
  ∀ {Mask : ProjectedBidi.Projected.PhysicalCoordinateMask}
    {Multiplier ConstraintIndex : Set}
    (data : P408WilsonPhysicalCombesThomasBidi
      Mask Multiplier ConstraintIndex) →
  physicalHessian data
  ≡ projectedMatrixOf (projected data)
physicalCombesThomasMiddleHessianIdentity data =
  hessianIsProjected data

physicalCombesThomasBidiLevel : ProofLevel
physicalCombesThomasBidiLevel = conditional

