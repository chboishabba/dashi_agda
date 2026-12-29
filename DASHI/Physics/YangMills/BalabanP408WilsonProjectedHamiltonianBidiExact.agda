{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408WilsonProjectedHamiltonianBidiExact where

------------------------------------------------------------------------
-- P.408 TERMINAL -> PROJECTED-HAMILTONIAN BIDI
--
-- PRIMARY SOURCES
--
-- Kenneth G. Wilson, "Confinement of Quarks", Physical Review D 10
-- (1974), 2445--2459. DOI: 10.1103/PhysRevD.10.2445.
--
-- Tadeusz Bałaban, "Propagators for Lattice Gauge Theories in a Background
-- Field", Communications in Mathematical Physics 99 (1985), 389--434.
-- DOI: 10.1007/BF01240355.
--
-- Roger A. Horn and Charles R. Johnson, Matrix Analysis, second edition,
-- Cambridge University Press (2012). DOI: 10.1017/CBO9781139020411.
--
-- DASHI CONTRIBUTION
--
-- Carry the already-welded P.408 terminal witness into the first finite
-- Hamiltonian consumer.  The middle is the projected quadratic energy of the
-- encoded same field.  The global quadratic operator, its matrix symmetry,
-- projected-domain membership, and projected-energy identification remain
-- explicit inputs; this module does not turn a witness-local floor into a
-- global matrix producer by coercion.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; _≤_; _*)
open import Relation.Binary.PropositionalEquality using (cong; subst; sym; trans)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Physical
import DASHI.Physics.YangMills.BalabanP33PhysicalFlatGaugeDivergenceIdentificationExact as FlatGauge
import DASHI.Physics.YangMills.BalabanP33PhysicalOperatorMatrixRepresentationExact as Operator
import DASHI.Physics.YangMills.BalabanP33PhysicalCoordinateProjectorExact as Projector
import DASHI.Physics.YangMills.BalabanP33ProjectedHamiltonianDomainExact as Projected
import DASHI.Physics.YangMills.BalabanP33Path4SignedRemainderCoercivityExact as P33
import DASHI.Physics.YangMills.BalabanP33LiteralGaugeConstraintSecondVariationExact as Jets
import DASHI.Physics.YangMills.BalabanP408WilsonTerminalConsumerBidiExact as Terminal

------------------------------------------------------------------------
-- The matrix package consumed by the projected Hamiltonian.
------------------------------------------------------------------------

projectedCoercivePackage :
  ∀ {Mask : Projected.PhysicalCoordinateMask}
    (quadratic : Operator.PhysicalQuadraticOperator) →
    (∀ left right →
      Operator.operatorMatrix (Operator.linear quadratic) left right
      ≡ Operator.operatorMatrix (Operator.linear quadratic) right left) →
  Projected.CoerciveFiniteProjectedHamiltonian Mask
projectedCoercivePackage quadratic symmetric = record
  { hessian = Operator.quadraticOperatorToPhysicalMatrixHessian quadratic
  ; hessianSymmetric = symmetric
  }

------------------------------------------------------------------------
-- One object accepted by both the terminal and projected consumers.
------------------------------------------------------------------------

record P408WilsonProjectedHamiltonianBidi
    (Mask : Projected.PhysicalCoordinateMask)
    (Multiplier ConstraintIndex : Set) : Set₁ where
  field
    terminal :
      Terminal.P408TerminalConsumerInput
        Multiplier Physical.Plaquette4
          FlatGauge.GaugeCoordinate4 ConstraintIndex
    quadratic : Operator.PhysicalQuadraticOperator
    matrixSymmetric : ∀ left right →
      Operator.operatorMatrix (Operator.linear quadratic) left right
      ≡ Operator.operatorMatrix (Operator.linear quadratic) right left

    -- The terminal field is admitted by the same projected Hamiltonian that
    -- will consume the matrix package.
    projectedDomain :
      Projected.ProjectedPhysicalDomain
        (Projected.coerciveProjectedHamiltonian
          (projectedCoercivePackage quadratic matrixSymmetric))
        (Physical.encodePhysicalSU2
          (Terminal.TerminalBidi.literalField
            (Terminal.bidi terminal)))

    -- First equality: the operator's physical energy is the literal terminal
    -- Hessian on the projected version of the same field.
    projectedEnergyIsLiteral :
      Operator.physicalEnergy quadratic
        (Physical.decodePhysicalSU2
          (Projector.physicalCoordinateProject
            Mask
            (Physical.encodePhysicalSU2
              (Terminal.TerminalBidi.literalField
                (Terminal.bidi terminal)))))
      ≡ Jets.literalTotalSecondVariation
          (Terminal.TerminalBidi.literalVariation
            (Terminal.bidi terminal))

    -- Second equality: the same projected energy is the projected quadratic
    -- form.  Keeping this equality explicit prevents an ambient/projected
    -- carrier mismatch from being hidden in the middle.
    projectedEnergyIsProjectedQuadratic :
      Operator.physicalEnergy quadratic
        (Physical.decodePhysicalSU2
          (Projector.physicalCoordinateProject
            Mask
            (Physical.encodePhysicalSU2
              (Terminal.TerminalBidi.literalField
                (Terminal.bidi terminal)))))
      ≡ Projected.projectedHamiltonianQuadratic
          (Projected.coerciveProjectedHamiltonian
            (projectedCoercivePackage quadratic matrixSymmetric))
          (Physical.encodePhysicalSU2
            (Terminal.TerminalBidi.literalField
              (Terminal.bidi terminal)))

open P408WilsonProjectedHamiltonianBidi public

------------------------------------------------------------------------
-- Shared middle: transfer cost = projected Hamiltonian quadratic energy.
------------------------------------------------------------------------

projectedHamiltonianMiddleIdentity :
  ∀ {Mask : Projected.PhysicalCoordinateMask}
    {Multiplier ConstraintIndex : Set}
    (data : P408WilsonProjectedHamiltonianBidi
      Mask Multiplier ConstraintIndex) →
  Terminal.TerminalBidi.transferFeatureCost
    (Terminal.TerminalBidi.square (Terminal.bidi (terminal data)))
  ≡ Projected.projectedHamiltonianQuadratic
      (Projected.coerciveProjectedHamiltonian
        (projectedCoercivePackage (quadratic data)
          (matrixSymmetric data)))
      (Physical.encodePhysicalSU2
        (Terminal.TerminalBidi.literalField (Terminal.bidi (terminal data))))
projectedHamiltonianMiddleIdentity data =
  trans
    (Terminal.terminalConsumerMiddleIdentity (terminal data))
    (trans
      (sym (projectedEnergyIsLiteral data))
      (projectedEnergyIsProjectedQuadratic data))

------------------------------------------------------------------------
-- Forward edge: terminal physical producer -> shared projected middle.
------------------------------------------------------------------------

projectedHamiltonianForwardEdge :
  ∀ {Mask : Projected.PhysicalCoordinateMask}
    {Multiplier ConstraintIndex : Set}
    (data : P408WilsonProjectedHamiltonianBidi
      Mask Multiplier ConstraintIndex) →
  P33.p33PhysicalFloor
    * Physical.physicalSU2BondNormSq
        (Terminal.TerminalBidi.literalField (Terminal.bidi (terminal data)))
  ≤ Projected.projectedHamiltonianQuadratic
      (Projected.coerciveProjectedHamiltonian
        (projectedCoercivePackage (quadratic data)
          (matrixSymmetric data)))
      (Physical.encodePhysicalSU2
        (Terminal.TerminalBidi.literalField (Terminal.bidi (terminal data))))
projectedHamiltonianForwardEdge data =
  subst
    (λ value →
      P33.p33PhysicalFloor
      * Physical.physicalSU2BondNormSq
          (Terminal.TerminalBidi.literalField
            (Terminal.bidi (terminal data)))
      ≤ value)
    (sym (projectedHamiltonianMiddleIdentity data))
    (Terminal.terminalConsumerForwardEdge (terminal data))

------------------------------------------------------------------------
-- Backward edge: the projected domain consumer supplies the matrix floor.
------------------------------------------------------------------------

projectedHamiltonianBackwardEdge :
  ∀ {Mask : Projected.PhysicalCoordinateMask}
    {Multiplier ConstraintIndex : Set}
    (data : P408WilsonProjectedHamiltonianBidi
      Mask Multiplier ConstraintIndex) →
  P33.p33PhysicalFloor
    * Physical.physicalSU2CoordinateNormSq
        (Physical.encodePhysicalSU2
          (Terminal.TerminalBidi.literalField (Terminal.bidi (terminal data))))
  ≤ Projected.projectedHamiltonianQuadratic
      (Projected.coerciveProjectedHamiltonian
        (projectedCoercivePackage (quadratic data)
          (matrixSymmetric data)))
      (Physical.encodePhysicalSU2
        (Terminal.TerminalBidi.literalField (Terminal.bidi (terminal data))))
projectedHamiltonianBackwardEdge data =
  Projected.projectedP33FloorOnPhysicalDomain
    (projectedCoercivePackage (quadratic data) (matrixSymmetric data))
    (Physical.encodePhysicalSU2
      (Terminal.TerminalBidi.literalField (Terminal.bidi (terminal data))))
    (projectedDomain data)

------------------------------------------------------------------------
-- The normalized terminal-to-Hamiltonian weld.
------------------------------------------------------------------------

projectedHamiltonianBidiWeld :
  ∀ {Mask : Projected.PhysicalCoordinateMask}
    {Multiplier ConstraintIndex : Set}
    (data : P408WilsonProjectedHamiltonianBidi
      Mask Multiplier ConstraintIndex) →
  Terminal.TerminalBidi.transferFeatureCost
    (Terminal.TerminalBidi.square (Terminal.bidi (terminal data)))
  ≡ Projected.projectedHamiltonianQuadratic
      (Projected.coerciveProjectedHamiltonian
        (projectedCoercivePackage (quadratic data)
          (matrixSymmetric data)))
      (Physical.encodePhysicalSU2
        (Terminal.TerminalBidi.literalField (Terminal.bidi (terminal data))))
projectedHamiltonianBidiWeld = projectedHamiltonianMiddleIdentity

projectedHamiltonianBidiLevel : ProofLevel
projectedHamiltonianBidiLevel = conditional

