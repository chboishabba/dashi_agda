module DASHI.Physics.QuantumSensors.NVConstitutiveCovarianceReadoutExact where

-- Same selected harmonic Hessian -> covariance -> actual paired axial
-- receiver. The covariance is a classical equilibrium model only:
-- no claim of thermal optical equilibrium, measured noise, or device
-- sensitivity. Cross terms with magnetic disturbances are retained.
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (trans)
import DASHI.Physics.QuantumSensors.GoldenCoupledConstitutiveRelaxationExact as M
import DASHI.Physics.QuantumSensors.NVJointAxialTensorReadoutExact as J
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Physics.YangMills.BalabanConstructiveRationalMatrixInverseExact as Mat

record Sensitivity : Set where
  constructor sensitivity
  field
    magnetic physical internal : ℚ
open Sensitivity public

-- Model covariance numerator: det(K) times the harmonic covariance.
-- theta denotes k_B T in the same energy units; bVar, bE and bW
-- are independently supplied magnetic covariance numerators.
record Noise : Set where
  constructor noise
  field
    theta bVar bE bW : ℚ
open Noise public

materialBilinear : M.Moduli → Noise → Sensitivity → Sensitivity → ℚ
materialBilinear (M.moduli a g b) n s t =
  theta n * (b * physical s * physical t +
    a * internal s * internal t -
    g * (physical s * internal t + internal s * physical t)) +
  bVar n * magnetic s * magnetic t +
  bE n * (magnetic s * physical t + physical s * magnetic t) +
  bW n * (magnetic s * internal t + internal s * magnetic t)

sumSensitivity diffSensitivity : Sensitivity → Sensitivity → Sensitivity
sumSensitivity (sensitivity a b c) (sensitivity d e f) =
  sensitivity (J.half * (a + d)) (J.half * (b + e)) (J.half * (c + f))
diffSensitivity (sensitivity a b c) (sensitivity d e f) =
  sensitivity (J.half * (a - d)) (J.half * (b - e)) (J.half * (c - f))

receiverCovariance : M.Moduli → Noise → Sensitivity → Sensitivity → Mat.RationalMatrix J.Branch
receiverCovariance m n p q = J.covariance
  (materialBilinear m n p p) (materialBilinear m n q q)
  (materialBilinear m n p q)

-- Use the existing paired covariance push, not a second filter.
oddVariance : (m : M.Moduli) (n : Noise) (p q : Sensitivity) →
  J.push (receiverCovariance m n p q) J.oddChannel J.oddChannel ≡
  materialBilinear m n (diffSensitivity p q) (diffSensitivity p q)
oddVariance (M.moduli a g b) (noise t v x y)
  (sensitivity p e w) (sensitivity q f z) =
  solve (a ∷ g ∷ b ∷ t ∷ v ∷ x ∷ y ∷ p ∷ e ∷ w ∷ q ∷ f ∷ z ∷ [])

evenVariance : (m : M.Moduli) (n : Noise) (p q : Sensitivity) →
  J.push (receiverCovariance m n p q) J.evenChannel J.evenChannel ≡
  materialBilinear m n (sumSensitivity p q) (sumSensitivity p q)
evenVariance (M.moduli a g b) (noise t v x y)
  (sensitivity p e w) (sensitivity q f z) =
  solve (a ∷ g ∷ b ∷ t ∷ v ∷ x ∷ y ∷ p ∷ e ∷ w ∷ q ∷ f ∷ z ∷ [])

crossCovariance : (m : M.Moduli) (n : Noise) (p q : Sensitivity) →
  J.push (receiverCovariance m n p q) J.oddChannel J.evenChannel ≡
  materialBilinear m n (diffSensitivity p q) (sumSensitivity p q)
crossCovariance (M.moduli a g b) (noise t v x y)
  (sensitivity p e w) (sensitivity q f z) =
  solve (a ∷ g ∷ b ∷ t ∷ v ∷ x ∷ y ∷ p ∷ e ∷ w ∷ q ∷ f ∷ z ∷ [])

-- Ideal labelled Zeeman readout: shared material coupling cancels
-- even with magnetic/material cross-correlation. The cross covariance
-- itself remains present; it is not silently set to zero.
idealPlus idealMinus : ℚ → ℚ → ℚ → Sensitivity
idealPlus gamma a b = sensitivity gamma a b
idealMinus gamma a b = sensitivity (- gamma) a b

idealOdd : (m : M.Moduli) (n : Noise) (gamma e w : ℚ) →
  J.push (receiverCovariance m n (idealPlus gamma e w) (idealMinus gamma e w))
    J.oddChannel J.oddChannel ≡ bVar n * H.square gamma
idealOdd (M.moduli a g b) (noise t v x y) gamma e w =
  solve (a ∷ g ∷ b ∷ t ∷ v ∷ x ∷ y ∷ gamma ∷ e ∷ w ∷ [])

idealEven : (m : M.Moduli) (n : Noise) (gamma e w : ℚ) →
  J.push (receiverCovariance m n (idealPlus gamma e w) (idealMinus gamma e w))
    J.evenChannel J.evenChannel ≡
    theta n * (M.phason m * H.square e + M.phonon m * H.square w -
      H.two * M.coupling m * e * w)
idealEven (M.moduli a g b) (noise t v x y) gamma e w =
  solve (a ∷ g ∷ b ∷ t ∷ v ∷ x ∷ y ∷ gamma ∷ e ∷ w ∷ [])

idealCross : (m : M.Moduli) (n : Noise) (gamma e w : ℚ) →
  J.push (receiverCovariance m n (idealPlus gamma e w) (idealMinus gamma e w))
    J.oddChannel J.evenChannel ≡ gamma * (bE n * e + bW n * w)
idealCross (M.moduli a g b) (noise t v x y) gamma e w =
  solve (a ∷ g ∷ b ∷ t ∷ v ∷ x ∷ y ∷ gamma ∷ e ∷ w ∷ [])

-- Difference-channel material leakage for unequal branch couplings,
-- in the absence of magnetic fluctuations. Actual calibration supplies
-- the two differences; this is not a new phenomenological noise floor.
mismatchLeakage : (m : M.Moduli) (theta gamma e w f z : ℚ) →
  J.push (receiverCovariance m (noise theta 0ℚ 0ℚ 0ℚ)
    (sensitivity gamma e w) (sensitivity (- gamma) f z))
    J.oddChannel J.oddChannel ≡
  J.quarter * theta * (M.phason m * H.square (e - f) +
    M.phonon m * H.square (w - z) -
    H.two * M.coupling m * (e - f) * (w - z))
mismatchLeakage (M.moduli a g b) theta gamma e w f z =
  solve (a ∷ g ∷ b ∷ theta ∷ gamma ∷ e ∷ w ∷ f ∷ z ∷ [])
