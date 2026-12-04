module DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact where

-- Original axial spin-one owner + original diamond axes. Classical
-- spin-one matrix, trace-free quadrupole and finite frame reconstruction.
-- Rational coefficients are effective amplitudes, not measured constants.
-- This pays the algebraic action and observer; optical calibration and
-- the identification of material free energy with observation score remain
-- distinct physical obligations.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer using (+_)
import Data.Rational as Rat
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)
import DASHI.Algebra.Quantum.FiniteQutrit as B
import DASHI.Physics.QuantumSensors.NVSpinOneAxialExact as NV
import DASHI.Mathematics.Symmetry.DiamondTernary111AxisBridgeExact as D
import DASHI.Mathematics.Symmetry.DiamondNVFourAxisPermutationExact as Ax

third : ℚ
third = (+ 1) Rat./ 3

two three four eight : ℚ
two = (+ 2) Rat./ 1
three = (+ 3) Rat./ 1
four = (+ 4) Rat./ 1
eight = (+ 8) Rat./ 1

-- Hermitian extension in the ORIGINAL m=+1,0,-1 basis.
-- u,v are gamma Bx/sqrt(2), gamma By/sqrt(2);
-- e,f are transverse rank-two strain coefficients.
record Transverse : Set where
  constructor transverse
  field
    u v e f : ℚ
open Transverse public

realEntry : NV.AxialNV → Transverse → B.QutritBasis → B.QutritBasis → ℚ
realEntry p t B.ket0 B.ket0 = NV.matrixEntry p B.ket0 B.ket0
realEntry p t B.ket1 B.ket1 = NV.matrixEntry p B.ket1 B.ket1
realEntry p t B.ket2 B.ket2 = NV.matrixEntry p B.ket2 B.ket2
realEntry p t B.ket0 B.ket1 = u t
realEntry p t B.ket1 B.ket0 = u t
realEntry p t B.ket1 B.ket2 = u t
realEntry p t B.ket2 B.ket1 = u t
realEntry p t B.ket0 B.ket2 = e t
realEntry p t B.ket2 B.ket0 = e t

imagEntry : Transverse → B.QutritBasis → B.QutritBasis → ℚ
imagEntry t B.ket0 B.ket1 = - v t
imagEntry t B.ket1 B.ket0 = v t
imagEntry t B.ket1 B.ket2 = - v t
imagEntry t B.ket2 B.ket1 = v t
imagEntry t B.ket0 B.ket2 = - f t
imagEntry t B.ket2 B.ket0 = f t
imagEntry t _ _ = 0ℚ

realSymmetric : (p : NV.AxialNV) (t : Transverse) (i j : B.QutritBasis) →
  realEntry p t i j ≡ realEntry p t j i
realSymmetric p t B.ket0 B.ket0 = refl
realSymmetric p t B.ket0 B.ket1 = refl
realSymmetric p t B.ket0 B.ket2 = refl
realSymmetric p t B.ket1 B.ket0 = refl
realSymmetric p t B.ket1 B.ket1 = refl
realSymmetric p t B.ket1 B.ket2 = refl
realSymmetric p t B.ket2 B.ket0 = refl
realSymmetric p t B.ket2 B.ket1 = refl
realSymmetric p t B.ket2 B.ket2 = refl

imagAntisymmetric : (t : Transverse) (i j : B.QutritBasis) →
  imagEntry t i j + imagEntry t j i ≡ 0ℚ
imagAntisymmetric (transverse u v e f) B.ket0 B.ket0 = refl
imagAntisymmetric (transverse u v e f) B.ket0 B.ket1 = solve (u ∷ v ∷ e ∷ f ∷ [])
imagAntisymmetric (transverse u v e f) B.ket0 B.ket2 = solve (u ∷ v ∷ e ∷ f ∷ [])
imagAntisymmetric (transverse u v e f) B.ket1 B.ket0 = solve (u ∷ v ∷ e ∷ f ∷ [])
imagAntisymmetric (transverse u v e f) B.ket1 B.ket1 = refl
imagAntisymmetric (transverse u v e f) B.ket1 B.ket2 = solve (u ∷ v ∷ e ∷ f ∷ [])
imagAntisymmetric (transverse u v e f) B.ket2 B.ket0 = solve (u ∷ v ∷ e ∷ f ∷ [])
imagAntisymmetric (transverse u v e f) B.ket2 B.ket1 = solve (u ∷ v ∷ e ∷ f ∷ [])
imagAntisymmetric (transverse u v e f) B.ket2 B.ket2 = refl

noTransverse : Transverse
noTransverse = transverse 0ℚ 0ℚ 0ℚ 0ℚ

originalAxialRestriction : (p : NV.AxialNV) (i j : B.QutritBasis) →
  realEntry p noTransverse i j ≡ NV.matrixEntry p i j
originalAxialRestriction p B.ket0 B.ket0 = refl
originalAxialRestriction p B.ket0 B.ket1 = refl
originalAxialRestriction p B.ket0 B.ket2 = refl
originalAxialRestriction p B.ket1 B.ket0 = refl
originalAxialRestriction p B.ket1 B.ket1 = refl
originalAxialRestriction p B.ket1 B.ket2 = refl
originalAxialRestriction p B.ket2 B.ket0 = refl
originalAxialRestriction p B.ket2 B.ket1 = refl
originalAxialRestriction p B.ket2 B.ket2 = refl

-- Real Cartesian spin-one quadrupole, independently typed from the
-- magnetic m-label representation. The diagonal trace is identically zero.
record Tensor5 : Set where
  constructor tensor
  field
    a b d e f : ℚ

square : ℚ → ℚ
square x = x * x

quadratic : Tensor5 → ℚ → ℚ → ℚ → ℚ
quadratic (tensor a b d e f) x y z =
  a * square x + b * square y + (0ℚ - a - b) * square z
  + two * (d * x * y + e * x * z + f * y * z)

signValue : D.Sign → ℚ
signValue D.plus = 1ℚ
signValue D.minus = - 1ℚ

-- Unit-axis quadratic readout computed from the actual native [111] line.
observe : Tensor5 → Ax.Axis → ℚ
observe q axis with D.representative axis
... | D.corner x y z =
  third * quadratic q (signValue x) (signValue y) (signValue z)

offXY : Tensor5 → ℚ
offXY (tensor a b d e f) = d
offXZ : Tensor5 → ℚ
offXZ (tensor a b d e f) = e
offYZ : Tensor5 → ℚ
offYZ (tensor a b d e f) = f

-- Exact reconstruction without a division obligation: three times
-- the signed four-observation sum equals eight times each component.
recoverXY : (q : Tensor5) →
  three * (observe q Ax.aaa - observe q Ax.abb - observe q Ax.bab + observe q Ax.bba)
  ≡ eight * offXY q
recoverXY (tensor a b d e f) = solve (a ∷ b ∷ d ∷ e ∷ f ∷ [])

recoverXZ : (q : Tensor5) →
  three * (observe q Ax.aaa - observe q Ax.abb + observe q Ax.bab - observe q Ax.bba)
  ≡ eight * offXZ q
recoverXZ (tensor a b d e f) = solve (a ∷ b ∷ d ∷ e ∷ f ∷ [])

recoverYZ : (q : Tensor5) →
  three * (observe q Ax.aaa + observe q Ax.abb - observe q Ax.bab - observe q Ax.bba)
  ≡ eight * offYZ q
recoverYZ (tensor a b d e f) = solve (a ∷ b ∷ d ∷ e ∷ f ∷ [])

observationSumZero : (q : Tensor5) →
  observe q Ax.aaa + observe q Ax.abb + observe q Ax.bab + observe q Ax.bba ≡ 0ℚ
observationSumZero (tensor a b d e f) = solve (a ∷ b ∷ d ∷ e ∷ f ∷ [])

diagonalInvisible : (a b d e f : ℚ) (axis : Ax.Axis) →
  observe (tensor a b d e f) axis ≡ observe (tensor 0ℚ 0ℚ d e f) axis
diagonalInvisible a b d e f Ax.aaa = solve (a ∷ b ∷ d ∷ e ∷ f ∷ [])
diagonalInvisible a b d e f Ax.abb = solve (a ∷ b ∷ d ∷ e ∷ f ∷ [])
diagonalInvisible a b d e f Ax.bab = solve (a ∷ b ∷ d ∷ e ∷ f ∷ [])
diagonalInvisible a b d e f Ax.bba = solve (a ∷ b ∷ d ∷ e ∷ f ∷ [])

-- The ZFS operator on the real Cartesian spin-one chart is
-- D(I - vv^T/3); its traceless part is a literal tensor5.
axialTensor : NV.AxialNV → Ax.Axis → Tensor5
axialTensor p axis with D.representative axis
... | D.corner x y z = tensor 0ℚ 0ℚ
  (0ℚ - NV.zeroFieldSplitting p * third * signValue x * signValue y)
  (0ℚ - NV.zeroFieldSplitting p * third * signValue x * signValue z)
  (0ℚ - NV.zeroFieldSplitting p * third * signValue y * signValue z)

frobenius : Tensor5 → Tensor5 → ℚ
frobenius (tensor a b d e f) (tensor A B D E F) =
  a * A + b * B + (0ℚ - a - b) * (0ℚ - A - B)
  + two * (d * D + e * E + f * F)

-- Actual zero-field splitting coefficient from the original axial model.
-- This is the coupling of a traceless perturbation to the axial tensor,
-- not an assumption that an ODMR intensity equals that coupling.
actionReadout : (p : NV.AxialNV) (q : Tensor5) (axis : Ax.Axis) →
  frobenius q (axialTensor p axis) ≡ 0ℚ - NV.zeroFieldSplitting p * observe q axis
actionReadout (NV.axial-nv z gamma bfield) (tensor a b d e f) Ax.aaa = solve (z ∷ gamma ∷ bfield ∷ a ∷ b ∷ d ∷ e ∷ f ∷ [])
actionReadout (NV.axial-nv z gamma bfield) (tensor a b d e f) Ax.abb = solve (z ∷ gamma ∷ bfield ∷ a ∷ b ∷ d ∷ e ∷ f ∷ [])
actionReadout (NV.axial-nv z gamma bfield) (tensor a b d e f) Ax.bab = solve (z ∷ gamma ∷ bfield ∷ a ∷ b ∷ d ∷ e ∷ f ∷ [])
actionReadout (NV.axial-nv z gamma bfield) (tensor a b d e f) Ax.bba = solve (z ∷ gamma ∷ bfield ∷ a ∷ b ∷ d ∷ e ∷ f ∷ [])

-- Six golden-deformable lines. Work with homogeneous quadratic
-- observations (numerators), so the proof is rational even before
-- the original golden algebraic field is adjoined.
sixEnergy : Tensor5 → ℚ → ℚ
sixEnergy q t =
  square (quadratic q 1ℚ t 0ℚ) +
  square (quadratic q (- 1ℚ) t 0ℚ) +
  square (quadratic q 0ℚ 1ℚ t) +
  square (quadratic q 0ℚ (- 1ℚ) t) +
  square (quadratic q t 0ℚ 1ℚ) +
  square (quadratic q t 0ℚ (- 1ℚ))

diagonalEnergy : Tensor5 → ℚ
diagonalEnergy (tensor a b d e f) = square a + square b + square (a + b)

offEnergy : Tensor5 → ℚ
offEnergy (tensor a b d e f) = two * (square d + square e + square f)

diagWeight : ℚ → ℚ
diagWeight t = two * (1ℚ + square (square t) - square t)

offWeight : ℚ → ℚ
offWeight t = four * square t

-- Dividing by (1+t^2)^2 recovers the frame eigenvalues in the
-- prior golden observer; no analytic square roots in this identity.
sixEnergySplit : (q : Tensor5) (t : ℚ) →
  sixEnergy q t ≡ diagWeight t * diagonalEnergy q + offWeight t * offEnergy q
sixEnergySplit (tensor a b d e f) t = solve (a ∷ b ∷ d ∷ e ∷ f ∷ t ∷ [])

isotropyPolynomial : (t : ℚ) →
  diagWeight t - offWeight t ≡
  two * ((square t - t - 1ℚ) * (square t + t - 1ℚ))
isotropyPolynomial t = solve (t ∷ [])
