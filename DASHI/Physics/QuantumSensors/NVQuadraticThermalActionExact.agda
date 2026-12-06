module DASHI.Physics.QuantumSensors.NVQuadraticThermalActionExact where

-- Selected finite spin-one equilibrium source:
-- H(g)=D (||n||² I - nn^T)+g Q, with Q the existing Cartesian Tensor5.
-- For ||n||=1 this is the original axial ZFS matrix plus a real
-- traceless perturbation. No transverse magnetic, phonon, dipolar,
-- lattice elastic, optical pumping or environmental terms assumed.
-- Algebraic Taylor coefficients of log Tr exp(-beta H), not an
-- analytic error bound or calibrated material free energy.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer using (+_)
import Data.Rational as Rat
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)
import DASHI.Algebra.Quantum.FiniteQutrit as B
import DASHI.Physics.QuantumSensors.NVSpinOneAxialExact as NV
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
open B using (QutritBasis; ket0; ket1; ket2)

Matrix : Set
Matrix = QutritBasis → QutritBasis → ℚ

trace : Matrix → ℚ
trace m = m ket0 ket0 + m ket1 ket1 + m ket2 ket2

product : Matrix → Matrix → Matrix
product a b i j = a i ket0 * b ket0 j + a i ket1 * b ket1 j + a i ket2 * b ket2 j

delta : QutritBasis → QutritBasis → ℚ
delta ket0 ket0 = 1ℚ
delta ket1 ket1 = 1ℚ
delta ket2 ket2 = 1ℚ
delta _ _ = 0ℚ

record Axis : Set where
  constructor axis
  field x y z : ℚ
open Axis

at : Axis → QutritBasis → ℚ
at n ket0 = x n
at n ket1 = y n
at n ket2 = z n

axisNorm : Axis → ℚ
axisNorm n = H.square (x n) + H.square (y n) + H.square (z n)

axial : NV.AxialNV → Axis → Matrix
axial p n i j = NV.zeroFieldSplitting p * (axisNorm n * delta i j - at n i * at n j)

tensorMatrix : H.Tensor5 → Matrix
tensorMatrix (H.tensor a b d e f) ket0 ket0 = a
tensorMatrix (H.tensor a b d e f) ket1 ket1 = b
tensorMatrix (H.tensor a b d e f) ket2 ket2 = 0ℚ - a - b
tensorMatrix (H.tensor a b d e f) ket0 ket1 = d
tensorMatrix (H.tensor a b d e f) ket1 ket0 = d
tensorMatrix (H.tensor a b d e f) ket0 ket2 = e
tensorMatrix (H.tensor a b d e f) ket2 ket0 = e
tensorMatrix (H.tensor a b d e f) ket1 ket2 = f
tensorMatrix (H.tensor a b d e f) ket2 ket1 = f

q : H.Tensor5 → Axis → ℚ
q Q n = H.quadratic Q (x n) (y n) (z n)

q2 : H.Tensor5 → ℚ
q2 Q = H.frobenius Q Q

qSquareAlong : H.Tensor5 → Axis → ℚ
qSquareAlong Q n =
  H.square (apply ket0) + H.square (apply ket1) + H.square (apply ket2)
  where
  apply : QutritBasis → ℚ
  apply i = tensorMatrix Q i ket0 * x n + tensorMatrix Q i ket1 * y n + tensorMatrix Q i ket2 * z n

-- Coefficients of traces in g. Cyclic trace reduces the six words
-- with two axial and two perturbation factors to 4+2 classes.
t1 : NV.AxialNV → Axis → ℚ
t1 p n = trace (axial p n)

t20 : NV.AxialNV → Axis → ℚ
t20 p n = trace (product (axial p n) (axial p n))

t21 : NV.AxialNV → Axis → H.Tensor5 → ℚ
t21 p n Q = H.two * trace (product (axial p n) (tensorMatrix Q))

t22 : H.Tensor5 → ℚ
t22 Q = trace (product (tensorMatrix Q) (tensorMatrix Q))

t32 : NV.AxialNV → Axis → H.Tensor5 → ℚ
t32 p n Q = H.three * trace (product (axial p n) (product (tensorMatrix Q) (tensorMatrix Q)))

t42 : NV.AxialNV → Axis → H.Tensor5 → ℚ
t42 p n Q =
  H.four * trace (product (product (axial p n) (axial p n)) (product (tensorMatrix Q) (tensorMatrix Q))) +
  H.two * trace (product (product (axial p n) (tensorMatrix Q)) (product (axial p n) (tensorMatrix Q)))

t1Exact : (p : NV.AxialNV) (n : Axis) →
  t1 p n ≡ H.two * NV.zeroFieldSplitting p * axisNorm n
t1Exact (NV.axial-nv D g Bz) (axis x y z) = solve (D ∷ x ∷ y ∷ z ∷ [])

t20Exact : (p : NV.AxialNV) (n : Axis) →
  t20 p n ≡ H.two * H.square (NV.zeroFieldSplitting p) * H.square (axisNorm n)
t20Exact (NV.axial-nv D g Bz) (axis x y z) = solve (D ∷ x ∷ y ∷ z ∷ [])

t21Exact : (p : NV.AxialNV) (n : Axis) (Q : H.Tensor5) →
  t21 p n Q ≡ - (H.two * NV.zeroFieldSplitting p * q Q n)
t21Exact (NV.axial-nv D g Bz) (axis x y z) (H.tensor a b d e f) =
  solve (D ∷ x ∷ y ∷ z ∷ a ∷ b ∷ d ∷ e ∷ f ∷ [])

t22Exact : (Q : H.Tensor5) → t22 Q ≡ q2 Q
t22Exact (H.tensor a b d e f) = solve (a ∷ b ∷ d ∷ e ∷ f ∷ [])

t32Exact : (p : NV.AxialNV) (n : Axis) (Q : H.Tensor5) →
  t32 p n Q ≡ H.three * NV.zeroFieldSplitting p * (axisNorm n * q2 Q - qSquareAlong Q n)
t32Exact (NV.axial-nv D g Bz) (axis x y z) (H.tensor a b d e f) =
  solve (D ∷ x ∷ y ∷ z ∷ a ∷ b ∷ d ∷ e ∷ f ∷ [])

six : ℚ
six = (+ 6) Rat./ 1

t42Exact : (p : NV.AxialNV) (n : Axis) (Q : H.Tensor5) →
  t42 p n Q ≡ H.square (NV.zeroFieldSplitting p) *
    (six * H.square (axisNorm n) * q2 Q -
     H.eight * axisNorm n * qSquareAlong Q n + H.two * H.square (q Q n))
t42Exact (NV.axial-nv D g Bz) (axis x y z) (H.tensor a b d e f) =
  solve (D ∷ x ∷ y ∷ z ∷ a ∷ b ∷ d ∷ e ∷ f ∷ [])

-- For log(Tr exp(-beta H)/3), the fourth beta coefficient is
-- T4/72 - T1*T3/54 - T2²/72 + T1²*T2/54 - T1⁴/324.
-- T1 does not depend on g because Q is traceless. Here is its
-- exact g² coefficient, derived from the source trace operators.
r72 r54 r108 r36 : ℚ
r72 = (+ 1) Rat./ 72
r54 = (+ 1) Rat./ 54
r108 = (+ 1) Rat./ 108
r36 = (+ 1) Rat./ 36

logBeta4g2 : NV.AxialNV → Axis → H.Tensor5 → ℚ
logBeta4g2 p n Q =
  r72 * t42 p n Q -
  r54 * t1 p n * t32 p n Q -
  r72 * (H.two * t20 p n * t22 Q + H.square (t21 p n Q)) +
  r54 * H.square (t1 p n) * t22 Q

logCoefficientExact : (p : NV.AxialNV) (n : Axis) (Q : H.Tensor5) →
  logBeta4g2 p n Q ≡ - (H.square (NV.zeroFieldSplitting p) *
    (r108 * H.square (axisNorm n) * q2 Q + r36 * H.square (q Q n)))
logCoefficientExact p n Q
  rewrite t1Exact p n | t20Exact p n | t21Exact p n Q | t22Exact Q |
          t32Exact p n Q | t42Exact p n Q =
  solve (NV.zeroFieldSplitting p ∷ axisNorm n ∷ q2 Q ∷ qSquareAlong Q n ∷ q Q n ∷ [])

-- F=-beta^-1 log Z: the beta³g² coefficient reverses the sign.
freeEnergyBeta3g2 : NV.AxialNV → Axis → H.Tensor5 → ℚ
freeEnergyBeta3g2 p n Q = - logBeta4g2 p n Q

freeEnergyCoefficientExact : (p : NV.AxialNV) (n : Axis) (Q : H.Tensor5) →
  freeEnergyBeta3g2 p n Q ≡ H.square (NV.zeroFieldSplitting p) *
    (r108 * H.square (axisNorm n) * q2 Q + r36 * H.square (q Q n))
freeEnergyCoefficientExact p n Q rewrite logCoefficientExact p n Q =
  solve (NV.zeroFieldSplitting p ∷ axisNorm n ∷ q2 Q ∷ q Q n ∷ [])

-- Consequently the six original deformed directions have a positive
-- orientation-dependent coefficient proportional to sixEnergy Q t.
-- They are equal-length, so divide this expression by (1+t²)^2
-- for the unit-axis model. This is not an argument that an equilibrium
-- material minimizes over t at the max-min frame optimum.
sixThermal : NV.AxialNV → H.Tensor5 → ℚ → ℚ
sixThermal p Q t =
  H.square (NV.zeroFieldSplitting p) *
  (six * r108 * H.square (1ℚ + H.square t) * q2 Q + r36 * H.sixEnergy Q t)

sixThermalSplit : (p : NV.AxialNV) (Q : H.Tensor5) (t : ℚ) →
  sixThermal p Q t ≡ H.square (NV.zeroFieldSplitting p) *
    (six * r108 * H.square (1ℚ + H.square t) * q2 Q +
     r36 * (H.diagWeight t * H.diagonalEnergy Q + H.offWeight t * H.offEnergy Q))
sixThermalSplit p Q t rewrite H.sixEnergySplit Q t = refl
