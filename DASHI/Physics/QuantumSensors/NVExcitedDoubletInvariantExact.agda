module DASHI.Physics.QuantumSensors.NVExcitedDoubletInvariantExact where

-- Selected excited doublet of the original transverse NV Hamiltonian,
-- with transverse magnetic mixing to m_s=0 switched off. This is a
-- laboratory spectroscopy invariant, not a detector sensitivity model.
-- The trace and determinant of a Hermitian 2x2 matrix are classical.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)
import DASHI.Algebra.Quantum.FiniteQutrit as B
import DASHI.Physics.QuantumSensors.NVSpinOneAxialExact as NV
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Physics.QuantumSensors.NVJointAxialTensorReadoutExact as J

-- Keep original e,f entries and remove u,v only.
strain : ℚ → ℚ → H.Transverse
strain e f = H.transverse 0ℚ 0ℚ e f

centre : NV.AxialNV → ℚ
centre = NV.zeroFieldSplitting

zeeman : NV.AxialNV → ℚ
zeeman p = NV.gyromagneticRatio p * NV.axialMagneticField p

doubletTrace : NV.AxialNV → ℚ → ℚ → ℚ
doubletTrace p e f =
  H.realEntry p (strain e f) B.ket0 B.ket0 +
  H.realEntry p (strain e f) B.ket2 B.ket2

doubletDet : NV.AxialNV → ℚ → ℚ → ℚ
doubletDet p e f =
  H.realEntry p (strain e f) B.ket0 B.ket0 *
  H.realEntry p (strain e f) B.ket2 B.ket2 -
  (H.square (H.realEntry p (strain e f) B.ket0 B.ket2) +
   H.square (H.imagEntry (strain e f) B.ket0 B.ket2))

traceExact : (p : NV.AxialNV) (e f : ℚ) →
  doubletTrace p e f ≡ H.two * centre p
traceExact (NV.axial-nv d g b) e f = solve (d ∷ g ∷ b ∷ e ∷ f ∷ [])

detExact : (p : NV.AxialNV) (e f : ℚ) →
  doubletDet p e f ≡ H.square (centre p) -
    (H.square (zeeman p) + H.square e + H.square f)
detExact (NV.axial-nv d g b) e f = solve (d ∷ g ∷ b ∷ e ∷ f ∷ [])

discriminant : NV.AxialNV → ℚ → ℚ → ℚ
discriminant p e f = H.square (doubletTrace p e f) - H.four * doubletDet p e f

discriminantExact : (p : NV.AxialNV) (e f : ℚ) →
  discriminant p e f ≡ H.four *
    (H.square (zeeman p) + H.square e + H.square f)
discriminantExact (NV.axial-nv d g b) e f =
  solve (d ∷ g ∷ b ∷ e ∷ f ∷ [])

-- Polynomial equality of unordered excited-level spectra. This
-- exhibits a real ambiguity: pure magnetic splitting and pure strain
-- can have the same trace/determinant in this reduced Hamiltonian.
magneticStrainTraceCollision : (d s : ℚ) →
  doubletTrace (NV.axial-nv d H.two s) 0ℚ 0ℚ ≡
  doubletTrace (NV.axial-nv d H.two 0ℚ) (H.two * s) 0ℚ
magneticStrainTraceCollision d s = solve (d ∷ s ∷ [])

magneticStrainDetCollision : (d s : ℚ) →
  doubletDet (NV.axial-nv d H.two s) 0ℚ 0ℚ ≡
  doubletDet (NV.axial-nv d H.two 0ℚ) (H.two * s) 0ℚ
magneticStrainDetCollision d s = solve (d ∷ s ∷ [])

-- No claim of equality of eigenvectors or optical transitions.
-- Independent laboratory preparation or calibration can distinguish them.
