module DASHI.Physics.QuantumSensors.NVTransversePreparationExact where

-- Actual full transverse Hamiltonian from NVGoldenQuadraticActionExact.
-- Selected rational short-step state preparation: normalized Euler ray
-- (I - i tau H)|m=0>. This is NOT exact exp(-i tau H), nor a calibrated
-- pulse or optical relaxation model. Squared moduli and photon means
-- are exact for this chosen finite preparation.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Physics.QuantumSensors.NVSpinOneAxialExact as NV
import DASHI.Physics.QuantumSensors.NVOpticalPhotonReadoutExact as O
import DASHI.Physics.QuantumSensors.NVOpticalActionMomentTransportExact as M
import DASHI.Algebra.Quantum.FiniteQutrit as B

record Cℚ : Set where
  constructor complex
  field
    real imag : ℚ
open Cℚ public

modulusSquared : Cℚ → ℚ
modulusSquared (complex a b) = H.square a + H.square b

delta0 : B.QutritBasis → ℚ
delta0 B.ket0 = 0ℚ
delta0 B.ket1 = 1ℚ
delta0 B.ket2 = 0ℚ

-- Literal Hamiltonian column, including the original m=0 convention.
amplitude : NV.AxialNV → H.Transverse → ℚ → B.QutritBasis → Cℚ
amplitude p t τ i = complex
  (delta0 i + τ * H.imagEntry t i B.ket1)
  (- (τ * H.realEntry p t i B.ket1))

neutralModulus : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) →
  modulusSquared (amplitude p t τ B.ket1) ≡ 1ℚ
neutralModulus (NV.axial-nv d g b) (H.transverse u v e f) τ = solve (τ ∷ [])

sideModulus : H.Transverse → ℚ → ℚ
sideModulus t τ = H.square τ * (H.square (H.u t) + H.square (H.v t))

plusModulus : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) →
  modulusSquared (amplitude p t τ B.ket0) ≡ sideModulus t τ
plusModulus (NV.axial-nv d g b) (H.transverse u v e f) τ =
  solve (u ∷ v ∷ τ ∷ [])

minusModulus : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) →
  modulusSquared (amplitude p t τ B.ket2) ≡ sideModulus t τ
minusModulus (NV.axial-nv d g b) (H.transverse u v e f) τ =
  solve (u ∷ v ∷ τ ∷ [])

rayNorm : NV.AxialNV → H.Transverse → ℚ → ℚ
rayNorm p t τ = modulusSquared (amplitude p t τ B.ket0) +
  modulusSquared (amplitude p t τ B.ket1) +
  modulusSquared (amplitude p t τ B.ket2)

rayNormExact : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) →
  rayNorm p t τ ≡ 1ℚ + H.two * sideModulus t τ
rayNormExact p t τ
  rewrite plusModulus p t τ | neutralModulus p t τ | minusModulus p t τ =
  solve (sideModulus t τ ∷ [])

-- Normalization is an explicit exact reciprocal, not a fabricated
-- population. Any admitted reciprocal gives the same cleared law.
record Normalizer (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) : Set where
  constructor normalized
  field
    inverse : ℚ
    inverseLaw : inverse * rayNorm p t τ ≡ 1ℚ
open Normalizer

population : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) →
  Normalizer p t τ → O.PopulationReadout
population p t τ n = O.canonicalPopulation (inverse n)

populationFromActualColumn : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ)
  (n : Normalizer p t τ) →
  O.p0 (population p t τ n) ≡ inverse n * modulusSquared (amplitude p t τ B.ket1)
populationFromActualColumn p t τ n rewrite neutralModulus p t τ =
  solve (inverse n ∷ [])

photonMean : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) →
  Normalizer p t τ → O.OpticalDetector → ℚ
photonMean p t τ n det = O.expectedCount det (population p t τ n)

photonAffine : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ)
  (n : Normalizer p t τ) (det : O.OpticalDetector) →
  photonMean p t τ n det ≡ O.darkCount det + O.backgroundCount det + inverse n * M.contrast det
photonAffine p t τ n det = M.affinePhoton det (inverse n)

-- A reciprocal-free fluorescence identity that binds the actual
-- Hamiltonian norm to the source optical detector contrast.
clearedPhoton : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ)
  (n : Normalizer p t τ) (det : O.OpticalDetector) →
  (photonMean p t τ n det - (O.darkCount det + O.backgroundCount det)) *
    rayNorm p t τ ≡ M.contrast det
clearedPhoton p t τ n det rewrite photonAffine p t τ n det =
  trans (rearrange (O.darkCount det) (O.backgroundCount det)
    (inverse n) (M.contrast det) (rayNorm p t τ))
    (trans (cong (λ k → k * M.contrast det) (inverseLaw n))
      (solve (M.contrast det ∷ [])))
  where
  rearrange : (d b r c z : ℚ) →
    (d + b + r * c - (d + b)) * z ≡ (r * z) * c
  rearrange d b r c z = solve (d ∷ b ∷ r ∷ c ∷ z ∷ [])
