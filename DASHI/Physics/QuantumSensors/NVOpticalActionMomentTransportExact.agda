module DASHI.Physics.QuantumSensors.NVOpticalActionMomentTransportExact where

-- The actual NV spin matrix and original optical detector are reused.
-- Exact finite Hamiltonian moments and affine fluorescence, not a
-- device-specific pulse, linewidth, relaxation or population prediction.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Physics.QuantumSensors.NVSpinOneAxialExact as NV
import DASHI.Physics.QuantumSensors.NVFiniteResonanceReadoutExact as R
import DASHI.Physics.QuantumSensors.NVOpticalPhotonReadoutExact as O
import DASHI.Algebra.Quantum.FiniteQutrit as B

trace : NV.AxialNV → H.Transverse → ℚ
trace p t = H.realEntry p t B.ket0 B.ket0 + H.realEntry p t B.ket1 B.ket1
  + H.realEntry p t B.ket2 B.ket2

traceExact : (p : NV.AxialNV) (t : H.Transverse) →
  trace p t ≡ H.two * NV.zeroFieldSplitting p
traceExact (NV.axial-nv d g b) t = solve (d ∷ g ∷ b ∷ [])

-- For a Hermitian matrix Tr(H²) is the sum of squared moduli
-- of all entries. The basis is the original m=+1,0,-1 basis.
normEntry : NV.AxialNV → H.Transverse → B.QutritBasis → B.QutritBasis → ℚ
normEntry p t i j = H.square (H.realEntry p t i j) + H.square (H.imagEntry t i j)

traceSquare : NV.AxialNV → H.Transverse → ℚ
traceSquare p t =
  normEntry p t B.ket0 B.ket0 + normEntry p t B.ket0 B.ket1 + normEntry p t B.ket0 B.ket2 +
  normEntry p t B.ket1 B.ket0 + normEntry p t B.ket1 B.ket1 + normEntry p t B.ket1 B.ket2 +
  normEntry p t B.ket2 B.ket0 + normEntry p t B.ket2 B.ket1 + normEntry p t B.ket2 B.ket2

traceSquareExact : (p : NV.AxialNV) (t : H.Transverse) →
  traceSquare p t ≡ H.two * H.square (NV.zeroFieldSplitting p)
    + H.two * H.square (NV.gyromagneticRatio p * NV.axialMagneticField p)
    + H.four * (H.square (H.u t) + H.square (H.v t))
    + H.two * (H.square (H.e t) + H.square (H.f t))
traceSquareExact (NV.axial-nv d g b) (H.transverse u v e f) =
  solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ [])

-- Original optical means are affine in the retained population.
contrast : O.OpticalDetector → ℚ
contrast d = O.brightCount d - O.darkCount d

affinePhoton : (d : O.OpticalDetector) (p : ℚ) →
  O.expectedCount d (O.canonicalPopulation p) ≡
  O.darkCount d + O.backgroundCount d + p * contrast d
affinePhoton (O.optical-detector b d k ref) p = solve (b ∷ d ∷ k ∷ ref ∷ p ∷ [])

differencePhoton : (d : O.OpticalDetector) (p q : ℚ) →
  O.expectedCount d (O.canonicalPopulation p) - O.expectedCount d (O.canonicalPopulation q)
  ≡ (p - q) * contrast d
differencePhoton (O.optical-detector b d k ref) p q =
  solve (b ∷ d ∷ k ∷ ref ∷ p ∷ q ∷ [])

-- Consume the actual preparation/readout law, not an assumed direct
-- equality of magnetic energy and optical intensity.
predictedPopulation : O.OpticalNVTransfer → R.FiniteResonance → ℚ
predictedPopulation t r = O.p0 (O.populationFromResonance t (R.predictODMR r))

populationAffine : (d : O.OpticalDetector) (p : O.PopulationReadout) →
  O.expectedCount d p ≡ O.darkCount d + O.backgroundCount d + O.p0 p * contrast d
populationAffine (O.optical-detector b d k ref) (O.population-readout p q norm) =
  trans (rearrange b d k p q)
    (trans (cong (λ x → x * d + p * (b - d) + k) norm)
      (solve (b ∷ d ∷ k ∷ p ∷ [])))
  where
  rearrange : (b d k p q : ℚ) →
    p * b + q * d + k ≡ (p + q) * d + p * (b - d) + k
  rearrange b d k p q = solve (b ∷ d ∷ k ∷ p ∷ q ∷ [])

originalPredictionAffine : (t : O.OpticalNVTransfer) (r : R.FiniteResonance) →
  O.predictPhotonMean t (R.predictODMR r) ≡
  O.darkCount (O.detector t) + O.backgroundCount (O.detector t)
    + predictedPopulation t r * contrast (O.detector t)
originalPredictionAffine t r =
  populationAffine (O.detector t) (O.populationFromResonance t (R.predictODMR r))
