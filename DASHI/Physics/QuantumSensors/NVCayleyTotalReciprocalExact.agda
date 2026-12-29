module DASHI.Physics.QuantumSensors.NVCayleyTotalReciprocalExact where

-- Cauchy-Binet for the selected Hermitian 3x3 matrix:
-- |det(I+iτH)|²=det(I+τ²H*H)=1+τ²||H||F²+
-- τ⁴||adj H||F²+τ⁶|det H|². The rational ring identity uses
-- the original literal entries, not a supplied eigenvalue certificate.
-- Reuse the existing Balaban positive reciprocal and SOS order owners.
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; Positive; positive)
import Data.Rational.Properties as R
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans)
import DASHI.Algebra.Quantum.FiniteQutrit as B
import DASHI.Physics.QuantumSensors.NVSpinOneAxialExact as NV
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Physics.QuantumSensors.NVTransversePreparationExact as Q
import DASHI.Physics.QuantumSensors.NVCayleyFullHamiltonianStepExact as C
import DASHI.Physics.YangMills.BalabanBoolean4BlockPoincareExact as SOS
import DASHI.Physics.YangMills.BalabanClayGate4RationalPositiveMassReciprocalExact as Inv
import DASHI.Physics.QuantumSensors.NVFiveLevelSourceSteadyAndHistoryExact as O
import DASHI.Physics.QuantumSensors.NVFiveLevelOpticalMasterExact as P

minorTerms : NV.AxialNV → H.Transverse → ℚ → List ℚ
minorTerms p t τ =
  (τ * Q.real (C.hamiltonian p t B.ket0 B.ket0)) ∷
  (τ * Q.real (C.hamiltonian p t B.ket0 B.ket1)) ∷
  (τ * Q.real (C.hamiltonian p t B.ket0 B.ket2)) ∷
  (τ * Q.real (C.hamiltonian p t B.ket1 B.ket0)) ∷
  (τ * Q.real (C.hamiltonian p t B.ket1 B.ket1)) ∷
  (τ * Q.real (C.hamiltonian p t B.ket1 B.ket2)) ∷
  (τ * Q.real (C.hamiltonian p t B.ket2 B.ket0)) ∷
  (τ * Q.real (C.hamiltonian p t B.ket2 B.ket1)) ∷
  (τ * Q.real (C.hamiltonian p t B.ket2 B.ket2)) ∷
  (H.square τ * Q.real (C.adjugate (C.hamiltonian p t) B.ket0 B.ket0)) ∷
  (H.square τ * Q.real (C.adjugate (C.hamiltonian p t) B.ket0 B.ket1)) ∷
  (H.square τ * Q.real (C.adjugate (C.hamiltonian p t) B.ket0 B.ket2)) ∷
  (H.square τ * Q.real (C.adjugate (C.hamiltonian p t) B.ket1 B.ket0)) ∷
  (H.square τ * Q.real (C.adjugate (C.hamiltonian p t) B.ket1 B.ket1)) ∷
  (H.square τ * Q.real (C.adjugate (C.hamiltonian p t) B.ket1 B.ket2)) ∷
  (H.square τ * Q.real (C.adjugate (C.hamiltonian p t) B.ket2 B.ket0)) ∷
  (H.square τ * Q.real (C.adjugate (C.hamiltonian p t) B.ket2 B.ket1)) ∷
  (H.square τ * Q.real (C.adjugate (C.hamiltonian p t) B.ket2 B.ket2)) ∷
  (τ * H.square τ * Q.real (C.determinant (C.hamiltonian p t))) ∷
  (τ * Q.imag (C.hamiltonian p t B.ket0 B.ket0)) ∷
  (τ * Q.imag (C.hamiltonian p t B.ket0 B.ket1)) ∷
  (τ * Q.imag (C.hamiltonian p t B.ket0 B.ket2)) ∷
  (τ * Q.imag (C.hamiltonian p t B.ket1 B.ket0)) ∷
  (τ * Q.imag (C.hamiltonian p t B.ket1 B.ket1)) ∷
  (τ * Q.imag (C.hamiltonian p t B.ket1 B.ket2)) ∷
  (τ * Q.imag (C.hamiltonian p t B.ket2 B.ket0)) ∷
  (τ * Q.imag (C.hamiltonian p t B.ket2 B.ket1)) ∷
  (τ * Q.imag (C.hamiltonian p t B.ket2 B.ket2)) ∷
  (H.square τ * Q.imag (C.adjugate (C.hamiltonian p t) B.ket0 B.ket0)) ∷
  (H.square τ * Q.imag (C.adjugate (C.hamiltonian p t) B.ket0 B.ket1)) ∷
  (H.square τ * Q.imag (C.adjugate (C.hamiltonian p t) B.ket0 B.ket2)) ∷
  (H.square τ * Q.imag (C.adjugate (C.hamiltonian p t) B.ket1 B.ket0)) ∷
  (H.square τ * Q.imag (C.adjugate (C.hamiltonian p t) B.ket1 B.ket1)) ∷
  (H.square τ * Q.imag (C.adjugate (C.hamiltonian p t) B.ket1 B.ket2)) ∷
  (H.square τ * Q.imag (C.adjugate (C.hamiltonian p t) B.ket2 B.ket0)) ∷
  (H.square τ * Q.imag (C.adjugate (C.hamiltonian p t) B.ket2 B.ket1)) ∷
  (H.square τ * Q.imag (C.adjugate (C.hamiltonian p t) B.ket2 B.ket2)) ∷
  (τ * H.square τ * Q.imag (C.determinant (C.hamiltonian p t))) ∷ []

denominatorSOS : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) →
  Q.modulusSquared (C.denominator p t τ) ≡
  1ℚ + SOS.sumQ (SOS.mapSquares (minorTerms p t τ))
denominatorSOS (NV.axial-nv d g b) (H.transverse u v e f) τ =
  solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ τ ∷ [])

denominatorLowerBound : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) →
  1ℚ ≤ Q.modulusSquared (C.denominator p t τ)
denominatorLowerBound p t τ =
  subst (1ℚ ≤_) (sym (denominatorSOS p t τ))
    (SOS.baseBelowBasePlusRemainder 1ℚ
      (SOS.sumQ (SOS.mapSquares (minorTerms p t τ)))
      (SOS.sumOfSquaresNonnegative (minorTerms p t τ)))

denominatorPositive : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) →
  Positive (Q.modulusSquared (C.denominator p t τ))
denominatorPositive p t τ =
  positive (R.<-≤-trans (R.positive⁻¹ 1ℚ) (denominatorLowerBound p t τ))

reciprocal : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) → C.Reciprocal p t τ
reciprocal p t τ = C.reciprocal
  (Inv.safeRationalReciprocal (Q.modulusSquared (C.denominator p t τ)))
  (Inv.safeRationalReciprocalTimesPositive
    (Q.modulusSquared (C.denominator p t τ)) (denominatorPositive p t τ))

step : NV.AxialNV → H.Transverse → ℚ → C.State → C.State
step p t τ = C.step p t τ (reciprocal p t τ)

stepNorm : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) (x : C.State) →
  C.norm (step p t τ x) ≡ C.norm x
stepNorm p t τ = C.stepPreservesNorm p t τ (reciprocal p t τ)

-- Explicit same-Hamiltonian preparation and original optical population
-- history. This is a dephased sequential model, not simultaneous
-- Lindblad dynamics or a calibrated photon-count distribution.
opticalState : NV.AxialNV → H.Transverse → ℚ → List O.Interval → C.State → P.Populations
opticalState p t τ is x = O.history is (O.prepare (step p t τ x))

opticalMass : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ)
  (is : List O.Interval) (x : C.State) →
  P.totalMass (opticalState p t τ is x) ≡ C.norm x
opticalMass p t τ is x =
  trans (O.preparedHistoryMass is (step p t τ x)) (stepNorm p t τ x)

opticalReadout : NV.AxialNV → H.Transverse → ℚ → List O.Interval →
  C.State → P.Rates → P.PhotonCollection → ℚ
opticalReadout p t τ is x r d =
  P.expectedPhotonRate d r (opticalState p t τ is x)
