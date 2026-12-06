module DASHI.Physics.QuantumSensors.NVSevenLevelShelfPathFactorizationExact where

-- Actual nine selected Kraus paths from the original shelf-reset owner.
-- Reuse literal coherent density matrix action, rather than postulate
-- that the coherent step leaves a spectator-supported vector fixed.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
import DASHI.Algebra.Quantum.FiniteQutrit as B
import DASHI.Physics.QuantumSensors.NVSevenLevelCoherentJumpLiftExact as S
import DASHI.Physics.QuantumSensors.NVSevenLevelRationalChannelExact as K
import DASHI.Physics.QuantumSensors.NVSevenLevelAncillaryGramChannelExact as G
import DASHI.Physics.QuantumSensors.NVSevenLevelDensityActionExact as D
import DASHI.Physics.QuantumSensors.NVSevenLevelShelfResetExact as R
import DASHI.Physics.QuantumSensors.NVCayleyFullHamiltonianStepExact as C
import DASHI.Physics.QuantumSensors.NVTransversePreparationExact as Q
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
open S using (Level; gp; gz; gm; ep; ez; em; shelf)

data Spectator : Set where
  plusExc zeroExc minusExc singlet : Spectator

level : Spectator → Level
level plusExc = ep
level zeroExc = ez
level minusExc = em
level singlet = shelf

data Branch : Set where
  plusB zeroB minusB : Branch

ground : Branch → Level
ground plusB = gp
ground zeroB = gz
ground minusB = gm

excited : Branch → Spectator
excited plusB = plusExc
excited zeroB = zeroExc
excited minusB = minusExc

spike : Level → Q.Cℚ → G.Vector
spike j z k = C.scale (K.same j k) z

sameDiagonal : (j : Level) → K.same j j ≡ 1ℚ
sameDiagonal gp = refl
sameDiagonal gz = refl
sameDiagonal gm = refl
sameDiagonal ep = refl
sameDiagonal ez = refl
sameDiagonal em = refl
sameDiagonal shelf = refl

scaleOne : (z : Q.Cℚ) → C.scale 1ℚ z ≡ z
scaleOne (Q.complex a b) = cong₂ Q.complex (solve (a ∷ [])) (solve (b ∷ []))

spikeAt : (j : Level) (z : Q.Cℚ) → spike j z j ≡ z
spikeAt j z rewrite sameDiagonal j = scaleOne z

spikeNorm : (j : Level) (z : Q.Cℚ) → G.norm (spike j z) ≡ Q.modulusSquared z
spikeNorm gp (Q.complex a b) = solve (a ∷ b ∷ [])
spikeNorm gz (Q.complex a b) = solve (a ∷ b ∷ [])
spikeNorm gm (Q.complex a b) = solve (a ∷ b ∷ [])
spikeNorm ep (Q.complex a b) = solve (a ∷ b ∷ [])
spikeNorm ez (Q.complex a b) = solve (a ∷ b ∷ [])
spikeNorm em (Q.complex a b) = solve (a ∷ b ∷ [])
spikeNorm shelf (Q.complex a b) = solve (a ∷ b ∷ [])

normCong : (x y : G.Vector) → (∀ k → x k ≡ y k) → G.norm x ≡ G.norm y
normCong x y eq rewrite eq gp | eq gz | eq gm | eq ep | eq ez | eq em | eq shelf = refl

-- Generic 3x3 ground operator, no assumption about its entries.
spectatorFixed : (m : C.Matrix) (s : Spectator) (z : Q.Cℚ) (j : Level) →
  D.act (D.liftMatrix m) (spike (level s) z) j ≡ spike (level s) z j
spectatorFixed m plusExc z gp = cong₂ Q.complex
  (solve (Q.real (m B.ket0 B.ket0) ∷ Q.imag (m B.ket0 B.ket0) ∷ Q.real (m B.ket0 B.ket1) ∷ Q.imag (m B.ket0 B.ket1) ∷ Q.real (m B.ket0 B.ket2) ∷ Q.imag (m B.ket0 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (m B.ket0 B.ket0) ∷ Q.imag (m B.ket0 B.ket0) ∷ Q.real (m B.ket0 B.ket1) ∷ Q.imag (m B.ket0 B.ket1) ∷ Q.real (m B.ket0 B.ket2) ∷ Q.imag (m B.ket0 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m plusExc z gz = cong₂ Q.complex
  (solve (Q.real (m B.ket1 B.ket0) ∷ Q.imag (m B.ket1 B.ket0) ∷ Q.real (m B.ket1 B.ket1) ∷ Q.imag (m B.ket1 B.ket1) ∷ Q.real (m B.ket1 B.ket2) ∷ Q.imag (m B.ket1 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (m B.ket1 B.ket0) ∷ Q.imag (m B.ket1 B.ket0) ∷ Q.real (m B.ket1 B.ket1) ∷ Q.imag (m B.ket1 B.ket1) ∷ Q.real (m B.ket1 B.ket2) ∷ Q.imag (m B.ket1 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m plusExc z gm = cong₂ Q.complex
  (solve (Q.real (m B.ket2 B.ket0) ∷ Q.imag (m B.ket2 B.ket0) ∷ Q.real (m B.ket2 B.ket1) ∷ Q.imag (m B.ket2 B.ket1) ∷ Q.real (m B.ket2 B.ket2) ∷ Q.imag (m B.ket2 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (m B.ket2 B.ket0) ∷ Q.imag (m B.ket2 B.ket0) ∷ Q.real (m B.ket2 B.ket1) ∷ Q.imag (m B.ket2 B.ket1) ∷ Q.real (m B.ket2 B.ket2) ∷ Q.imag (m B.ket2 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m plusExc z ep = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m plusExc z ez = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m plusExc z em = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m plusExc z shelf = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m zeroExc z gp = cong₂ Q.complex
  (solve (Q.real (m B.ket0 B.ket0) ∷ Q.imag (m B.ket0 B.ket0) ∷ Q.real (m B.ket0 B.ket1) ∷ Q.imag (m B.ket0 B.ket1) ∷ Q.real (m B.ket0 B.ket2) ∷ Q.imag (m B.ket0 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (m B.ket0 B.ket0) ∷ Q.imag (m B.ket0 B.ket0) ∷ Q.real (m B.ket0 B.ket1) ∷ Q.imag (m B.ket0 B.ket1) ∷ Q.real (m B.ket0 B.ket2) ∷ Q.imag (m B.ket0 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m zeroExc z gz = cong₂ Q.complex
  (solve (Q.real (m B.ket1 B.ket0) ∷ Q.imag (m B.ket1 B.ket0) ∷ Q.real (m B.ket1 B.ket1) ∷ Q.imag (m B.ket1 B.ket1) ∷ Q.real (m B.ket1 B.ket2) ∷ Q.imag (m B.ket1 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (m B.ket1 B.ket0) ∷ Q.imag (m B.ket1 B.ket0) ∷ Q.real (m B.ket1 B.ket1) ∷ Q.imag (m B.ket1 B.ket1) ∷ Q.real (m B.ket1 B.ket2) ∷ Q.imag (m B.ket1 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m zeroExc z gm = cong₂ Q.complex
  (solve (Q.real (m B.ket2 B.ket0) ∷ Q.imag (m B.ket2 B.ket0) ∷ Q.real (m B.ket2 B.ket1) ∷ Q.imag (m B.ket2 B.ket1) ∷ Q.real (m B.ket2 B.ket2) ∷ Q.imag (m B.ket2 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (m B.ket2 B.ket0) ∷ Q.imag (m B.ket2 B.ket0) ∷ Q.real (m B.ket2 B.ket1) ∷ Q.imag (m B.ket2 B.ket1) ∷ Q.real (m B.ket2 B.ket2) ∷ Q.imag (m B.ket2 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m zeroExc z ep = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m zeroExc z ez = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m zeroExc z em = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m zeroExc z shelf = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m minusExc z gp = cong₂ Q.complex
  (solve (Q.real (m B.ket0 B.ket0) ∷ Q.imag (m B.ket0 B.ket0) ∷ Q.real (m B.ket0 B.ket1) ∷ Q.imag (m B.ket0 B.ket1) ∷ Q.real (m B.ket0 B.ket2) ∷ Q.imag (m B.ket0 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (m B.ket0 B.ket0) ∷ Q.imag (m B.ket0 B.ket0) ∷ Q.real (m B.ket0 B.ket1) ∷ Q.imag (m B.ket0 B.ket1) ∷ Q.real (m B.ket0 B.ket2) ∷ Q.imag (m B.ket0 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m minusExc z gz = cong₂ Q.complex
  (solve (Q.real (m B.ket1 B.ket0) ∷ Q.imag (m B.ket1 B.ket0) ∷ Q.real (m B.ket1 B.ket1) ∷ Q.imag (m B.ket1 B.ket1) ∷ Q.real (m B.ket1 B.ket2) ∷ Q.imag (m B.ket1 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (m B.ket1 B.ket0) ∷ Q.imag (m B.ket1 B.ket0) ∷ Q.real (m B.ket1 B.ket1) ∷ Q.imag (m B.ket1 B.ket1) ∷ Q.real (m B.ket1 B.ket2) ∷ Q.imag (m B.ket1 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m minusExc z gm = cong₂ Q.complex
  (solve (Q.real (m B.ket2 B.ket0) ∷ Q.imag (m B.ket2 B.ket0) ∷ Q.real (m B.ket2 B.ket1) ∷ Q.imag (m B.ket2 B.ket1) ∷ Q.real (m B.ket2 B.ket2) ∷ Q.imag (m B.ket2 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (m B.ket2 B.ket0) ∷ Q.imag (m B.ket2 B.ket0) ∷ Q.real (m B.ket2 B.ket1) ∷ Q.imag (m B.ket2 B.ket1) ∷ Q.real (m B.ket2 B.ket2) ∷ Q.imag (m B.ket2 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m minusExc z ep = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m minusExc z ez = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m minusExc z em = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m minusExc z shelf = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m singlet z gp = cong₂ Q.complex
  (solve (Q.real (m B.ket0 B.ket0) ∷ Q.imag (m B.ket0 B.ket0) ∷ Q.real (m B.ket0 B.ket1) ∷ Q.imag (m B.ket0 B.ket1) ∷ Q.real (m B.ket0 B.ket2) ∷ Q.imag (m B.ket0 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (m B.ket0 B.ket0) ∷ Q.imag (m B.ket0 B.ket0) ∷ Q.real (m B.ket0 B.ket1) ∷ Q.imag (m B.ket0 B.ket1) ∷ Q.real (m B.ket0 B.ket2) ∷ Q.imag (m B.ket0 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m singlet z gz = cong₂ Q.complex
  (solve (Q.real (m B.ket1 B.ket0) ∷ Q.imag (m B.ket1 B.ket0) ∷ Q.real (m B.ket1 B.ket1) ∷ Q.imag (m B.ket1 B.ket1) ∷ Q.real (m B.ket1 B.ket2) ∷ Q.imag (m B.ket1 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (m B.ket1 B.ket0) ∷ Q.imag (m B.ket1 B.ket0) ∷ Q.real (m B.ket1 B.ket1) ∷ Q.imag (m B.ket1 B.ket1) ∷ Q.real (m B.ket1 B.ket2) ∷ Q.imag (m B.ket1 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m singlet z gm = cong₂ Q.complex
  (solve (Q.real (m B.ket2 B.ket0) ∷ Q.imag (m B.ket2 B.ket0) ∷ Q.real (m B.ket2 B.ket1) ∷ Q.imag (m B.ket2 B.ket1) ∷ Q.real (m B.ket2 B.ket2) ∷ Q.imag (m B.ket2 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (m B.ket2 B.ket0) ∷ Q.imag (m B.ket2 B.ket0) ∷ Q.real (m B.ket2 B.ket1) ∷ Q.imag (m B.ket2 B.ket1) ∷ Q.real (m B.ket2 B.ket2) ∷ Q.imag (m B.ket2 B.ket2) ∷ Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m singlet z ep = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m singlet z ez = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m singlet z em = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
spectatorFixed m singlet z shelf = cong₂ Q.complex
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))
  (solve (Q.real (z) ∷ Q.imag (z) ∷ []))

holdSpike : (stay : Level → ℚ) (s : Level) (z : Q.Cℚ) (j : Level) →
  C.scale (stay j) (spike s z j) ≡ spike s (C.scale (stay s) z) j
holdSpike stay gp z gp = cong₂ Q.complex
  (solve (stay gp ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gp ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gp z gz = cong₂ Q.complex
  (solve (stay gp ∷ stay gz ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gp ∷ stay gz ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gp z gm = cong₂ Q.complex
  (solve (stay gp ∷ stay gm ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gp ∷ stay gm ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gp z ep = cong₂ Q.complex
  (solve (stay gp ∷ stay ep ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gp ∷ stay ep ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gp z ez = cong₂ Q.complex
  (solve (stay gp ∷ stay ez ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gp ∷ stay ez ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gp z em = cong₂ Q.complex
  (solve (stay gp ∷ stay em ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gp ∷ stay em ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gp z shelf = cong₂ Q.complex
  (solve (stay gp ∷ stay shelf ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gp ∷ stay shelf ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gz z gp = cong₂ Q.complex
  (solve (stay gz ∷ stay gp ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gz ∷ stay gp ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gz z gz = cong₂ Q.complex
  (solve (stay gz ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gz ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gz z gm = cong₂ Q.complex
  (solve (stay gz ∷ stay gm ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gz ∷ stay gm ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gz z ep = cong₂ Q.complex
  (solve (stay gz ∷ stay ep ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gz ∷ stay ep ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gz z ez = cong₂ Q.complex
  (solve (stay gz ∷ stay ez ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gz ∷ stay ez ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gz z em = cong₂ Q.complex
  (solve (stay gz ∷ stay em ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gz ∷ stay em ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gz z shelf = cong₂ Q.complex
  (solve (stay gz ∷ stay shelf ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gz ∷ stay shelf ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gm z gp = cong₂ Q.complex
  (solve (stay gm ∷ stay gp ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gm ∷ stay gp ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gm z gz = cong₂ Q.complex
  (solve (stay gm ∷ stay gz ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gm ∷ stay gz ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gm z gm = cong₂ Q.complex
  (solve (stay gm ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gm ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gm z ep = cong₂ Q.complex
  (solve (stay gm ∷ stay ep ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gm ∷ stay ep ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gm z ez = cong₂ Q.complex
  (solve (stay gm ∷ stay ez ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gm ∷ stay ez ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gm z em = cong₂ Q.complex
  (solve (stay gm ∷ stay em ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gm ∷ stay em ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay gm z shelf = cong₂ Q.complex
  (solve (stay gm ∷ stay shelf ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay gm ∷ stay shelf ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay ep z gp = cong₂ Q.complex
  (solve (stay ep ∷ stay gp ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay ep ∷ stay gp ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay ep z gz = cong₂ Q.complex
  (solve (stay ep ∷ stay gz ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay ep ∷ stay gz ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay ep z gm = cong₂ Q.complex
  (solve (stay ep ∷ stay gm ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay ep ∷ stay gm ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay ep z ep = cong₂ Q.complex
  (solve (stay ep ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay ep ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay ep z ez = cong₂ Q.complex
  (solve (stay ep ∷ stay ez ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay ep ∷ stay ez ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay ep z em = cong₂ Q.complex
  (solve (stay ep ∷ stay em ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay ep ∷ stay em ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay ep z shelf = cong₂ Q.complex
  (solve (stay ep ∷ stay shelf ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay ep ∷ stay shelf ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay ez z gp = cong₂ Q.complex
  (solve (stay ez ∷ stay gp ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay ez ∷ stay gp ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay ez z gz = cong₂ Q.complex
  (solve (stay ez ∷ stay gz ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay ez ∷ stay gz ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay ez z gm = cong₂ Q.complex
  (solve (stay ez ∷ stay gm ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay ez ∷ stay gm ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay ez z ep = cong₂ Q.complex
  (solve (stay ez ∷ stay ep ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay ez ∷ stay ep ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay ez z ez = cong₂ Q.complex
  (solve (stay ez ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay ez ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay ez z em = cong₂ Q.complex
  (solve (stay ez ∷ stay em ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay ez ∷ stay em ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay ez z shelf = cong₂ Q.complex
  (solve (stay ez ∷ stay shelf ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay ez ∷ stay shelf ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay em z gp = cong₂ Q.complex
  (solve (stay em ∷ stay gp ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay em ∷ stay gp ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay em z gz = cong₂ Q.complex
  (solve (stay em ∷ stay gz ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay em ∷ stay gz ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay em z gm = cong₂ Q.complex
  (solve (stay em ∷ stay gm ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay em ∷ stay gm ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay em z ep = cong₂ Q.complex
  (solve (stay em ∷ stay ep ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay em ∷ stay ep ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay em z ez = cong₂ Q.complex
  (solve (stay em ∷ stay ez ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay em ∷ stay ez ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay em z em = cong₂ Q.complex
  (solve (stay em ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay em ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay em z shelf = cong₂ Q.complex
  (solve (stay em ∷ stay shelf ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay em ∷ stay shelf ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay shelf z gp = cong₂ Q.complex
  (solve (stay shelf ∷ stay gp ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay shelf ∷ stay gp ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay shelf z gz = cong₂ Q.complex
  (solve (stay shelf ∷ stay gz ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay shelf ∷ stay gz ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay shelf z gm = cong₂ Q.complex
  (solve (stay shelf ∷ stay gm ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay shelf ∷ stay gm ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay shelf z ep = cong₂ Q.complex
  (solve (stay shelf ∷ stay ep ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay shelf ∷ stay ep ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay shelf z ez = cong₂ Q.complex
  (solve (stay shelf ∷ stay ez ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay shelf ∷ stay ez ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay shelf z em = cong₂ Q.complex
  (solve (stay shelf ∷ stay em ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay shelf ∷ stay em ∷ Q.real z ∷ Q.imag z ∷ []))
holdSpike stay shelf z shelf = cong₂ Q.complex
  (solve (stay shelf ∷ Q.real z ∷ Q.imag z ∷ []))
  (solve (stay shelf ∷ Q.real z ∷ Q.imag z ∷ []))

modScale : (c : ℚ) (z : Q.Cℚ) →
  Q.modulusSquared (C.scale c z) ≡ H.square c * Q.modulusSquared z
modScale c (Q.complex a b) = solve (c ∷ a ∷ b ∷ [])

module _ (i : G.Interval) where
  U : G.Vector → G.Vector
  U = R.U i

  r = G.rates i
  h = G.jumpTime i

  pop : G.Vector → Level → ℚ
  pop x j = Q.modulusSquared (x j)

  stay : Level → ℚ
  stay = K.stay r h

  weight : Level → Level → ℚ
  weight = K.weight r h

  advance : R.Outcome → G.Vector → G.Vector
  advance = R.advanceOutcome i

  coherentCong : (x y : G.Vector) → (∀ k → x k ≡ y k) →
    (j : Level) → U x j ≡ U y j
  coherentCong x y eq j =
    trans (D.actualVector (G.axial i) (G.transverse i) (G.cayleyTime i) x j)
      (trans (actCong x y eq j)
        (sym (D.actualVector (G.axial i) (G.transverse i) (G.cayleyTime i) y j)))
    where
    actCong : (x y : G.Vector) → (∀ k → x k ≡ y k) → (j : Level) →
      D.act (D.U (G.axial i) (G.transverse i) (G.cayleyTime i)) x j ≡
      D.act (D.U (G.axial i) (G.transverse i) (G.cayleyTime i)) y j
    actCong x y eq j rewrite eq gp | eq gz | eq gm | eq ep | eq ez | eq em | eq shelf = refl

  advanceCong : (o : R.Outcome) (x y : G.Vector) → (∀ k → x k ≡ y k) →
    (j : Level) → advance o x j ≡ advance o y j
  advanceCong R.hold x y eq j = cong (C.scale (stay j)) (coherentCong x y eq j)
  advanceCong (R.jump a b) x y eq j =
    cong (C.scale (K.same b j)) (coherentCong x y eq a)

  fixed : (s : Spectator) (z : Q.Cℚ) (j : Level) →
    U (spike (level s) z) j ≡ spike (level s) z j
  fixed s z j =
    trans (D.actualVector (G.axial i) (G.transverse i) (G.cayleyTime i) (spike (level s) z) j)
      (spectatorFixed (D.cayleyMatrix (G.axial i) (G.transverse i) (G.cayleyTime i)) s z j)

  jumpFromSpectator : (s : Spectator) (b : Level) (z : Q.Cℚ) (j : Level) →
    advance (R.jump (level s) b) (spike (level s) z) j ≡ spike b z j
  jumpFromSpectator s b z j =
    cong (C.scale (K.same b j))
      (trans (fixed s z (level s)) (spikeAt (level s) z))

  holdFromSpectator : (s : Spectator) (z : Q.Cℚ) (j : Level) →
    advance R.hold (spike (level s) z) j ≡ spike (level s) (C.scale (stay (level s)) z) j
  holdFromSpectator s z j =
    trans (cong (C.scale (stay j)) (fixed s z j)) (holdSpike stay (level s) z j)

  groundPath : Branch → R.Path
  groundPath b = R.path (R.jump (ground b) (level (excited b)))
    (R.jump (level (excited b)) shelf) R.hold

  excitedPath : Branch → R.Path
  excitedPath b = R.path (R.jump (level (excited b)) shelf) R.hold R.hold

  returnPath : Branch → R.Path
  returnPath b = R.path (R.jump shelf gz)
    (R.jump (ground b) (level (excited b))) (R.jump (level (excited b)) shelf)

  groundVector : (b : Branch) (x : G.Vector) (j : Level) →
    R.pathVector i (groundPath b) x j ≡ spike shelf (C.scale (stay shelf) (U x (ground b))) j
  groundVector b x j =
    trans (advanceCong R.hold _ _
      (jumpFromSpectator (excited b) shelf (U x (ground b))) j)
      (holdFromSpectator singlet (U x (ground b)) j)

  excitedVector : (b : Branch) (x : G.Vector) (j : Level) →
    R.pathVector i (excitedPath b) x j ≡
    spike shelf (C.scale (stay shelf) (C.scale (stay shelf) (U x (level (excited b))))) j
  excitedVector b x j =
    trans (advanceCong R.hold _ _
      (holdFromSpectator singlet (U x (level (excited b)))) j)
      (holdFromSpectator singlet (C.scale (stay shelf) (U x (level (excited b)))) j)

  returnVector : (b : Branch) (x : G.Vector) (j : Level) →
    R.pathVector i (returnPath b) x j ≡
    spike shelf (R.shelfGround i (U x) (ground b)) j
  returnVector b x j =
    jumpFromSpectator (excited b) shelf (R.shelfGround i (U x) (ground b)) j

  groundNorm : (b : Branch) (x : G.Vector) →
    G.norm (R.pathVector i (groundPath b) x) ≡
    R.stayShelf i * pop (U x) (ground b)
  groundNorm b x =
    trans (normCong _ _ (groundVector b x))
      (trans (spikeNorm shelf _) (modScale (stay shelf) (U x (ground b))))

  excitedNorm : (b : Branch) (x : G.Vector) →
    G.norm (R.pathVector i (excitedPath b) x) ≡
    R.stayShelf i * (R.stayShelf i * pop (U x) (level (excited b)))
  excitedNorm b x =
    trans (normCong _ _ (excitedVector b x))
      (trans (spikeNorm shelf _)
        (trans (modScale (stay shelf) (C.scale (stay shelf) (U x (level (excited b)))))
          (cong (R.stayShelf i *_) (modScale (stay shelf) (U x (level (excited b)))))))

  returnNorm : (b : Branch) (x : G.Vector) →
    G.norm (R.pathVector i (returnPath b) x) ≡
    pop (R.shelfGround i (U x)) (ground b)
  returnNorm b x = trans (normCong _ _ (returnVector b x)) (spikeNorm shelf _)

  groundMass : (b : Branch) (x : G.Vector) →
    R.pathMass i (groundPath b) x ≡
    R.groundRoute i (ground b) (level (excited b)) * pop (U x) (ground b)
  groundMass b x =
    trans (cong (R.pathWeight i (groundPath b) *_) (groundNorm b x))
      (solve (weight (ground b) (level (excited b)) ∷ weight (level (excited b)) shelf ∷
        R.stayShelf i ∷ pop (U x) (ground b) ∷ []))

  excitedMass : (b : Branch) (x : G.Vector) →
    R.pathMass i (excitedPath b) x ≡
    R.excitedRoute i (level (excited b)) * pop (U x) (level (excited b))
  excitedMass b x =
    trans (cong (R.pathWeight i (excitedPath b) *_) (excitedNorm b x))
      (solve (weight (level (excited b)) shelf ∷ R.stayShelf i ∷
        pop (U x) (level (excited b)) ∷ []))

  returnMass : (b : Branch) (x : G.Vector) →
    R.pathMass i (returnPath b) x ≡
    R.returnRoute i (ground b) (level (excited b)) *
      pop (R.shelfGround i (U x)) (ground b)
  returnMass b x = cong (R.pathWeight i (returnPath b) *_) (returnNorm b x)

  factorization : (x : G.Vector) → R.selectedMass i R.selected x ≡ R.factored i (U x)
  factorization x rewrite groundMass plusB x | groundMass zeroB x | groundMass minusB x
    | excitedMass plusB x | excitedMass zeroB x | excitedMass minusB x
    | returnMass plusB x | returnMass zeroB x | returnMass minusB x =
    solve (R.groundRoute i gp ep ∷ pop (U x) gp ∷ R.groundRoute i gz ez ∷ pop (U x) gz ∷ R.groundRoute i gm em ∷ pop (U x) gm ∷ R.excitedRoute i ep ∷ pop (U x) ep ∷ R.excitedRoute i ez ∷ pop (U x) ez ∷ R.excitedRoute i em ∷ pop (U x) em ∷ R.returnRoute i gp ep ∷ pop (R.shelfGround i (U x)) gp ∷ R.returnRoute i gz ez ∷ pop (R.shelfGround i (U x)) gz ∷ R.returnRoute i gm em ∷ pop (R.shelfGround i (U x)) gm ∷ [])

  actualResetLower : (b : R.PositiveRoutes i) (x : G.Vector) →
    (R.epsilon b * R.epsilon b * R.epsilon b) * G.norm x ≤ R.selectedMass i R.selected x
  actualResetLower b x = subst ((R.epsilon b * R.epsilon b * R.epsilon b) * G.norm x ≤_)
    (sym (factorization x)) (R.initialLower i b x)
