module DASHI.Physics.QuantumSensors.NVSevenLevelDensityActionExact where

-- Concrete matrix representation of the original total Cayley step.
-- Same channel on arbitrary density blocks and arbitrary ancillary
-- Gram presentations. All proofs are entrywise: no funext assumption.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import DASHI.Algebra.Quantum.FiniteQutrit as B
import DASHI.Physics.QuantumSensors.NVSevenLevelCoherentJumpLiftExact as S
import DASHI.Physics.QuantumSensors.NVSevenLevelRationalChannelExact as K
import DASHI.Physics.QuantumSensors.NVSevenLevelAncillaryGramChannelExact as G
import DASHI.Physics.QuantumSensors.NVCayleyFullHamiltonianStepExact as C
import DASHI.Physics.QuantumSensors.NVCayleyTotalReciprocalExact as T
import DASHI.Physics.QuantumSensors.NVTransversePreparationExact as Q
import DASHI.Physics.QuantumSensors.NVSpinOneAxialExact as NV
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Physics.QuantumSensors.NVFiveLevelOpticalMasterExact as O
open S using (Level; Density; gp; gz; gm; ep; ez; em; shelf)

product3 : C.Matrix → C.Matrix → C.Matrix
product3 m n i j = C.add (C.add (C.mul (m i B.ket0) (n B.ket0 j))
  (C.mul (m i B.ket1) (n B.ket1 j))) (C.mul (m i B.ket2) (n B.ket2 j))

composeAt : (m n : C.Matrix) (x : C.State) (i : B.QutritBasis) →
  C.at (C.apply m (C.apply n x)) i ≡ C.at (C.apply (product3 m n) x) i
composeAt m n x B.ket0 = cong₂ Q.complex
  (solve (Q.real (m B.ket0 B.ket0) ∷ Q.imag (m B.ket0 B.ket0) ∷ Q.real (m B.ket0 B.ket1) ∷ Q.imag (m B.ket0 B.ket1) ∷ Q.real (m B.ket0 B.ket2) ∷ Q.imag (m B.ket0 B.ket2) ∷ Q.real (n B.ket0 B.ket0) ∷ Q.imag (n B.ket0 B.ket0) ∷ Q.real (n B.ket0 B.ket1) ∷ Q.imag (n B.ket0 B.ket1) ∷ Q.real (n B.ket0 B.ket2) ∷ Q.imag (n B.ket0 B.ket2) ∷ Q.real (n B.ket1 B.ket0) ∷ Q.imag (n B.ket1 B.ket0) ∷ Q.real (n B.ket1 B.ket1) ∷ Q.imag (n B.ket1 B.ket1) ∷ Q.real (n B.ket1 B.ket2) ∷ Q.imag (n B.ket1 B.ket2) ∷ Q.real (n B.ket2 B.ket0) ∷ Q.imag (n B.ket2 B.ket0) ∷ Q.real (n B.ket2 B.ket1) ∷ Q.imag (n B.ket2 B.ket1) ∷ Q.real (n B.ket2 B.ket2) ∷ Q.imag (n B.ket2 B.ket2) ∷ Q.real (C.plus x) ∷ Q.imag (C.plus x) ∷ Q.real (C.neutral x) ∷ Q.imag (C.neutral x) ∷ Q.real (C.minus x) ∷ Q.imag (C.minus x) ∷ []))
  (solve (Q.real (m B.ket0 B.ket0) ∷ Q.imag (m B.ket0 B.ket0) ∷ Q.real (m B.ket0 B.ket1) ∷ Q.imag (m B.ket0 B.ket1) ∷ Q.real (m B.ket0 B.ket2) ∷ Q.imag (m B.ket0 B.ket2) ∷ Q.real (n B.ket0 B.ket0) ∷ Q.imag (n B.ket0 B.ket0) ∷ Q.real (n B.ket0 B.ket1) ∷ Q.imag (n B.ket0 B.ket1) ∷ Q.real (n B.ket0 B.ket2) ∷ Q.imag (n B.ket0 B.ket2) ∷ Q.real (n B.ket1 B.ket0) ∷ Q.imag (n B.ket1 B.ket0) ∷ Q.real (n B.ket1 B.ket1) ∷ Q.imag (n B.ket1 B.ket1) ∷ Q.real (n B.ket1 B.ket2) ∷ Q.imag (n B.ket1 B.ket2) ∷ Q.real (n B.ket2 B.ket0) ∷ Q.imag (n B.ket2 B.ket0) ∷ Q.real (n B.ket2 B.ket1) ∷ Q.imag (n B.ket2 B.ket1) ∷ Q.real (n B.ket2 B.ket2) ∷ Q.imag (n B.ket2 B.ket2) ∷ Q.real (C.plus x) ∷ Q.imag (C.plus x) ∷ Q.real (C.neutral x) ∷ Q.imag (C.neutral x) ∷ Q.real (C.minus x) ∷ Q.imag (C.minus x) ∷ []))
composeAt m n x B.ket1 = cong₂ Q.complex
  (solve (Q.real (m B.ket1 B.ket0) ∷ Q.imag (m B.ket1 B.ket0) ∷ Q.real (m B.ket1 B.ket1) ∷ Q.imag (m B.ket1 B.ket1) ∷ Q.real (m B.ket1 B.ket2) ∷ Q.imag (m B.ket1 B.ket2) ∷ Q.real (n B.ket0 B.ket0) ∷ Q.imag (n B.ket0 B.ket0) ∷ Q.real (n B.ket0 B.ket1) ∷ Q.imag (n B.ket0 B.ket1) ∷ Q.real (n B.ket0 B.ket2) ∷ Q.imag (n B.ket0 B.ket2) ∷ Q.real (n B.ket1 B.ket0) ∷ Q.imag (n B.ket1 B.ket0) ∷ Q.real (n B.ket1 B.ket1) ∷ Q.imag (n B.ket1 B.ket1) ∷ Q.real (n B.ket1 B.ket2) ∷ Q.imag (n B.ket1 B.ket2) ∷ Q.real (n B.ket2 B.ket0) ∷ Q.imag (n B.ket2 B.ket0) ∷ Q.real (n B.ket2 B.ket1) ∷ Q.imag (n B.ket2 B.ket1) ∷ Q.real (n B.ket2 B.ket2) ∷ Q.imag (n B.ket2 B.ket2) ∷ Q.real (C.plus x) ∷ Q.imag (C.plus x) ∷ Q.real (C.neutral x) ∷ Q.imag (C.neutral x) ∷ Q.real (C.minus x) ∷ Q.imag (C.minus x) ∷ []))
  (solve (Q.real (m B.ket1 B.ket0) ∷ Q.imag (m B.ket1 B.ket0) ∷ Q.real (m B.ket1 B.ket1) ∷ Q.imag (m B.ket1 B.ket1) ∷ Q.real (m B.ket1 B.ket2) ∷ Q.imag (m B.ket1 B.ket2) ∷ Q.real (n B.ket0 B.ket0) ∷ Q.imag (n B.ket0 B.ket0) ∷ Q.real (n B.ket0 B.ket1) ∷ Q.imag (n B.ket0 B.ket1) ∷ Q.real (n B.ket0 B.ket2) ∷ Q.imag (n B.ket0 B.ket2) ∷ Q.real (n B.ket1 B.ket0) ∷ Q.imag (n B.ket1 B.ket0) ∷ Q.real (n B.ket1 B.ket1) ∷ Q.imag (n B.ket1 B.ket1) ∷ Q.real (n B.ket1 B.ket2) ∷ Q.imag (n B.ket1 B.ket2) ∷ Q.real (n B.ket2 B.ket0) ∷ Q.imag (n B.ket2 B.ket0) ∷ Q.real (n B.ket2 B.ket1) ∷ Q.imag (n B.ket2 B.ket1) ∷ Q.real (n B.ket2 B.ket2) ∷ Q.imag (n B.ket2 B.ket2) ∷ Q.real (C.plus x) ∷ Q.imag (C.plus x) ∷ Q.real (C.neutral x) ∷ Q.imag (C.neutral x) ∷ Q.real (C.minus x) ∷ Q.imag (C.minus x) ∷ []))
composeAt m n x B.ket2 = cong₂ Q.complex
  (solve (Q.real (m B.ket2 B.ket0) ∷ Q.imag (m B.ket2 B.ket0) ∷ Q.real (m B.ket2 B.ket1) ∷ Q.imag (m B.ket2 B.ket1) ∷ Q.real (m B.ket2 B.ket2) ∷ Q.imag (m B.ket2 B.ket2) ∷ Q.real (n B.ket0 B.ket0) ∷ Q.imag (n B.ket0 B.ket0) ∷ Q.real (n B.ket0 B.ket1) ∷ Q.imag (n B.ket0 B.ket1) ∷ Q.real (n B.ket0 B.ket2) ∷ Q.imag (n B.ket0 B.ket2) ∷ Q.real (n B.ket1 B.ket0) ∷ Q.imag (n B.ket1 B.ket0) ∷ Q.real (n B.ket1 B.ket1) ∷ Q.imag (n B.ket1 B.ket1) ∷ Q.real (n B.ket1 B.ket2) ∷ Q.imag (n B.ket1 B.ket2) ∷ Q.real (n B.ket2 B.ket0) ∷ Q.imag (n B.ket2 B.ket0) ∷ Q.real (n B.ket2 B.ket1) ∷ Q.imag (n B.ket2 B.ket1) ∷ Q.real (n B.ket2 B.ket2) ∷ Q.imag (n B.ket2 B.ket2) ∷ Q.real (C.plus x) ∷ Q.imag (C.plus x) ∷ Q.real (C.neutral x) ∷ Q.imag (C.neutral x) ∷ Q.real (C.minus x) ∷ Q.imag (C.minus x) ∷ []))
  (solve (Q.real (m B.ket2 B.ket0) ∷ Q.imag (m B.ket2 B.ket0) ∷ Q.real (m B.ket2 B.ket1) ∷ Q.imag (m B.ket2 B.ket1) ∷ Q.real (m B.ket2 B.ket2) ∷ Q.imag (m B.ket2 B.ket2) ∷ Q.real (n B.ket0 B.ket0) ∷ Q.imag (n B.ket0 B.ket0) ∷ Q.real (n B.ket0 B.ket1) ∷ Q.imag (n B.ket0 B.ket1) ∷ Q.real (n B.ket0 B.ket2) ∷ Q.imag (n B.ket0 B.ket2) ∷ Q.real (n B.ket1 B.ket0) ∷ Q.imag (n B.ket1 B.ket0) ∷ Q.real (n B.ket1 B.ket1) ∷ Q.imag (n B.ket1 B.ket1) ∷ Q.real (n B.ket1 B.ket2) ∷ Q.imag (n B.ket1 B.ket2) ∷ Q.real (n B.ket2 B.ket0) ∷ Q.imag (n B.ket2 B.ket0) ∷ Q.real (n B.ket2 B.ket1) ∷ Q.imag (n B.ket2 B.ket1) ∷ Q.real (n B.ket2 B.ket2) ∷ Q.imag (n B.ket2 B.ket2) ∷ Q.real (C.plus x) ∷ Q.imag (C.plus x) ∷ Q.real (C.neutral x) ∷ Q.imag (C.neutral x) ∷ Q.real (C.minus x) ∷ Q.imag (C.minus x) ∷ []))

compose : (m n : C.Matrix) (x : C.State) →
  C.apply m (C.apply n x) ≡ C.apply (product3 m n) x
compose m n x = C.stateEqual _ _ (composeAt m n x B.ket0)
  (composeAt m n x B.ket1) (composeAt m n x B.ket2)

divideMatrix : Q.Cℚ → ℚ → C.Matrix → C.Matrix
divideMatrix d r m i j = C.divideDet d r (m i j)

divideAt : (d : Q.Cℚ) (r : ℚ) (m : C.Matrix) (x : C.State) (i : B.QutritBasis) →
  C.at (C.divideState d r (C.apply m x)) i ≡ C.at (C.apply (divideMatrix d r m) x) i
divideAt d r m x B.ket0 = cong₂ Q.complex
  (solve (r ∷ Q.real (d) ∷ Q.imag (d) ∷ Q.real (m B.ket0 B.ket0) ∷ Q.imag (m B.ket0 B.ket0) ∷ Q.real (m B.ket0 B.ket1) ∷ Q.imag (m B.ket0 B.ket1) ∷ Q.real (m B.ket0 B.ket2) ∷ Q.imag (m B.ket0 B.ket2) ∷ Q.real (C.plus x) ∷ Q.imag (C.plus x) ∷ Q.real (C.neutral x) ∷ Q.imag (C.neutral x) ∷ Q.real (C.minus x) ∷ Q.imag (C.minus x) ∷ []))
  (solve (r ∷ Q.real (d) ∷ Q.imag (d) ∷ Q.real (m B.ket0 B.ket0) ∷ Q.imag (m B.ket0 B.ket0) ∷ Q.real (m B.ket0 B.ket1) ∷ Q.imag (m B.ket0 B.ket1) ∷ Q.real (m B.ket0 B.ket2) ∷ Q.imag (m B.ket0 B.ket2) ∷ Q.real (C.plus x) ∷ Q.imag (C.plus x) ∷ Q.real (C.neutral x) ∷ Q.imag (C.neutral x) ∷ Q.real (C.minus x) ∷ Q.imag (C.minus x) ∷ []))
divideAt d r m x B.ket1 = cong₂ Q.complex
  (solve (r ∷ Q.real (d) ∷ Q.imag (d) ∷ Q.real (m B.ket1 B.ket0) ∷ Q.imag (m B.ket1 B.ket0) ∷ Q.real (m B.ket1 B.ket1) ∷ Q.imag (m B.ket1 B.ket1) ∷ Q.real (m B.ket1 B.ket2) ∷ Q.imag (m B.ket1 B.ket2) ∷ Q.real (C.plus x) ∷ Q.imag (C.plus x) ∷ Q.real (C.neutral x) ∷ Q.imag (C.neutral x) ∷ Q.real (C.minus x) ∷ Q.imag (C.minus x) ∷ []))
  (solve (r ∷ Q.real (d) ∷ Q.imag (d) ∷ Q.real (m B.ket1 B.ket0) ∷ Q.imag (m B.ket1 B.ket0) ∷ Q.real (m B.ket1 B.ket1) ∷ Q.imag (m B.ket1 B.ket1) ∷ Q.real (m B.ket1 B.ket2) ∷ Q.imag (m B.ket1 B.ket2) ∷ Q.real (C.plus x) ∷ Q.imag (C.plus x) ∷ Q.real (C.neutral x) ∷ Q.imag (C.neutral x) ∷ Q.real (C.minus x) ∷ Q.imag (C.minus x) ∷ []))
divideAt d r m x B.ket2 = cong₂ Q.complex
  (solve (r ∷ Q.real (d) ∷ Q.imag (d) ∷ Q.real (m B.ket2 B.ket0) ∷ Q.imag (m B.ket2 B.ket0) ∷ Q.real (m B.ket2 B.ket1) ∷ Q.imag (m B.ket2 B.ket1) ∷ Q.real (m B.ket2 B.ket2) ∷ Q.imag (m B.ket2 B.ket2) ∷ Q.real (C.plus x) ∷ Q.imag (C.plus x) ∷ Q.real (C.neutral x) ∷ Q.imag (C.neutral x) ∷ Q.real (C.minus x) ∷ Q.imag (C.minus x) ∷ []))
  (solve (r ∷ Q.real (d) ∷ Q.imag (d) ∷ Q.real (m B.ket2 B.ket0) ∷ Q.imag (m B.ket2 B.ket0) ∷ Q.real (m B.ket2 B.ket1) ∷ Q.imag (m B.ket2 B.ket1) ∷ Q.real (m B.ket2 B.ket2) ∷ Q.imag (m B.ket2 B.ket2) ∷ Q.real (C.plus x) ∷ Q.imag (C.plus x) ∷ Q.real (C.neutral x) ∷ Q.imag (C.neutral x) ∷ Q.real (C.minus x) ∷ Q.imag (C.minus x) ∷ []))

divideApply : (d : Q.Cℚ) (r : ℚ) (m : C.Matrix) (x : C.State) →
  C.divideState d r (C.apply m x) ≡ C.apply (divideMatrix d r m) x
divideApply d r m x = C.stateEqual _ _
  (divideAt d r m x B.ket0) (divideAt d r m x B.ket1) (divideAt d r m x B.ket2)

cayleyMatrix : NV.AxialNV → H.Transverse → ℚ → C.Matrix
cayleyMatrix p t τ = product3 (C.right p t τ)
  (divideMatrix (C.denominator p t τ) (C.Reciprocal.inv (T.reciprocal p t τ))
    (C.adjugate (C.left p t τ)))

cayleyApply : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) (x : C.State) →
  T.step p t τ x ≡ C.apply (cayleyMatrix p t τ) x
cayleyApply p t τ x =
  trans (cong (C.apply (C.right p t τ))
    (divideApply (C.denominator p t τ) (C.Reciprocal.inv (T.reciprocal p t τ))
      (C.adjugate (C.left p t τ)) x))
    (compose (C.right p t τ) _ x)

liftMatrix : C.Matrix → Density
liftMatrix m gp gp = m B.ket0 B.ket0
liftMatrix m gp gz = m B.ket0 B.ket1
liftMatrix m gp gm = m B.ket0 B.ket2
liftMatrix m gz gp = m B.ket1 B.ket0
liftMatrix m gz gz = m B.ket1 B.ket1
liftMatrix m gz gm = m B.ket1 B.ket2
liftMatrix m gm gp = m B.ket2 B.ket0
liftMatrix m gm gz = m B.ket2 B.ket1
liftMatrix m gm gm = m B.ket2 B.ket2
liftMatrix m ep ep = Q.complex 1ℚ 0ℚ
liftMatrix m ez ez = Q.complex 1ℚ 0ℚ
liftMatrix m em em = Q.complex 1ℚ 0ℚ
liftMatrix m shelf shelf = Q.complex 1ℚ 0ℚ
liftMatrix m _ _ = Q.complex 0ℚ 0ℚ

act : Density → G.Vector → G.Vector
act m x i = K.sumC (λ j → C.mul (m i j) (x j))

liftedVector : C.Matrix → G.Vector → G.Vector
liftedVector m x gp = C.at (C.apply m (G.ground x)) B.ket0
liftedVector m x gz = C.at (C.apply m (G.ground x)) B.ket1
liftedVector m x gm = C.at (C.apply m (G.ground x)) B.ket2
liftedVector m x ep = x ep
liftedVector m x ez = x ez
liftedVector m x em = x em
liftedVector m x shelf = x shelf

liftedApply : (m : C.Matrix) (x : G.Vector) (i : Level) →
  liftedVector m x i ≡ act (liftMatrix m) x i
liftedApply m x gp = cong₂ Q.complex
  (solve (Q.real (m B.ket0 B.ket0) ∷ Q.imag (m B.ket0 B.ket0) ∷ Q.real (m B.ket0 B.ket1) ∷ Q.imag (m B.ket0 B.ket1) ∷ Q.real (m B.ket0 B.ket2) ∷ Q.imag (m B.ket0 B.ket2) ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (Q.real (m B.ket0 B.ket0) ∷ Q.imag (m B.ket0 B.ket0) ∷ Q.real (m B.ket0 B.ket1) ∷ Q.imag (m B.ket0 B.ket1) ∷ Q.real (m B.ket0 B.ket2) ∷ Q.imag (m B.ket0 B.ket2) ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
liftedApply m x gz = cong₂ Q.complex
  (solve (Q.real (m B.ket1 B.ket0) ∷ Q.imag (m B.ket1 B.ket0) ∷ Q.real (m B.ket1 B.ket1) ∷ Q.imag (m B.ket1 B.ket1) ∷ Q.real (m B.ket1 B.ket2) ∷ Q.imag (m B.ket1 B.ket2) ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (Q.real (m B.ket1 B.ket0) ∷ Q.imag (m B.ket1 B.ket0) ∷ Q.real (m B.ket1 B.ket1) ∷ Q.imag (m B.ket1 B.ket1) ∷ Q.real (m B.ket1 B.ket2) ∷ Q.imag (m B.ket1 B.ket2) ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
liftedApply m x gm = cong₂ Q.complex
  (solve (Q.real (m B.ket2 B.ket0) ∷ Q.imag (m B.ket2 B.ket0) ∷ Q.real (m B.ket2 B.ket1) ∷ Q.imag (m B.ket2 B.ket1) ∷ Q.real (m B.ket2 B.ket2) ∷ Q.imag (m B.ket2 B.ket2) ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (Q.real (m B.ket2 B.ket0) ∷ Q.imag (m B.ket2 B.ket0) ∷ Q.real (m B.ket2 B.ket1) ∷ Q.imag (m B.ket2 B.ket1) ∷ Q.real (m B.ket2 B.ket2) ∷ Q.imag (m B.ket2 B.ket2) ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
liftedApply m x ep = cong₂ Q.complex
  (solve (Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
liftedApply m x ez = cong₂ Q.complex
  (solve (Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
liftedApply m x em = cong₂ Q.complex
  (solve (Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
liftedApply m x shelf = cong₂ Q.complex
  (solve (Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))

U : NV.AxialNV → H.Transverse → ℚ → Density
U p t τ = liftMatrix (cayleyMatrix p t τ)

actualVector : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ)
  (x : G.Vector) (i : Level) → G.coherentVector p t τ x i ≡ act (U p t τ) x i
actualVector p t τ x gp =
  trans (cong (λ v → C.at v B.ket0) (cayleyApply p t τ (G.ground x)))
    (liftedApply (cayleyMatrix p t τ) x gp)
actualVector p t τ x gz =
  trans (cong (λ v → C.at v B.ket1) (cayleyApply p t τ (G.ground x)))
    (liftedApply (cayleyMatrix p t τ) x gz)
actualVector p t τ x gm =
  trans (cong (λ v → C.at v B.ket2) (cayleyApply p t τ (G.ground x)))
    (liftedApply (cayleyMatrix p t τ) x gm)
actualVector p t τ x ep = liftedApply (cayleyMatrix p t τ) x ep
actualVector p t τ x ez = liftedApply (cayleyMatrix p t τ) x ez
actualVector p t τ x em = liftedApply (cayleyMatrix p t τ) x em
actualVector p t τ x shelf = liftedApply (cayleyMatrix p t τ) x shelf

leftAction : Density → Density → Density
leftAction m ρ i j = K.sumC (λ k → C.mul (m i k) (ρ k j))

rightAction : Density → Density → Density
rightAction m ρ i j = K.sumC (λ k → C.mul (ρ i k) (C.conjugate (m j k)))

conjugateAction : Density → Density → Density
conjugateAction m ρ = rightAction m (leftAction m ρ)

leftCross : (m : Density) (x y : G.Vector) (i j : Level) →
  leftAction m (G.cross x y) i j ≡ G.cross (act m x) y i j
leftCross m x y i j = cong₂ Q.complex
  (solve (Q.real (m i gp) ∷ Q.imag (m i gp) ∷ Q.real (m i gz) ∷ Q.imag (m i gz) ∷ Q.real (m i gm) ∷ Q.imag (m i gm) ∷ Q.real (m i ep) ∷ Q.imag (m i ep) ∷ Q.real (m i ez) ∷ Q.imag (m i ez) ∷ Q.real (m i em) ∷ Q.imag (m i em) ∷ Q.real (m i shelf) ∷ Q.imag (m i shelf) ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y j) ∷ Q.imag (y j) ∷ []))
  (solve (Q.real (m i gp) ∷ Q.imag (m i gp) ∷ Q.real (m i gz) ∷ Q.imag (m i gz) ∷ Q.real (m i gm) ∷ Q.imag (m i gm) ∷ Q.real (m i ep) ∷ Q.imag (m i ep) ∷ Q.real (m i ez) ∷ Q.imag (m i ez) ∷ Q.real (m i em) ∷ Q.imag (m i em) ∷ Q.real (m i shelf) ∷ Q.imag (m i shelf) ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y j) ∷ Q.imag (y j) ∷ []))

rightCross : (m : Density) (x y : G.Vector) (i j : Level) →
  rightAction m (G.cross x y) i j ≡ G.cross x (act m y) i j
rightCross m x y i j = cong₂ Q.complex
  (solve (Q.real (m j gp) ∷ Q.imag (m j gp) ∷ Q.real (m j gz) ∷ Q.imag (m j gz) ∷ Q.real (m j gm) ∷ Q.imag (m j gm) ∷ Q.real (m j ep) ∷ Q.imag (m j ep) ∷ Q.real (m j ez) ∷ Q.imag (m j ez) ∷ Q.real (m j em) ∷ Q.imag (m j em) ∷ Q.real (m j shelf) ∷ Q.imag (m j shelf) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ Q.real (x i) ∷ Q.imag (x i) ∷ []))
  (solve (Q.real (m j gp) ∷ Q.imag (m j gp) ∷ Q.real (m j gz) ∷ Q.imag (m j gz) ∷ Q.real (m j gm) ∷ Q.imag (m j gm) ∷ Q.real (m j ep) ∷ Q.imag (m j ep) ∷ Q.real (m j ez) ∷ Q.imag (m j ez) ∷ Q.real (m j em) ∷ Q.imag (m j em) ∷ Q.real (m j shelf) ∷ Q.imag (m j shelf) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ Q.real (x i) ∷ Q.imag (x i) ∷ []))

rightCong : (m ρ σ : Density) → (∀ i j → ρ i j ≡ σ i j) →
  (i j : Level) → rightAction m ρ i j ≡ rightAction m σ i j
rightCong m ρ σ eq i j rewrite eq i gp | eq i gz | eq i gm | eq i ep | eq i ez | eq i em | eq i shelf = refl

leftCong : (m ρ σ : Density) → (∀ i j → ρ i j ≡ σ i j) →
  (i j : Level) → leftAction m ρ i j ≡ leftAction m σ i j
leftCong m ρ σ eq i j rewrite eq gp j | eq gz j | eq gm j | eq ep j | eq ez j | eq em j | eq shelf j = refl

conjugateCong : (m ρ σ : Density) → (∀ i j → ρ i j ≡ σ i j) →
  (i j : Level) → conjugateAction m ρ i j ≡ conjugateAction m σ i j
conjugateCong m ρ σ eq = rightCong m _ _ (leftCong m ρ σ eq)

crossConjugate : (m : Density) (x y : G.Vector) (i j : Level) →
  conjugateAction m (G.cross x y) i j ≡ G.cross (act m x) (act m y) i j
crossConjugate m x y i j =
  trans (rightCong m _ _ (leftCross m x y) i j) (rightCross m (act m x) y i j)

scaleD : ℚ → Density → Density
scaleD q ρ i j = C.scale q (ρ i j)

addD : Density → Density → Density
addD = S.addDensity

leftAdd : (m ρ σ : Density) (i j : Level) →
  leftAction m (addD ρ σ) i j ≡ C.add (leftAction m ρ i j) (leftAction m σ i j)
leftAdd m ρ σ i j = cong₂ Q.complex
  (solve (Q.real (m i gp) ∷ Q.imag (m i gp) ∷ Q.real (m i gz) ∷ Q.imag (m i gz) ∷ Q.real (m i gm) ∷ Q.imag (m i gm) ∷ Q.real (m i ep) ∷ Q.imag (m i ep) ∷ Q.real (m i ez) ∷ Q.imag (m i ez) ∷ Q.real (m i em) ∷ Q.imag (m i em) ∷ Q.real (m i shelf) ∷ Q.imag (m i shelf) ∷ Q.real (ρ gp j) ∷ Q.imag (ρ gp j) ∷ Q.real (ρ gz j) ∷ Q.imag (ρ gz j) ∷ Q.real (ρ gm j) ∷ Q.imag (ρ gm j) ∷ Q.real (ρ ep j) ∷ Q.imag (ρ ep j) ∷ Q.real (ρ ez j) ∷ Q.imag (ρ ez j) ∷ Q.real (ρ em j) ∷ Q.imag (ρ em j) ∷ Q.real (ρ shelf j) ∷ Q.imag (ρ shelf j) ∷ Q.real (σ gp j) ∷ Q.imag (σ gp j) ∷ Q.real (σ gz j) ∷ Q.imag (σ gz j) ∷ Q.real (σ gm j) ∷ Q.imag (σ gm j) ∷ Q.real (σ ep j) ∷ Q.imag (σ ep j) ∷ Q.real (σ ez j) ∷ Q.imag (σ ez j) ∷ Q.real (σ em j) ∷ Q.imag (σ em j) ∷ Q.real (σ shelf j) ∷ Q.imag (σ shelf j) ∷ []))
  (solve (Q.real (m i gp) ∷ Q.imag (m i gp) ∷ Q.real (m i gz) ∷ Q.imag (m i gz) ∷ Q.real (m i gm) ∷ Q.imag (m i gm) ∷ Q.real (m i ep) ∷ Q.imag (m i ep) ∷ Q.real (m i ez) ∷ Q.imag (m i ez) ∷ Q.real (m i em) ∷ Q.imag (m i em) ∷ Q.real (m i shelf) ∷ Q.imag (m i shelf) ∷ Q.real (ρ gp j) ∷ Q.imag (ρ gp j) ∷ Q.real (ρ gz j) ∷ Q.imag (ρ gz j) ∷ Q.real (ρ gm j) ∷ Q.imag (ρ gm j) ∷ Q.real (ρ ep j) ∷ Q.imag (ρ ep j) ∷ Q.real (ρ ez j) ∷ Q.imag (ρ ez j) ∷ Q.real (ρ em j) ∷ Q.imag (ρ em j) ∷ Q.real (ρ shelf j) ∷ Q.imag (ρ shelf j) ∷ Q.real (σ gp j) ∷ Q.imag (σ gp j) ∷ Q.real (σ gz j) ∷ Q.imag (σ gz j) ∷ Q.real (σ gm j) ∷ Q.imag (σ gm j) ∷ Q.real (σ ep j) ∷ Q.imag (σ ep j) ∷ Q.real (σ ez j) ∷ Q.imag (σ ez j) ∷ Q.real (σ em j) ∷ Q.imag (σ em j) ∷ Q.real (σ shelf j) ∷ Q.imag (σ shelf j) ∷ []))

leftScale : (m : Density) (q : ℚ) (ρ : Density) (i j : Level) →
  leftAction m (scaleD q ρ) i j ≡ C.scale q (leftAction m ρ i j)
leftScale m q ρ i j = cong₂ Q.complex
  (solve (q ∷ Q.real (m i gp) ∷ Q.imag (m i gp) ∷ Q.real (m i gz) ∷ Q.imag (m i gz) ∷ Q.real (m i gm) ∷ Q.imag (m i gm) ∷ Q.real (m i ep) ∷ Q.imag (m i ep) ∷ Q.real (m i ez) ∷ Q.imag (m i ez) ∷ Q.real (m i em) ∷ Q.imag (m i em) ∷ Q.real (m i shelf) ∷ Q.imag (m i shelf) ∷ Q.real (ρ gp j) ∷ Q.imag (ρ gp j) ∷ Q.real (ρ gz j) ∷ Q.imag (ρ gz j) ∷ Q.real (ρ gm j) ∷ Q.imag (ρ gm j) ∷ Q.real (ρ ep j) ∷ Q.imag (ρ ep j) ∷ Q.real (ρ ez j) ∷ Q.imag (ρ ez j) ∷ Q.real (ρ em j) ∷ Q.imag (ρ em j) ∷ Q.real (ρ shelf j) ∷ Q.imag (ρ shelf j) ∷ []))
  (solve (q ∷ Q.real (m i gp) ∷ Q.imag (m i gp) ∷ Q.real (m i gz) ∷ Q.imag (m i gz) ∷ Q.real (m i gm) ∷ Q.imag (m i gm) ∷ Q.real (m i ep) ∷ Q.imag (m i ep) ∷ Q.real (m i ez) ∷ Q.imag (m i ez) ∷ Q.real (m i em) ∷ Q.imag (m i em) ∷ Q.real (m i shelf) ∷ Q.imag (m i shelf) ∷ Q.real (ρ gp j) ∷ Q.imag (ρ gp j) ∷ Q.real (ρ gz j) ∷ Q.imag (ρ gz j) ∷ Q.real (ρ gm j) ∷ Q.imag (ρ gm j) ∷ Q.real (ρ ep j) ∷ Q.imag (ρ ep j) ∷ Q.real (ρ ez j) ∷ Q.imag (ρ ez j) ∷ Q.real (ρ em j) ∷ Q.imag (ρ em j) ∷ Q.real (ρ shelf j) ∷ Q.imag (ρ shelf j) ∷ []))

rightAdd : (m ρ σ : Density) (i j : Level) →
  rightAction m (addD ρ σ) i j ≡ C.add (rightAction m ρ i j) (rightAction m σ i j)
rightAdd m ρ σ i j = cong₂ Q.complex
  (solve (Q.real (m j gp) ∷ Q.imag (m j gp) ∷ Q.real (m j gz) ∷ Q.imag (m j gz) ∷ Q.real (m j gm) ∷ Q.imag (m j gm) ∷ Q.real (m j ep) ∷ Q.imag (m j ep) ∷ Q.real (m j ez) ∷ Q.imag (m j ez) ∷ Q.real (m j em) ∷ Q.imag (m j em) ∷ Q.real (m j shelf) ∷ Q.imag (m j shelf) ∷ Q.real (ρ i gp) ∷ Q.imag (ρ i gp) ∷ Q.real (ρ i gz) ∷ Q.imag (ρ i gz) ∷ Q.real (ρ i gm) ∷ Q.imag (ρ i gm) ∷ Q.real (ρ i ep) ∷ Q.imag (ρ i ep) ∷ Q.real (ρ i ez) ∷ Q.imag (ρ i ez) ∷ Q.real (ρ i em) ∷ Q.imag (ρ i em) ∷ Q.real (ρ i shelf) ∷ Q.imag (ρ i shelf) ∷ Q.real (σ i gp) ∷ Q.imag (σ i gp) ∷ Q.real (σ i gz) ∷ Q.imag (σ i gz) ∷ Q.real (σ i gm) ∷ Q.imag (σ i gm) ∷ Q.real (σ i ep) ∷ Q.imag (σ i ep) ∷ Q.real (σ i ez) ∷ Q.imag (σ i ez) ∷ Q.real (σ i em) ∷ Q.imag (σ i em) ∷ Q.real (σ i shelf) ∷ Q.imag (σ i shelf) ∷ []))
  (solve (Q.real (m j gp) ∷ Q.imag (m j gp) ∷ Q.real (m j gz) ∷ Q.imag (m j gz) ∷ Q.real (m j gm) ∷ Q.imag (m j gm) ∷ Q.real (m j ep) ∷ Q.imag (m j ep) ∷ Q.real (m j ez) ∷ Q.imag (m j ez) ∷ Q.real (m j em) ∷ Q.imag (m j em) ∷ Q.real (m j shelf) ∷ Q.imag (m j shelf) ∷ Q.real (ρ i gp) ∷ Q.imag (ρ i gp) ∷ Q.real (ρ i gz) ∷ Q.imag (ρ i gz) ∷ Q.real (ρ i gm) ∷ Q.imag (ρ i gm) ∷ Q.real (ρ i ep) ∷ Q.imag (ρ i ep) ∷ Q.real (ρ i ez) ∷ Q.imag (ρ i ez) ∷ Q.real (ρ i em) ∷ Q.imag (ρ i em) ∷ Q.real (ρ i shelf) ∷ Q.imag (ρ i shelf) ∷ Q.real (σ i gp) ∷ Q.imag (σ i gp) ∷ Q.real (σ i gz) ∷ Q.imag (σ i gz) ∷ Q.real (σ i gm) ∷ Q.imag (σ i gm) ∷ Q.real (σ i ep) ∷ Q.imag (σ i ep) ∷ Q.real (σ i ez) ∷ Q.imag (σ i ez) ∷ Q.real (σ i em) ∷ Q.imag (σ i em) ∷ Q.real (σ i shelf) ∷ Q.imag (σ i shelf) ∷ []))

rightScale : (m : Density) (q : ℚ) (ρ : Density) (i j : Level) →
  rightAction m (scaleD q ρ) i j ≡ C.scale q (rightAction m ρ i j)
rightScale m q ρ i j = cong₂ Q.complex
  (solve (q ∷ Q.real (m j gp) ∷ Q.imag (m j gp) ∷ Q.real (m j gz) ∷ Q.imag (m j gz) ∷ Q.real (m j gm) ∷ Q.imag (m j gm) ∷ Q.real (m j ep) ∷ Q.imag (m j ep) ∷ Q.real (m j ez) ∷ Q.imag (m j ez) ∷ Q.real (m j em) ∷ Q.imag (m j em) ∷ Q.real (m j shelf) ∷ Q.imag (m j shelf) ∷ Q.real (ρ i gp) ∷ Q.imag (ρ i gp) ∷ Q.real (ρ i gz) ∷ Q.imag (ρ i gz) ∷ Q.real (ρ i gm) ∷ Q.imag (ρ i gm) ∷ Q.real (ρ i ep) ∷ Q.imag (ρ i ep) ∷ Q.real (ρ i ez) ∷ Q.imag (ρ i ez) ∷ Q.real (ρ i em) ∷ Q.imag (ρ i em) ∷ Q.real (ρ i shelf) ∷ Q.imag (ρ i shelf) ∷ []))
  (solve (q ∷ Q.real (m j gp) ∷ Q.imag (m j gp) ∷ Q.real (m j gz) ∷ Q.imag (m j gz) ∷ Q.real (m j gm) ∷ Q.imag (m j gm) ∷ Q.real (m j ep) ∷ Q.imag (m j ep) ∷ Q.real (m j ez) ∷ Q.imag (m j ez) ∷ Q.real (m j em) ∷ Q.imag (m j em) ∷ Q.real (m j shelf) ∷ Q.imag (m j shelf) ∷ Q.real (ρ i gp) ∷ Q.imag (ρ i gp) ∷ Q.real (ρ i gz) ∷ Q.imag (ρ i gz) ∷ Q.real (ρ i gm) ∷ Q.imag (ρ i gm) ∷ Q.real (ρ i ep) ∷ Q.imag (ρ i ep) ∷ Q.real (ρ i ez) ∷ Q.imag (ρ i ez) ∷ Q.real (ρ i em) ∷ Q.imag (ρ i em) ∷ Q.real (ρ i shelf) ∷ Q.imag (ρ i shelf) ∷ []))


conjugateAdd : (m ρ σ : Density) (i j : Level) →
  conjugateAction m (addD ρ σ) i j ≡ C.add (conjugateAction m ρ i j) (conjugateAction m σ i j)
conjugateAdd m ρ σ i j =
  trans (rightCong m _ _ (leftAdd m ρ σ) i j) (rightAdd m _ _ i j)

conjugateScale : (m : Density) (q : ℚ) (ρ : Density) (i j : Level) →
  conjugateAction m (scaleD q ρ) i j ≡ C.scale q (conjugateAction m ρ i j)
conjugateScale m q ρ i j =
  trans (rightCong m _ _ (leftScale m q ρ) i j) (rightScale m q _ i j)

coherentBlock : ∀ {A : Set} (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ)
  (g : G.Gram A) (a b : A) (i j : Level) →
  G.block (G.coherentGram p t τ g) a b i j ≡
    conjugateAction (U p t τ) (G.block g a b) i j
coherentBlock p t τ (G.pure x) a b i j =
  trans (cong₂ C.mul (actualVector p t τ (x a) i)
    (cong C.conjugate (actualVector p t τ (x b) j)))
    (sym (crossConjugate (U p t τ) (x a) (x b) i j))
coherentBlock p t τ (G.weighted q nn g) a b i j =
  trans (cong (C.scale q) (coherentBlock p t τ g a b i j))
    (sym (conjugateScale (U p t τ) q (G.block g a b) i j))
coherentBlock p t τ (G.plus g f) a b i j =
  trans (cong₂ C.add (coherentBlock p t τ g a b i j) (coherentBlock p t τ f a b i j))
    (sym (conjugateAdd (U p t τ) (G.block g a b) (G.block f a b) i j))

-- Generic jump matrix map; same expression as K.channel with actual
-- stay and weight functions. Linearity independent of their values.
jumpMap : (Level → ℚ) → (Level → Level → ℚ) → Density → Density
jumpMap s w ρ i j = C.add (C.scale (s i * s j) (ρ i j))
  (C.scale (K.same i j) (K.sumC (λ k → C.scale (w k i) (ρ k k))))

jumpMapAdd : (s : Level → ℚ) (w : Level → Level → ℚ)
  (ρ σ : Density) (i j : Level) →
  jumpMap s w (addD ρ σ) i j ≡ C.add (jumpMap s w ρ i j) (jumpMap s w σ i j)
jumpMapAdd s w ρ σ i j = cong₂ Q.complex
  (solve (s i ∷ s j ∷ K.same i j ∷ w gp i ∷ w gz i ∷ w gm i ∷ w ep i ∷ w ez i ∷ w em i ∷ w shelf i ∷ Q.real (ρ i j) ∷ Q.imag (ρ i j) ∷ Q.real (σ i j) ∷ Q.imag (σ i j) ∷ Q.real (ρ gp gp) ∷ Q.imag (ρ gp gp) ∷ Q.real (σ gp gp) ∷ Q.imag (σ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.imag (ρ gz gz) ∷ Q.real (σ gz gz) ∷ Q.imag (σ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.imag (ρ gm gm) ∷ Q.real (σ gm gm) ∷ Q.imag (σ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.imag (ρ ep ep) ∷ Q.real (σ ep ep) ∷ Q.imag (σ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.imag (ρ ez ez) ∷ Q.real (σ ez ez) ∷ Q.imag (σ ez ez) ∷ Q.real (ρ em em) ∷ Q.imag (ρ em em) ∷ Q.real (σ em em) ∷ Q.imag (σ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.imag (ρ shelf shelf) ∷ Q.real (σ shelf shelf) ∷ Q.imag (σ shelf shelf) ∷ []))
  (solve (s i ∷ s j ∷ K.same i j ∷ w gp i ∷ w gz i ∷ w gm i ∷ w ep i ∷ w ez i ∷ w em i ∷ w shelf i ∷ Q.real (ρ i j) ∷ Q.imag (ρ i j) ∷ Q.real (σ i j) ∷ Q.imag (σ i j) ∷ Q.real (ρ gp gp) ∷ Q.imag (ρ gp gp) ∷ Q.real (σ gp gp) ∷ Q.imag (σ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.imag (ρ gz gz) ∷ Q.real (σ gz gz) ∷ Q.imag (σ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.imag (ρ gm gm) ∷ Q.real (σ gm gm) ∷ Q.imag (σ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.imag (ρ ep ep) ∷ Q.real (σ ep ep) ∷ Q.imag (σ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.imag (ρ ez ez) ∷ Q.real (σ ez ez) ∷ Q.imag (σ ez ez) ∷ Q.real (ρ em em) ∷ Q.imag (ρ em em) ∷ Q.real (σ em em) ∷ Q.imag (σ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.imag (ρ shelf shelf) ∷ Q.real (σ shelf shelf) ∷ Q.imag (σ shelf shelf) ∷ []))

jumpMapScale : (s : Level → ℚ) (w : Level → Level → ℚ)
  (q : ℚ) (ρ : Density) (i j : Level) →
  jumpMap s w (scaleD q ρ) i j ≡ C.scale q (jumpMap s w ρ i j)
jumpMapScale s w q ρ i j = cong₂ Q.complex
  (solve (q ∷ s i ∷ s j ∷ K.same i j ∷ w gp i ∷ w gz i ∷ w gm i ∷ w ep i ∷ w ez i ∷ w em i ∷ w shelf i ∷ Q.real (ρ i j) ∷ Q.imag (ρ i j) ∷ Q.real (ρ gp gp) ∷ Q.imag (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.imag (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.imag (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.imag (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.imag (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.imag (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.imag (ρ shelf shelf) ∷ []))
  (solve (q ∷ s i ∷ s j ∷ K.same i j ∷ w gp i ∷ w gz i ∷ w gm i ∷ w ep i ∷ w ez i ∷ w em i ∷ w shelf i ∷ Q.real (ρ i j) ∷ Q.imag (ρ i j) ∷ Q.real (ρ gp gp) ∷ Q.imag (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.imag (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.imag (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.imag (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.imag (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.imag (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.imag (ρ shelf shelf) ∷ []))

jumpCong : (r : O.Rates) (h : ℚ) (ρ σ : Density) →
  (∀ i j → ρ i j ≡ σ i j) → (i j : Level) →
  K.channel r h ρ i j ≡ K.channel r h σ i j
jumpCong r h ρ σ eq i j rewrite eq i j | eq gp gp | eq gz gz | eq gm gm | eq ep ep | eq ez ez | eq em em | eq shelf shelf = refl

jumpBlock : ∀ {A : Set} (r : O.Rates) (h : ℚ) (ok : K.AdmissibleStep r h)
  (g : G.Gram A) (a b : A) (i j : Level) →
  G.block (G.jumpGram r h ok g) a b i j ≡ K.channel r h (G.block g a b) i j
jumpBlock r h ok (G.pure x) a b i j = G.actualCross r h ok x a b i j
jumpBlock r h ok (G.weighted q nn g) a b i j =
  trans (cong (C.scale q) (jumpBlock r h ok g a b i j))
    (sym (jumpMapScale (K.stay r h) (K.weight r h) q (G.block g a b) i j))
jumpBlock r h ok (G.plus g f) a b i j =
  trans (cong₂ C.add (jumpBlock r h ok g a b i j) (jumpBlock r h ok f a b i j))
    (sym (jumpMapAdd (K.stay r h) (K.weight r h) (G.block g a b) (G.block f a b) i j))

densityStep : G.Interval → Density → Density
densityStep v ρ = K.channel (G.rates v) (G.jumpTime v)
  (conjugateAction (U (G.axial v) (G.transverse v) (G.cayleyTime v)) ρ)

stepBlock : ∀ {A : Set} (v : G.Interval) (g : G.Gram A) (a b : A) (i j : Level) →
  G.block (G.advance v g) a b i j ≡ densityStep v (G.block g a b) i j
stepBlock v g a b i j =
  trans (jumpBlock (G.rates v) (G.jumpTime v) (G.admissible v)
    (G.coherentGram (G.axial v) (G.transverse v) (G.cayleyTime v) g) a b i j)
    (jumpCong (G.rates v) (G.jumpTime v) _ _
      (coherentBlock (G.axial v) (G.transverse v) (G.cayleyTime v) g a b) i j)

densityCong : (v : G.Interval) (ρ σ : Density) → (∀ i j → ρ i j ≡ σ i j) →
  (i j : Level) → densityStep v ρ i j ≡ densityStep v σ i j
densityCong v ρ σ eq = jumpCong (G.rates v) (G.jumpTime v) _ _
  (conjugateCong (U (G.axial v) (G.transverse v) (G.cayleyTime v)) ρ σ eq)

representationIndependent : ∀ {A : Set} (v : G.Interval) (g f : G.Gram A)
  (a b : A) → (∀ i j → G.block g a b i j ≡ G.block f a b i j) →
  (i j : Level) → G.block (G.advance v g) a b i j ≡ G.block (G.advance v f) a b i j
representationIndependent v g f a b eq i j =
  trans (stepBlock v g a b i j)
    (trans (densityCong v _ _ eq i j) (sym (stepBlock v f a b i j)))
