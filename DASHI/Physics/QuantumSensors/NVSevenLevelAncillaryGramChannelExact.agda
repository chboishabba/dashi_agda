module DASHI.Physics.QuantumSensors.NVSevenLevelAncillaryGramChannelExact where

-- Arbitrary ancillary index (in particular Fin n for every n).
-- A positive Gram representation is closed under the actual total
-- Cayley vector evolution and the original rational weighted jump.
-- Keep cross-ancilla coherences, not just separate population slices.
-- This is a selected finite split channel, not exp(h L).
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_)
import Data.Rational.Properties as R
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym; subst)
import DASHI.Physics.QuantumSensors.NVSevenLevelCoherentJumpLiftExact as S
import DASHI.Physics.QuantumSensors.NVSevenLevelRationalChannelExact as K
import DASHI.Physics.QuantumSensors.NVCayleyFullHamiltonianStepExact as C
import DASHI.Physics.QuantumSensors.NVCayleyTotalReciprocalExact as T
import DASHI.Physics.QuantumSensors.NVTransversePreparationExact as Q
import DASHI.Physics.QuantumSensors.NVSpinOneAxialExact as NV
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Physics.QuantumSensors.NVFiveLevelOpticalMasterExact as O
import DASHI.Physics.YangMills.BalabanRationalLDLCertificate as LDL
open S using (Level; Density; gp; gz; gm; ep; ez; em; shelf)

Vector : Set
Vector = K.Vector

cross : Vector → Vector → Density
cross x y i j = C.mul (x i) (C.conjugate (y j))

data Gram (A : Set) : Set where
  pure : (A → Vector) → Gram A
  weighted : (q : ℚ) → 0ℚ ≤ q → Gram A → Gram A
  plus : Gram A → Gram A → Gram A

block : ∀ {A} → Gram A → A → A → Density
block (pure x) a b = cross (x a) (x b)
block (weighted q _ g) a b i j = C.scale q (block g a b i j)
block (plus g f) a b i j = C.add (block g a b i j) (block f a b i j)

sumGram : ∀ {A} → (Level → Gram A) → Gram A
sumGram f = plus (plus (plus (plus (plus (plus (f gp) (f gz)) (f gm)) (f ep)) (f ez)) (f em)) (f shelf)

-- Full ground-block Cayley update and identity on the four spectators.
-- The same linear operator acts on every ancillary slice.
ground : Vector → C.State
ground x = C.state (x gp) (x gz) (x gm)

coherentVector : NV.AxialNV → H.Transverse → ℚ → Vector → Vector
coherentVector p t τ x gp = C.plus (T.step p t τ (ground x))
coherentVector p t τ x gz = C.neutral (T.step p t τ (ground x))
coherentVector p t τ x gm = C.minus (T.step p t τ (ground x))
coherentVector p t τ x ep = x ep
coherentVector p t τ x ez = x ez
coherentVector p t τ x em = x em
coherentVector p t τ x shelf = x shelf

coherentGram : ∀ {A} → NV.AxialNV → H.Transverse → ℚ → Gram A → Gram A
coherentGram p t τ (pure x) = pure (λ a → coherentVector p t τ (x a))
coherentGram p t τ (weighted q nn g) = weighted q nn (coherentGram p t τ g)
coherentGram p t τ (plus g f) = plus (coherentGram p t τ g) (coherentGram p t τ f)

jumpPure : ∀ {A} (r : O.Rates) (h : ℚ) → K.AdmissibleStep r h →
  (A → Vector) → Gram A
jumpPure r h ok x = plus (pure (λ a → K.noJumpVector r h (x a)))
  (sumGram (λ i → sumGram (λ j → weighted (K.weight r h i j)
    (K.weightNonnegative r h ok i j) (pure (λ a → K.jumpVector i j (x a))))))

jumpGram : ∀ {A} (r : O.Rates) (h : ℚ) → K.AdmissibleStep r h → Gram A → Gram A
jumpGram r h ok (pure x) = jumpPure r h ok x
jumpGram r h ok (weighted q nn g) = weighted q nn (jumpGram r h ok g)
jumpGram r h ok (plus g f) = plus (jumpGram r h ok g) (jumpGram r h ok f)

step : ∀ {A} (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ)
  (r : O.Rates) (h : ℚ) → K.AdmissibleStep r h → Gram A → Gram A
step p t τ r h ok g = jumpGram r h ok (coherentGram p t τ g)

-- Generic bilinear Kraus identity, for two potentially different
-- ancillary amplitudes. This is stronger than the pure diagonal
-- equality in the previous seven-level channel.
noJump : (Level → ℚ) → Vector → Vector
noJump s x i = C.scale (s i) (x i)

krausCross : (Level → ℚ) → (Level → Level → ℚ) → Vector → Vector → Density
krausCross s w x y i j = C.add (cross (noJump s x) (noJump s y) i j)
  (K.sumC (λ a → K.sumC (λ b →
    C.scale (w a b) (cross (K.jumpVector a b x) (K.jumpVector a b y) i j))))

directCross : (Level → ℚ) → (Level → Level → ℚ) → Vector → Vector → Density
directCross s w x y i j = C.add (C.scale (s i * s j) (cross x y i j))
  (C.scale (K.same i j) (K.sumC (λ a → C.scale (w a i) (cross x y a a))))

crossExact : (s : Level → ℚ) (w : Level → Level → ℚ)
  (x y : Vector) (i j : Level) → krausCross s w x y i j ≡ directCross s w x y i j
crossExact s w x y gp gp = cong₂ Q.complex
  (solve (s gp ∷ w gp gp ∷ w gz gp ∷ w gm gp ∷ w ep gp ∷ w ez gp ∷ w em gp ∷ w shelf gp ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gp ∷ w gp gp ∷ w gz gp ∷ w gm gp ∷ w ep gp ∷ w ez gp ∷ w em gp ∷ w shelf gp ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gp gz = cong₂ Q.complex
  (solve (s gp ∷ s gz ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gp ∷ s gz ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gp gm = cong₂ Q.complex
  (solve (s gp ∷ s gm ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gp ∷ s gm ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gp ep = cong₂ Q.complex
  (solve (s gp ∷ s ep ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gp ∷ s ep ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gp ez = cong₂ Q.complex
  (solve (s gp ∷ s ez ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gp ∷ s ez ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gp em = cong₂ Q.complex
  (solve (s gp ∷ s em ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gp ∷ s em ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gp shelf = cong₂ Q.complex
  (solve (s gp ∷ s shelf ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gp ∷ s shelf ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gz gp = cong₂ Q.complex
  (solve (s gz ∷ s gp ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gz ∷ s gp ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gz gz = cong₂ Q.complex
  (solve (s gz ∷ w gp gz ∷ w gz gz ∷ w gm gz ∷ w ep gz ∷ w ez gz ∷ w em gz ∷ w shelf gz ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gz ∷ w gp gz ∷ w gz gz ∷ w gm gz ∷ w ep gz ∷ w ez gz ∷ w em gz ∷ w shelf gz ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gz gm = cong₂ Q.complex
  (solve (s gz ∷ s gm ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gz ∷ s gm ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gz ep = cong₂ Q.complex
  (solve (s gz ∷ s ep ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gz ∷ s ep ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gz ez = cong₂ Q.complex
  (solve (s gz ∷ s ez ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gz ∷ s ez ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gz em = cong₂ Q.complex
  (solve (s gz ∷ s em ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gz ∷ s em ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gz shelf = cong₂ Q.complex
  (solve (s gz ∷ s shelf ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gz ∷ s shelf ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gm gp = cong₂ Q.complex
  (solve (s gm ∷ s gp ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gm ∷ s gp ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gm gz = cong₂ Q.complex
  (solve (s gm ∷ s gz ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gm ∷ s gz ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gm gm = cong₂ Q.complex
  (solve (s gm ∷ w gp gm ∷ w gz gm ∷ w gm gm ∷ w ep gm ∷ w ez gm ∷ w em gm ∷ w shelf gm ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gm ∷ w gp gm ∷ w gz gm ∷ w gm gm ∷ w ep gm ∷ w ez gm ∷ w em gm ∷ w shelf gm ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gm ep = cong₂ Q.complex
  (solve (s gm ∷ s ep ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gm ∷ s ep ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gm ez = cong₂ Q.complex
  (solve (s gm ∷ s ez ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gm ∷ s ez ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gm em = cong₂ Q.complex
  (solve (s gm ∷ s em ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gm ∷ s em ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y gm shelf = cong₂ Q.complex
  (solve (s gm ∷ s shelf ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s gm ∷ s shelf ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y ep gp = cong₂ Q.complex
  (solve (s ep ∷ s gp ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s ep ∷ s gp ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y ep gz = cong₂ Q.complex
  (solve (s ep ∷ s gz ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s ep ∷ s gz ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y ep gm = cong₂ Q.complex
  (solve (s ep ∷ s gm ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s ep ∷ s gm ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y ep ep = cong₂ Q.complex
  (solve (s ep ∷ w gp ep ∷ w gz ep ∷ w gm ep ∷ w ep ep ∷ w ez ep ∷ w em ep ∷ w shelf ep ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s ep ∷ w gp ep ∷ w gz ep ∷ w gm ep ∷ w ep ep ∷ w ez ep ∷ w em ep ∷ w shelf ep ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y ep ez = cong₂ Q.complex
  (solve (s ep ∷ s ez ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s ep ∷ s ez ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y ep em = cong₂ Q.complex
  (solve (s ep ∷ s em ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s ep ∷ s em ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y ep shelf = cong₂ Q.complex
  (solve (s ep ∷ s shelf ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s ep ∷ s shelf ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y ez gp = cong₂ Q.complex
  (solve (s ez ∷ s gp ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s ez ∷ s gp ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y ez gz = cong₂ Q.complex
  (solve (s ez ∷ s gz ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s ez ∷ s gz ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y ez gm = cong₂ Q.complex
  (solve (s ez ∷ s gm ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s ez ∷ s gm ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y ez ep = cong₂ Q.complex
  (solve (s ez ∷ s ep ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s ez ∷ s ep ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y ez ez = cong₂ Q.complex
  (solve (s ez ∷ w gp ez ∷ w gz ez ∷ w gm ez ∷ w ep ez ∷ w ez ez ∷ w em ez ∷ w shelf ez ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s ez ∷ w gp ez ∷ w gz ez ∷ w gm ez ∷ w ep ez ∷ w ez ez ∷ w em ez ∷ w shelf ez ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y ez em = cong₂ Q.complex
  (solve (s ez ∷ s em ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s ez ∷ s em ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y ez shelf = cong₂ Q.complex
  (solve (s ez ∷ s shelf ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s ez ∷ s shelf ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y em gp = cong₂ Q.complex
  (solve (s em ∷ s gp ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s em ∷ s gp ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y em gz = cong₂ Q.complex
  (solve (s em ∷ s gz ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s em ∷ s gz ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y em gm = cong₂ Q.complex
  (solve (s em ∷ s gm ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s em ∷ s gm ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y em ep = cong₂ Q.complex
  (solve (s em ∷ s ep ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s em ∷ s ep ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y em ez = cong₂ Q.complex
  (solve (s em ∷ s ez ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s em ∷ s ez ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y em em = cong₂ Q.complex
  (solve (s em ∷ w gp em ∷ w gz em ∷ w gm em ∷ w ep em ∷ w ez em ∷ w em em ∷ w shelf em ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s em ∷ w gp em ∷ w gz em ∷ w gm em ∷ w ep em ∷ w ez em ∷ w em em ∷ w shelf em ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y em shelf = cong₂ Q.complex
  (solve (s em ∷ s shelf ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s em ∷ s shelf ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y shelf gp = cong₂ Q.complex
  (solve (s shelf ∷ s gp ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s shelf ∷ s gp ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y shelf gz = cong₂ Q.complex
  (solve (s shelf ∷ s gz ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s shelf ∷ s gz ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y shelf gm = cong₂ Q.complex
  (solve (s shelf ∷ s gm ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s shelf ∷ s gm ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y shelf ep = cong₂ Q.complex
  (solve (s shelf ∷ s ep ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s shelf ∷ s ep ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y shelf ez = cong₂ Q.complex
  (solve (s shelf ∷ s ez ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s shelf ∷ s ez ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y shelf em = cong₂ Q.complex
  (solve (s shelf ∷ s em ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s shelf ∷ s em ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
crossExact s w x y shelf shelf = cong₂ Q.complex
  (solve (s shelf ∷ w gp shelf ∷ w gz shelf ∷ w gm shelf ∷ w ep shelf ∷ w ez shelf ∷ w em shelf ∷ w shelf shelf ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))
  (solve (s shelf ∷ w gp shelf ∷ w gz shelf ∷ w gm shelf ∷ w ep shelf ∷ w ez shelf ∷ w em shelf ∷ w shelf shelf ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (y gp) ∷ Q.imag (y gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (y gz) ∷ Q.imag (y gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (y gm) ∷ Q.imag (y gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (y ep) ∷ Q.imag (y ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (y ez) ∷ Q.imag (y ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (y em) ∷ Q.imag (y em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))

actualCross : ∀ {A} (r : O.Rates) (h : ℚ) (ok : K.AdmissibleStep r h)
  (x : A → Vector) (a b : A) (i j : Level) →
  block (jumpPure r h ok x) a b i j ≡ K.channel r h (cross (x a) (x b)) i j
actualCross r h ok x a b i j =
  crossExact (K.stay r h) (K.weight r h) (x a) (x b) i j

massCong : (x y : Density) → (∀ i → x i i ≡ y i i) → S.mass x ≡ S.mass y
massCong x y eq = cong O.totalMass (S.popCong
  (cong Q.real (eq gz))
  (cong₂ _+_ (cong Q.real (eq gp)) (cong Q.real (eq gm)))
  (cong Q.real (eq ez))
  (cong₂ _+_ (cong Q.real (eq ep)) (cong Q.real (eq em)))
  (cong Q.real (eq shelf)))

norm : Vector → ℚ
norm x = K.sum7 (λ i → Q.modulusSquared (x i))

outerMass : (x : Vector) → S.mass (cross x x) ≡ norm x
outerMass x = solve (Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ [])

coherentNorm : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) (x : Vector) →
  norm (coherentVector p t τ x) ≡ norm x
coherentNorm p t τ x =
  cong (λ n → n + Q.modulusSquared (x ep) + Q.modulusSquared (x ez) +
    Q.modulusSquared (x em) + Q.modulusSquared (x shelf))
    (T.stepNorm p t τ (ground x))

scaleDensity : ℚ → Density → Density
scaleDensity q ρ i j = C.scale q (ρ i j)

massScale : (q : ℚ) (ρ : Density) →
  S.mass (scaleDensity q ρ) ≡ q * S.mass ρ
massScale q ρ = solve (q ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ [])

sliceMass : ∀ {A} → Gram A → A → ℚ
sliceMass g a = S.mass (block g a a)

coherentMass : ∀ {A} (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ)
  (g : Gram A) (a : A) → sliceMass (coherentGram p t τ g) a ≡ sliceMass g a
coherentMass p t τ (pure x) a =
  trans (outerMass (coherentVector p t τ (x a)))
    (trans (coherentNorm p t τ (x a)) (sym (outerMass (x a))))
coherentMass p t τ (weighted q nn g) a =
  trans (massScale q (block (coherentGram p t τ g) a a))
    (trans (cong (q *_) (coherentMass p t τ g a)) (sym (massScale q (block g a a))))
coherentMass p t τ (plus g f) a =
  trans (S.massAdd (block (coherentGram p t τ g) a a) (block (coherentGram p t τ f) a a))
    (trans (cong₂ _+_ (coherentMass p t τ g a) (coherentMass p t τ f a))
      (sym (S.massAdd (block g a a) (block f a a))))

jumpMass : ∀ {A} (r : O.Rates) (h : ℚ) (ok : K.AdmissibleStep r h)
  (g : Gram A) (a : A) → sliceMass (jumpGram r h ok g) a ≡ sliceMass g a
jumpMass r h ok (pure x) a =
  trans (massCong (block (jumpPure r h ok x) a a) (K.channel r h (cross (x a) (x a)))
    (λ i → actualCross r h ok x a a i i))
    (K.channelMass r h (cross (x a) (x a)))
jumpMass r h ok (weighted q nn g) a =
  trans (massScale q (block (jumpGram r h ok g) a a))
    (trans (cong (q *_) (jumpMass r h ok g a)) (sym (massScale q (block g a a))))
jumpMass r h ok (plus g f) a =
  trans (S.massAdd (block (jumpGram r h ok g) a a) (block (jumpGram r h ok f) a a))
    (trans (cong₂ _+_ (jumpMass r h ok g a) (jumpMass r h ok f a))
      (sym (S.massAdd (block g a a) (block f a a))))

stepMass : ∀ {A} (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ)
  (r : O.Rates) (h : ℚ) (ok : K.AdmissibleStep r h) (g : Gram A) (a : A) →
  sliceMass (step p t τ r h ok g) a ≡ sliceMass g a
stepMass p t τ r h ok g a =
  trans (jumpMass r h ok (coherentGram p t τ g) a) (coherentMass p t τ g a)

-- Native nonnegative Gram/SOS witness for any test functional.
-- For a finite ancilla and a complex linear contraction this is the
-- usual Gram quadratic. No analytic factorization of arbitrary real
-- PSD matrices is asserted by the rational source.
modulusNN : (z : Q.Cℚ) → 0ℚ ≤ Q.modulusSquared z
modulusNN (Q.complex a b) =
  subst (λ x → x ≤ H.square a + H.square b) (R.+-identityˡ 0ℚ)
    (R.+-mono-≤ (LDL.squareNonnegative a) (LDL.squareNonnegative b))

gramTest : ∀ {A} → ((A → Vector) → Q.Cℚ) → Gram A → ℚ
gramTest f (pure x) = Q.modulusSquared (f x)
gramTest f (weighted q nn g) = q * gramTest f g
gramTest f (plus g k) = gramTest f g + gramTest f k

gramTestNN : ∀ {A} (f : (A → Vector) → Q.Cℚ) (g : Gram A) → 0ℚ ≤ gramTest f g
gramTestNN f (pure x) = modulusNN (f x)
gramTestNN f (weighted q nn g) = R.0≤*0≤ nn (gramTestNN f g)
gramTestNN f (plus g k) =
  subst (λ z → z ≤ gramTest f g + gramTest f k) (R.+-identityˡ 0ℚ)
    (R.+-mono-≤ (gramTestNN f g) (gramTestNN f k))

record Interval : Set where
  constructor interval
  field
    axial : NV.AxialNV
    transverse : H.Transverse
    cayleyTime : ℚ
    rates : O.Rates
    jumpTime : ℚ
    admissible : K.AdmissibleStep rates jumpTime
open Interval public

advance : ∀ {A} → Interval → Gram A → Gram A
advance i = step (axial i) (transverse i) (cayleyTime i) (rates i) (jumpTime i) (admissible i)

history : ∀ {A} → List Interval → Gram A → Gram A
history [] g = g
history (i ∷ is) g = history is (advance i g)

historyMass : ∀ {A} (is : List Interval) (g : Gram A) (a : A) →
  sliceMass (history is g) a ≡ sliceMass g a
historyMass [] g a = refl
historyMass (i ∷ is) g a =
  trans (historyMass is (advance i g) a)
    (stepMass (axial i) (transverse i) (cayleyTime i) (rates i) (jumpTime i) (admissible i) g a)

photon : ∀ {A} → List Interval → Gram A → A → O.Rates → O.PhotonCollection → ℚ
photon is g a r d = O.expectedPhotonRate d r (S.lump (block (history is g) a a))
