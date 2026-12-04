module DASHI.Physics.QuantumSensors.NVSevenLevelRationalChannelExact where

-- Finite trace-preserving jump channel on the actual seven-level lift.
-- For escape a_i, no-jump amplitude c_i=1-h*a_i/2, and directed
-- weight p_ij=h*r_ij*(1-h*a_i/4). Sum_j p_ij=1-c_i^2.
-- Nonnegative weights give a weighted Kraus representation (over
-- complex reals use sqrt(p_ij)); no rational square root required.
-- The explicit channel is first-order consistent with the source
-- dissipator, not the exact continuous semigroup.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer using (+_)
import Data.Rational as Rat
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; -_)
import Data.Rational.Properties as R
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans)
import DASHI.Physics.QuantumSensors.NVFiveLevelOpticalMasterExact as P
import DASHI.Physics.QuantumSensors.NVSevenLevelCoherentJumpLiftExact as S
import DASHI.Physics.QuantumSensors.NVTransversePreparationExact as Q
import DASHI.Physics.QuantumSensors.NVCayleyFullHamiltonianStepExact as C
open S using (Level; Density; gp; gz; gm; ep; ez; em; shelf)

quarter : ℚ
quarter = (+ 1) Rat./ 4

sum7 : (Level → ℚ) → ℚ
sum7 f = ((((((f gp + f gz) + f gm) + f ep) + f ez) + f em) + f shelf)

sumC : (Level → Q.Cℚ) → Q.Cℚ
sumC f = C.add (C.add (C.add (C.add (C.add (C.add (f gp) (f gz)) (f gm)) (f ep)) (f ez)) (f em)) (f shelf)

stay : P.Rates → ℚ → Level → ℚ
stay r h i = 1ℚ - S.half * h * S.out r i

slack : P.Rates → ℚ → Level → ℚ
slack r h i = 1ℚ - quarter * h * S.out r i

weight : P.Rates → ℚ → Level → Level → ℚ
weight r h i j = (h * S.rate r i j) * slack r h i

record AdmissibleStep (r : P.Rates) (h : ℚ) : Set where
  field
    timeNonnegative : 0ℚ ≤ h
    rateNonnegative : (i j : Level) → 0ℚ ≤ S.rate r i j
    slackNonnegative : (i : Level) → 0ℚ ≤ slack r h i
open AdmissibleStep public

weightNonnegative : (r : P.Rates) (h : ℚ) → AdmissibleStep r h →
  (i j : Level) → 0ℚ ≤ weight r h i j
weightNonnegative r h ok i j = R.0≤*0≤
  (R.0≤*0≤ (timeNonnegative ok) (rateNonnegative ok i j))
  (slackNonnegative ok i)

columnComplete : (r : P.Rates) (h : ℚ) (i : Level) →
  stay r h i * stay r h i + sum7 (weight r h i) ≡ 1ℚ
columnComplete r h i = solve (h ∷ S.rate r i gp ∷ S.rate r i gz ∷ S.rate r i gm ∷ S.rate r i ep ∷ S.rate r i ez ∷ S.rate r i em ∷ S.rate r i shelf ∷ [])

weightedIncoming : P.Rates → ℚ → Density → Level → Q.Cℚ
weightedIncoming r h ρ i =
  sumC (λ j → C.scale (weight r h j i) (ρ j j))

same : Level → Level → ℚ
same gp gp = 1ℚ
same gz gz = 1ℚ
same gm gm = 1ℚ
same ep ep = 1ℚ
same ez ez = 1ℚ
same em em = 1ℚ
same shelf shelf = 1ℚ
same _ _ = 0ℚ

channel : P.Rates → ℚ → Density → Density
channel r h ρ i j = C.add
  (C.scale (stay r h i * stay r h j) (ρ i j))
  (C.scale (same i j) (weightedIncoming r h ρ i))

-- The actual channel is D rho D* + sum p_ij E_ji rho E_ji*.
-- The first summand and the rank-one jump summands are also available
-- as vectors for arbitrary pure/Gram inputs.
Vector : Set
Vector = Level → Q.Cℚ

outer : Vector → Density
outer x i j = C.mul (x i) (C.conjugate (x j))

noJumpVector : P.Rates → ℚ → Vector → Vector
noJumpVector r h x i = C.scale (stay r h i) (x i)

jumpVector : Level → Level → Vector → Vector
jumpVector source target x i = C.scale (same target i) (x source)

pureKraus : P.Rates → ℚ → Vector → Density
pureKraus r h x i j = C.add (outer (noJumpVector r h x) i j)
  (sumC (λ a → sumC (λ b →
    C.scale (weight r h a b) (outer (jumpVector a b x) i j))))

-- All 49 output positions use the literal finite Kraus expansion.
pureKrausExact : (r : P.Rates) (h : ℚ) (x : Vector) (i j : Level) →
  channel r h (outer x) i j ≡ pureKraus r h x i j
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gp gp = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gp gz = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gp gm = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gp ep = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gp ez = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gp em = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gp shelf = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gz gp = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gz gz = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gz gm = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gz ep = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gz ez = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gz em = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gz shelf = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gm gp = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gm gz = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gm gm = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gm ep = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gm ez = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gm em = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x gm shelf = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x ep gp = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x ep gz = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x ep gm = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x ep ep = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x ep ez = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x ep em = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x ep shelf = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x ez gp = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x ez gz = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x ez gm = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x ez ep = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x ez ez = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x ez em = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x ez shelf = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x em gp = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x em gz = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x em gm = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x em ep = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x em ez = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x em em = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x em shelf = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x shelf gp = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x shelf gz = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x shelf gm = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x shelf ep = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x shelf ez = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x shelf em = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
pureKrausExact (P.rates p w f0 f1 i0 i1 s0 s1) h x shelf shelf = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (x gp) ∷ Q.imag (x gp) ∷ Q.real (x gz) ∷ Q.imag (x gz) ∷ Q.real (x gm) ∷ Q.imag (x gm) ∷ Q.real (x ep) ∷ Q.imag (x ep) ∷ Q.real (x ez) ∷ Q.imag (x ez) ∷ Q.real (x em) ∷ Q.imag (x em) ∷ Q.real (x shelf) ∷ Q.imag (x shelf) ∷ []))

-- First-order correction is explicit on the same matrix entries.
correctionIncoming : P.Rates → Density → Level → Q.Cℚ
correctionIncoming r ρ i =
  sumC (λ j → C.scale (quarter * S.rate r j i * S.out r j) (ρ j j))

remainder : P.Rates → Density → Density
remainder r ρ i j = C.sub
  (C.scale (quarter * S.out r i * S.out r j) (ρ i j))
  (C.scale (same i j) (correctionIncoming r ρ i))

firstOrder : (r : P.Rates) (h : ℚ) (ρ : Density) (i j : Level) →
  channel r h ρ i j ≡ C.add (C.add (ρ i j) (C.scale h (S.jump r ρ i j)))
    (C.scale (h * h) (remainder r ρ i j))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gp gp = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gp gz = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gp gz) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gp gz) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gp gm = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gp gm) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gp gm) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gp ep = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gp ep) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gp ep) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gp ez = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gp ez) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gp ez) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gp em = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gp em) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gp em) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gp shelf = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gp shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gp shelf) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gz gp = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gz gp) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gz gp) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gz gz = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gz gm = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gz gm) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gz gm) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gz ep = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gz ep) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gz ep) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gz ez = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gz ez) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gz ez) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gz em = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gz em) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gz em) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gz shelf = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gz shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gz shelf) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gm gp = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gm gp) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gm gp) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gm gz = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gm gz) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gm gz) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gm gm = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gm ep = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gm ep) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gm ep) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gm ez = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gm ez) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gm ez) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gm em = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gm em) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gm em) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ gm shelf = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ gm shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ gm shelf) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ ep gp = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ ep gp) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ ep gp) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ ep gz = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ ep gz) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ ep gz) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ ep gm = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ ep gm) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ ep gm) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ ep ep = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ ep ez = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ ep ez) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ ep ez) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ ep em = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ ep em) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ ep em) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ ep shelf = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ ep shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ ep shelf) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ ez gp = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ ez gp) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ ez gp) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ ez gz = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ ez gz) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ ez gz) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ ez gm = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ ez gm) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ ez gm) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ ez ep = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ ez ep) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ ez ep) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ ez ez = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ ez em = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ ez em) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ ez em) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ ez shelf = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ ez shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ ez shelf) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ em gp = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ em gp) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ em gp) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ em gz = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ em gz) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ em gz) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ em gm = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ em gm) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ em gm) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ em ep = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ em ep) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ em ep) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ em ez = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ em ez) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ em ez) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ em em = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ em shelf = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ em shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ em shelf) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ shelf gp = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ shelf gp) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ shelf gp) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ shelf gz = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ shelf gz) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ shelf gz) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ shelf gm = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ shelf gm) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ shelf gm) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ shelf ep = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ shelf ep) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ shelf ep) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ shelf ez = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ shelf ez) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ shelf ez) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ shelf em = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ Q.real (ρ shelf em) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ Q.imag (ρ shelf em) ∷ []))
firstOrder (P.rates p w f0 f1 i0 i1 s0 s1) h ρ shelf shelf = cong₂ Q.complex
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷ Q.imag (ρ gp gp) ∷ Q.imag (ρ gz gz) ∷ Q.imag (ρ gm gm) ∷ Q.imag (ρ ep ep) ∷ Q.imag (ρ ez ez) ∷ Q.imag (ρ em em) ∷ Q.imag (ρ shelf shelf) ∷ []))

channelMass : (r : P.Rates) (h : ℚ) (ρ : Density) →
  S.mass (channel r h ρ) ≡ S.mass ρ
channelMass (P.rates p w f0 f1 i0 i1 s0 s1) h ρ =
  solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ h ∷
    Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ [])
