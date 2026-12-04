module DASHI.Physics.QuantumSensors.NVCayleyFullHamiltonianStepExact where

-- Full selected finite NV Hermitian Hamiltonian, rational Cayley time
-- discretization. Unlike the previous normalized Euler ray, the
-- midpoint update preserves norm for every complex three-vector.
-- Classical Cayley transform: (I+iτH)^-1(I-iτH), not exp(-2iτH).
-- Adjugate producer is division-free; physical calibration and the
-- native proof that the scalar denominator is never zero are separate.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import DASHI.Algebra.Quantum.FiniteQutrit as B
import DASHI.Physics.QuantumSensors.NVSpinOneAxialExact as NV
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Physics.QuantumSensors.NVTransversePreparationExact as C
import DASHI.Physics.QuantumSensors.NVOpticalPhotonReadoutExact as O
open C using (Cℚ; complex; real; imag; modulusSquared)
open B using (QutritBasis; ket0; ket1; ket2)

add sub mul : Cℚ → Cℚ → Cℚ
add (complex a b) (complex c d) = complex (a + c) (b + d)
sub (complex a b) (complex c d) = complex (a - c) (b - d)
mul (complex a b) (complex c d) = complex (a * c - b * d) (a * d + b * c)

conjugate : Cℚ → Cℚ
conjugate (complex a b) = complex a (- b)

scale : ℚ → Cℚ → Cℚ
scale t (complex a b) = complex (t * a) (t * b)

imaginaryScale : ℚ → Cℚ → Cℚ
imaginaryScale t (complex a b) = complex (- (t * b)) (t * a)

record State : Set where
  constructor state
  field
    plus neutral minus : Cℚ
open State

at : State → QutritBasis → Cℚ
at s ket0 = plus s
at s ket1 = neutral s
at s ket2 = minus s

build : (QutritBasis → Cℚ) → State
build f = state (f ket0) (f ket1) (f ket2)

norm : State → ℚ
norm s = modulusSquared (plus s) + modulusSquared (neutral s) + modulusSquared (minus s)

Matrix : Set
Matrix = QutritBasis → QutritBasis → Cℚ

apply : Matrix → State → State
apply m x = build (λ i → add (add (mul (m i ket0) (plus x))
                                      (mul (m i ket1) (neutral x)))
                                 (mul (m i ket2) (minus x)))

hamiltonian : NV.AxialNV → H.Transverse → Matrix
hamiltonian p t i j = complex (H.realEntry p t i j) (H.imagEntry t i j)

delta : QutritBasis → QutritBasis → Cℚ
delta ket0 ket0 = complex 1ℚ 0ℚ
delta ket1 ket1 = complex 1ℚ 0ℚ
delta ket2 ket2 = complex 1ℚ 0ℚ
delta _ _ = complex 0ℚ 0ℚ

left : NV.AxialNV → H.Transverse → ℚ → Matrix
left p t τ i j = add (delta i j) (imaginaryScale τ (hamiltonian p t i j))

right : NV.AxialNV → H.Transverse → ℚ → Matrix
right p t τ i j = sub (delta i j) (imaginaryScale τ (hamiltonian p t i j))

before after : NV.AxialNV → H.Transverse → ℚ → State → State
before p t τ = apply (left p t τ)
after p t τ = apply (right p t τ)

-- The actual full matrix is consumed on BOTH sides of the step.
-- Expansion is the finite Hermitian midpoint norm identity.
normPreserved : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) (m : State) →
  norm (before p t τ m) ≡ norm (after p t τ m)
normPreserved (NV.axial-nv d g b) (H.transverse u v e f) τ
  (state (complex a c) (complex j k) (complex l n)) =
  solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ τ ∷ a ∷ c ∷ j ∷ k ∷ l ∷ n ∷ [])

-- Reversing the signed midpoint step swaps the two endpoints.
reverseAt : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) (m : State)
  (i : QutritBasis) → at (before p t (- τ) m) i ≡ at (after p t τ m) i
reverseAt (NV.axial-nv d g b) (H.transverse u v e f) τ
  (state (complex a c) (complex j k) (complex l n)) ket0 =
  cong₂ complex (solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ τ ∷ a ∷ c ∷ j ∷ k ∷ l ∷ n ∷ []))
    (solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ τ ∷ a ∷ c ∷ j ∷ k ∷ l ∷ n ∷ []))
reverseAt (NV.axial-nv d g b) (H.transverse u v e f) τ
  (state (complex a c) (complex j k) (complex l n)) ket1 =
  cong₂ complex (solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ τ ∷ a ∷ c ∷ j ∷ k ∷ l ∷ n ∷ []))
    (solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ τ ∷ a ∷ c ∷ j ∷ k ∷ l ∷ n ∷ []))
reverseAt (NV.axial-nv d g b) (H.transverse u v e f) τ
  (state (complex a c) (complex j k) (complex l n)) ket2 =
  cong₂ complex (solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ τ ∷ a ∷ c ∷ j ∷ k ∷ l ∷ n ∷ []))
    (solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ τ ∷ a ∷ c ∷ j ∷ k ∷ l ∷ n ∷ []))

next : QutritBasis → QutritBasis
next ket0 = ket1
next ket1 = ket2
next ket2 = ket0

-- Cyclic-index minors include the cofactor sign by the cyclic order.
adjugate : Matrix → Matrix
adjugate m i j =
  sub (mul (m (next j) (next i)) (m (next (next j)) (next (next i))))
      (mul (m (next j) (next (next i))) (m (next (next j)) (next i)))

determinant : Matrix → Cℚ
determinant m =
  add (add (mul (m ket0 ket0) (adjugate m ket0 ket0))
           (mul (m ket0 ket1) (adjugate m ket1 ket0)))
      (mul (m ket0 ket2) (adjugate m ket2 ket0))

midNumerator : NV.AxialNV → H.Transverse → ℚ → State → State
midNumerator p t τ x = apply (adjugate (left p t τ)) x

denominator : NV.AxialNV → H.Transverse → ℚ → Cℚ
denominator p t τ = determinant (left p t τ)

-- Native producer is A^-1 x in homogeneous coordinates. These three
-- component identities bind the actual adjugate to the source matrix,
-- rather than requiring an externally supplied midpoint.
midNumeratorLaw : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ)
  (x : State) (i : QutritBasis) →
  at (before p t τ (midNumerator p t τ x)) i ≡ mul (denominator p t τ) (at x i)
midNumeratorLaw (NV.axial-nv d g b) (H.transverse u v e f) τ
  (state (complex a c) (complex j k) (complex l n)) ket0 =
  cong₂ complex (solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ τ ∷ a ∷ c ∷ j ∷ k ∷ l ∷ n ∷ []))
    (solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ τ ∷ a ∷ c ∷ j ∷ k ∷ l ∷ n ∷ []))
midNumeratorLaw (NV.axial-nv d g b) (H.transverse u v e f) τ
  (state (complex a c) (complex j k) (complex l n)) ket1 =
  cong₂ complex (solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ τ ∷ a ∷ c ∷ j ∷ k ∷ l ∷ n ∷ []))
    (solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ τ ∷ a ∷ c ∷ j ∷ k ∷ l ∷ n ∷ []))
midNumeratorLaw (NV.axial-nv d g b) (H.transverse u v e f) τ
  (state (complex a c) (complex j k) (complex l n)) ket2 =
  cong₂ complex (solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ τ ∷ a ∷ c ∷ j ∷ k ∷ l ∷ n ∷ []))
    (solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷ τ ∷ a ∷ c ∷ j ∷ k ∷ l ∷ n ∷ []))

record Reciprocal (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) : Set where
  constructor reciprocal
  field
    inv : ℚ
    invLaw : inv * modulusSquared (denominator p t τ) ≡ 1ℚ
open Reciprocal

divideDet : Cℚ → ℚ → Cℚ → Cℚ
divideDet det r z = scale r (mul (conjugate det) z)

midpoint : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) →
  Reciprocal p t τ → State → State
midpoint p t τ r x =
  build (λ i → divideDet (denominator p t τ) (inv r) (at (midNumerator p t τ x) i))

step : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) →
  Reciprocal p t τ → State → State
step p t τ r x = after p t τ (midpoint p t τ r x)

-- The original optical detector sees the resulting neutral population.
-- For unit-normalized input, the normalized output population is
-- |neutral|². The producer and norm identity above are independent
-- of brightness or detector response.
photon : (p : NV.AxialNV) (t : H.Transverse) (τ : ℚ) →
  Reciprocal p t τ → State → O.OpticalDetector → ℚ
photon p t τ r x det =
  O.expectedCount det (O.canonicalPopulation (modulusSquared (neutral (step p t τ r x))))
