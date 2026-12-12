module DASHI.Physics.QuantumSensors.NVSevenLevelCoherentJumpLiftExact where

-- Selected mathematical lift of the original five-level optical rates.
-- Retain m=±1 in ground/excited blocks separately. Classical rank-one
-- jump Lindblad generator plus the original ground Hamiltonian.
-- This is not a calibrated seven-level device model, and microwave
-- incoherent exchange is a separate source from the coherent Hamiltonian.
-- No positivity claim for unrestricted Euler steps.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer using (+_)
import Data.Rational as Rat
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; trans)
import DASHI.Algebra.Quantum.FiniteQutrit as B
import DASHI.Physics.QuantumSensors.NVSpinOneAxialExact as NV
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Physics.QuantumSensors.NVFiveLevelOpticalMasterExact as P
import DASHI.Physics.QuantumSensors.NVTransversePreparationExact as Q
import DASHI.Physics.QuantumSensors.NVCayleyFullHamiltonianStepExact as C

data Level : Set where
  gp gz gm ep ez em shelf : Level

Density : Set
Density = Level → Level → Q.Cℚ

half : ℚ
half = (+ 1) Rat./ 2

rate : P.Rates → Level → Level → ℚ
rate r gz ez = P.pump r
rate r gp ep = P.pump r
rate r gm em = P.pump r
rate r ez gz = P.fluorescence0 r
rate r ep gp = P.fluorescence1 r
rate r em gm = P.fluorescence1 r
rate r ez shelf = P.isc0 r
rate r ep shelf = P.isc1 r
rate r em shelf = P.isc1 r
rate r shelf gz = P.shelfTo0 r
rate r shelf gp = half * P.shelfTo1 r
rate r shelf gm = half * P.shelfTo1 r
rate r gz gp = half * P.microwave r
rate r gz gm = half * P.microwave r
rate r gp gz = P.microwave r
rate r gm gz = P.microwave r
rate r _ _ = 0ℚ

out : P.Rates → Level → ℚ
out r i = ((((((rate r i gp + rate r i gz) + rate r i gm) + rate r i ep) + rate r i ez) + rate r i em) + rate r i shelf)

incoming : P.Rates → Density → Level → Q.Cℚ
incoming r ρ i = C.add (C.add (C.add (C.add (C.add (C.add (C.scale (rate r gp i) (ρ gp gp)) (C.scale (rate r gz i) (ρ gz gz))) (C.scale (rate r gm i) (ρ gm gm))) (C.scale (rate r ep i) (ρ ep ep))) (C.scale (rate r ez i) (ρ ez ez))) (C.scale (rate r em i) (ρ em em))) (C.scale (rate r shelf i) (ρ shelf shelf))

diagJump : P.Rates → Density → Level → Q.Cℚ
diagJump r ρ i = C.sub (incoming r ρ i) (C.scale (out r i) (ρ i i))

jump : P.Rates → Density → Density
jump r ρ gp gp = diagJump r ρ gp
jump r ρ gz gz = diagJump r ρ gz
jump r ρ gm gm = diagJump r ρ gm
jump r ρ ep ep = diagJump r ρ ep
jump r ρ ez ez = diagJump r ρ ez
jump r ρ em em = diagJump r ρ em
jump r ρ shelf shelf = diagJump r ρ shelf
jump r ρ i j = C.scale (- (half * (out r i + out r j))) (ρ i j)

lump : Density → P.Populations
lump ρ = P.populations (Q.real (ρ gz gz))
  (Q.real (ρ gp gp) + Q.real (ρ gm gm))
  (Q.real (ρ ez ez)) (Q.real (ρ ep ep) + Q.real (ρ em em))
  (Q.real (ρ shelf shelf))

popCong : ∀ {a b c d e A B C D E : ℚ} →
  a ≡ A → b ≡ B → c ≡ C → d ≡ D → e ≡ E →
  P.populations a b c d e ≡ P.populations A B C D E
popCong refl refl refl refl refl = refl

-- The chosen seven-level rank-one jump generator is exactly lumpable
-- to the original source, for arbitrary fine density diagonals.
jumpLumps : (r : P.Rates) (ρ : Density) →
  lump (jump r ρ) ≡ P.derivative r (lump ρ)
jumpLumps (P.rates p w f0 f1 i0 i1 s0 s1) ρ = popCong
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ []))
  (solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ Q.real (ρ gp gp) ∷ Q.real (ρ gz gz) ∷ Q.real (ρ gm gm) ∷ Q.real (ρ ep ep) ∷ Q.real (ρ ez ez) ∷ Q.real (ρ em em) ∷ Q.real (ρ shelf shelf) ∷ []))

-- Retain full ground 3×3 coherent action; spectators have zero
-- coherent energy in this selected model. Actual optical driving
-- beyond rank-one incoherent jumps is a different physical source.
groundH : NV.AxialNV → H.Transverse → Density
groundH p t gp gp = C.hamiltonian p t B.ket0 B.ket0
groundH p t gp gz = C.hamiltonian p t B.ket0 B.ket1
groundH p t gp gm = C.hamiltonian p t B.ket0 B.ket2
groundH p t gz gp = C.hamiltonian p t B.ket1 B.ket0
groundH p t gz gz = C.hamiltonian p t B.ket1 B.ket1
groundH p t gz gm = C.hamiltonian p t B.ket1 B.ket2
groundH p t gm gp = C.hamiltonian p t B.ket2 B.ket0
groundH p t gm gz = C.hamiltonian p t B.ket2 B.ket1
groundH p t gm gm = C.hamiltonian p t B.ket2 B.ket2
groundH p t _ _ = Q.complex 0ℚ 0ℚ

multiply : Density → Density → Density
multiply a b i j = C.add (C.add (C.add (C.add (C.add (C.add (C.mul (a i gp) (b gp j)) (C.mul (a i gz) (b gz j))) (C.mul (a i gm) (b gm j))) (C.mul (a i ep) (b ep j))) (C.mul (a i ez) (b ez j))) (C.mul (a i em) (b em j))) (C.mul (a i shelf) (b shelf j))

coherent : Density → Density → Density
coherent h ρ i j =
  C.imaginaryScale (- ((+ 1) Rat./ 1)) (C.sub (multiply h ρ i j) (multiply ρ h i j))

generator : NV.AxialNV → H.Transverse → P.Rates → Density → Density
generator p t r ρ i j =
  C.add (coherent (groundH p t) ρ i j) (jump r ρ i j)

mass : Density → ℚ
mass ρ = P.totalMass (lump ρ)

-- Trace of -i[H,rho] vanishes for the actual ground-block matrix.
coherentMass : (p : NV.AxialNV) (t : H.Transverse) (ρ : Density) →
  mass (coherent (groundH p t) ρ) ≡ 0ℚ
coherentMass (NV.axial-nv d g b) (H.transverse u v e f) ρ =
  solve (d ∷ g ∷ b ∷ u ∷ v ∷ e ∷ f ∷
    Q.real (ρ gp gp) ∷
    Q.imag (ρ gp gp) ∷
    Q.real (ρ gp gz) ∷
    Q.imag (ρ gp gz) ∷
    Q.real (ρ gp gm) ∷
    Q.imag (ρ gp gm) ∷
    Q.real (ρ gz gp) ∷
    Q.imag (ρ gz gp) ∷
    Q.real (ρ gz gz) ∷
    Q.imag (ρ gz gz) ∷
    Q.real (ρ gz gm) ∷
    Q.imag (ρ gz gm) ∷
    Q.real (ρ gm gp) ∷
    Q.imag (ρ gm gp) ∷
    Q.real (ρ gm gz) ∷
    Q.imag (ρ gm gz) ∷
    Q.real (ρ gm gm) ∷
    Q.imag (ρ gm gm) ∷ [])

jumpMass : (r : P.Rates) (ρ : Density) → mass (jump r ρ) ≡ 0ℚ
jumpMass r ρ = trans (cong P.totalMass (jumpLumps r ρ))
  (P.massConservedInfinitesimally r (lump ρ))

addDensity : Density → Density → Density
addDensity a b i j = C.add (a i j) (b i j)

massAdd : (a b : Density) → mass (addDensity a b) ≡ mass a + mass b
massAdd a b = solve (Q.real (a gp gp) ∷ Q.real (a gz gz) ∷ Q.real (a gm gm) ∷ Q.real (a ep ep) ∷ Q.real (a ez ez) ∷ Q.real (a em em) ∷ Q.real (a shelf shelf) ∷ Q.real (b gp gp) ∷ Q.real (b gz gz) ∷ Q.real (b gm gm) ∷ Q.real (b ep ep) ∷ Q.real (b ez ez) ∷ Q.real (b em em) ∷ Q.real (b shelf shelf) ∷ [])

generatorMass : (p : NV.AxialNV) (t : H.Transverse) (r : P.Rates) (ρ : Density) →
  mass (generator p t r ρ) ≡ 0ℚ
generatorMass p t r ρ rewrite massAdd (coherent (groundH p t) ρ) (jump r ρ)
  | coherentMass p t ρ | jumpMass r ρ = refl

-- A classical population consumer is not sufficient for general
-- coherent evolution: the generator retains off-diagonal entries.
-- Positivity of the continuous semigroup follows from the GKSL form
-- when all rates are nonnegative, but its analytic formalization,
-- exact exponential or CPTP discretization are not paid here.
