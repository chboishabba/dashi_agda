module DASHI.Cognition.Teleodynamics.E8RamifiedLocalCharacterMaskExact where

-- JMD/DASHI, ChatGPT-assisted. Classical finite-group character sums.
-- The one-step ideal kernel is F3^4, NOT the global arbitrary-depth
-- additive group. Reuse the original exact cyclotomic orthogonality.
-- Native algebraic local mask only; the original integer phase
-- representation/conductor bridge belongs to #1579.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Vec using (Vec; []; _∷_)
import Agda.Builtin.Unit
import Data.Empty
open import Data.Rational.Base using (ℚ; 0ℚ; _*_; _/_)
open import Data.Integer using (+_)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as C
import DASHI.Physics.Closure.SSPPrimeLane369DepthWheelCantorBridge as P

third : ℚ
third = (+ 1) / 3

normalizedRow : C.Phase → C.Cyclotomic3
normalizedRow k = C.scaleC third (C.inner1 k P.phase-0)

-- Character restriction average on one cyclic coordinate.
rowMask : C.Phase → C.Cyclotomic3
rowMask P.phase-0 = C.oneC
rowMask P.phase-1 = C.zeroC
rowMask P.phase-2 = C.zeroC

rowExact : (k : C.Phase) → normalizedRow k ≡ rowMask k
rowExact P.phase-0 rewrite C.oneDimensionalCharacterOrthogonality P.phase-0 P.phase-0 =
  C.cyc-ext Ring.solve-∀ Ring.solve-∀
rowExact P.phase-1 rewrite C.oneDimensionalCharacterOrthogonality P.phase-1 P.phase-0 =
  C.cyc-ext Ring.solve-∀ Ring.solve-∀
rowExact P.phase-2 rewrite C.oneDimensionalCharacterOrthogonality P.phase-2 P.phase-0 =
  C.cyc-ext Ring.solve-∀ Ring.solve-∀

-- Retain the actual product of the four local cyclic restrictions;
-- this is a factorized sum over the adjacent 81-element kernel.
kernelAverage : ∀ {n} → Vec C.Phase n → C.Cyclotomic3
kernelAverage [] = C.oneC
kernelAverage (k ∷ ks) = normalizedRow k C.*C kernelAverage ks

mask : ∀ {n} → Vec C.Phase n → C.Cyclotomic3
mask [] = C.oneC
mask (k ∷ ks) = rowMask k C.*C mask ks

kernelMaskExact : ∀ {n} (ks : Vec C.Phase n) →
  kernelAverage ks ≡ mask ks
kernelMaskExact [] = refl
kernelMaskExact (k ∷ ks)
  rewrite rowExact k | kernelMaskExact ks = refl

leftOne : (a : C.Cyclotomic3) → C.oneC C.*C a ≡ a
leftOne (C.cyc a b) = C.cyc-ext Ring.solve-∀ Ring.solve-∀

leftZero : (a : C.Cyclotomic3) → C.zeroC C.*C a ≡ C.zeroC
leftZero (C.cyc a b) = C.cyc-ext Ring.solve-∀ Ring.solve-∀

rightZero : (a : C.Cyclotomic3) → a C.*C C.zeroC ≡ C.zeroC
rightZero (C.cyc a b) = C.cyc-ext Ring.solve-∀ Ring.solve-∀

allTrivial : ∀ {n} → Vec C.Phase n → Set
allTrivial [] = Agda.Builtin.Unit.⊤
allTrivial (P.phase-0 ∷ ks) = allTrivial ks
allTrivial (P.phase-1 ∷ ks) = Data.Empty.⊥
allTrivial (P.phase-2 ∷ ks) = Data.Empty.⊥

trivialMask : ∀ {n} (ks : Vec C.Phase n) →
  allTrivial ks → mask ks ≡ C.oneC
trivialMask [] p = refl
trivialMask (P.phase-0 ∷ ks) p rewrite trivialMask ks p = leftOne C.oneC
trivialMask (P.phase-1 ∷ ks) ()
trivialMask (P.phase-2 ∷ ks) ()

nontrivialMask : ∀ {n} (ks : Vec C.Phase n) →
  (allTrivial ks → Data.Empty.⊥) → mask ks ≡ C.zeroC
nontrivialMask [] p = Data.Empty.⊥-elim (p Agda.Builtin.Unit.tt)
nontrivialMask (P.phase-0 ∷ ks) p rewrite nontrivialMask ks p = rightZero C.oneC
nontrivialMask (P.phase-1 ∷ ks) p = leftZero (mask ks)
nontrivialMask (P.phase-2 ∷ ks) p = leftZero (mask ks)

kernel81 : Vec C.Phase 4 → C.Cyclotomic3
kernel81 = kernelAverage

keep81 : (ks : Vec C.Phase 4) → allTrivial ks → kernel81 ks ≡ C.oneC
keep81 ks p rewrite kernelMaskExact ks = trivialMask ks p

drop81 : (ks : Vec C.Phase 4) →
  (allTrivial ks → Data.Empty.⊥) → kernel81 ks ≡ C.zeroC
drop81 ks p rewrite kernelMaskExact ks = nontrivialMask ks p
