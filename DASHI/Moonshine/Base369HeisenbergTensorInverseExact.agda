module DASHI.Moonshine.Base369HeisenbergTensorInverseExact where

-- Extend the original C3CubeCyclotomicFourierExact inverse proof to
-- arbitrary tensor depth. No new scalar or cyclic FFT semantics.
-- Johl Brown / DASHI, ChatGPT-assisted, 2026-12-12.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as C
import DASHI.Moonshine.C3CyclotomicAmplitudeAlgebraExact as M
import DASHI.Moonshine.Monster3BFiniteSchrodingerFunctionModuleExact as S

toTensorScalar : M.Cyclotomic3 → C.Cyclotomic3
toTensorScalar (M.cyclotomic3 a b) = C.cyc a b
fromTensorScalar : C.Cyclotomic3 → M.Cyclotomic3
fromTensorScalar (C.cyc a b) = M.cyclotomic3 a b

scalarRoundTrip : (x : M.Cyclotomic3) → fromTensorScalar (toTensorScalar x) ≡ x
scalarRoundTrip (M.cyclotomic3 a b) = refl
tensorScalarRoundTrip : (x : C.Cyclotomic3) → toTensorScalar (fromTensorScalar x) ≡ x
tensorScalarRoundTrip (C.cyc a b) = refl

scalarProduct : (x y : M.Cyclotomic3) →
  toTensorScalar (M.multiply x y) ≡ C._*C_ (toTensorScalar x) (toTensorScalar y)
scalarProduct (M.cyclotomic3 a b) (M.cyclotomic3 c d) = refl
scalarSum : (x y : M.Cyclotomic3) →
  toTensorScalar (S.addC3 x y) ≡ C._+C_ (toTensorScalar x) (toTensorScalar y)
scalarSum (M.cyclotomic3 a b) (M.cyclotomic3 c d) = refl

swap : ∀ {A} → C.Triple A → C.Triple A
swap (C.triple a b c) = C.triple a c b
swapTwice : ∀ {A} (x : C.Triple A) → swap (swap x) ≡ x
swapTwice (C.triple a b c) = refl

Leaf : Set
Leaf = C.Triple C.Cyclotomic3 → C.Triple C.Cyclotomic3

-- Source forward1 is NEGATIVE exponent; native Heisenberg is positive.
positive : Leaf
positive x = swap (C.forward1 x)
negativeNormalized : Leaf
negativeNormalized x = C.inverse1 (swap x)

leafInverse : (x : C.Triple C.Cyclotomic3) → negativeNormalized (positive x) ≡ x
leafInverse x rewrite swapTwice (C.forward1 x) = C.oneDimensionalFourierInversion x
leafForward : (x : C.Triple C.Cyclotomic3) → positive (negativeNormalized x) ≡ x
leafForward x rewrite C.oneDimensionalFourierForwardInverse (swap x) = swapTwice x

Tensor : Nat → Set
Tensor zero = C.Cyclotomic3
Tensor (suc n) = C.Triple (Tensor n)

-- Act on the outside digit, independently for every inside address.
-- The actual transpose2 and mapTriple are the source donor.
outer : (n : Nat) → Leaf → C.Triple (Tensor n) → C.Triple (Tensor n)
outer zero f x = f x
outer (suc n) f x = C.transpose2 (C.mapTriple (outer n f) (C.transpose2 x))

outerRoundTrip : (n : Nat) (f g : Leaf) →
  ((x : C.Triple C.Cyclotomic3) → g (f x) ≡ x) →
  (x : C.Triple (Tensor n)) → outer n g (outer n f x) ≡ x
outerRoundTrip zero f g p x = p x
outerRoundTrip (suc n) f g p x
  rewrite C.transpose2Involutive (C.mapTriple (outer n f) (C.transpose2 x))
        | C.mapTripleRoundTrip (outer n f) (outer n g) (outerRoundTrip n f g p)
            (C.transpose2 x)
        | C.transpose2Involutive x = refl

forward : (n : Nat) → Tensor n → Tensor n
forward zero x = x
forward (suc n) x = outer n positive (C.mapTriple (forward n) x)

inverse : (n : Nat) → Tensor n → Tensor n
inverse zero x = x
inverse (suc n) x = C.mapTriple (inverse n) (outer n negativeNormalized x)

inverseForward : (n : Nat) (x : Tensor n) → inverse n (forward n x) ≡ x
inverseForward zero x = refl
inverseForward (suc n) x
  rewrite outerRoundTrip n positive negativeNormalized leafInverse (C.mapTriple (forward n) x)
        | C.mapTripleRoundTrip (forward n) (inverse n) (inverseForward n) x = refl

forwardInverse : (n : Nat) (x : Tensor n) → forward n (inverse n x) ≡ x
forwardInverse zero x = refl
forwardInverse (suc n) x
  rewrite C.mapTripleRoundTrip (inverse n) (forward n) (forwardInverse n)
            (outer n negativeNormalized x)
        | outerRoundTrip n negativeNormalized positive leafForward x = refl
