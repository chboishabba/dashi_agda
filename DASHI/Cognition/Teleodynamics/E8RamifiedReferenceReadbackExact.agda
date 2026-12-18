module DASHI.Cognition.Teleodynamics.E8RamifiedReferenceReadbackExact where

-- JMD/DASHI. Actual arbitrary-depth reference readback on the original
-- rational Field and energyAdd owner. Classical polarization retains credit.
-- The point address is the original ternary Field address, not an assertion
-- that the ramified digit chart is coordinatewise additive on the E8 lattice.
-- Source-written, kernel acceptance pending.

open import DASHI.Core.Prelude using (Nat; zero; suc; _≡_; refl; cong; trans)
open import Data.Vec.Base using (Vec; []; _∷_)
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _/_)
open import Data.Integer.Base using (+_)
import Data.Rational.Tactic.RingSolver as Q
import DASHI.Cognition.Teleodynamics.E8RamifiedDepthAverageExact as F

Address : Nat → Set
Address n = Vec Trit n

at : ∀ {n} → F.Field n → Address n → ℚ
at (F.scalar a) [] = a
at (F.branch a b c) (neg ∷ xs) = at a xs
at (F.branch a b c) (zer ∷ xs) = at b xs
at (F.branch a b c) (pos ∷ xs) = at c xs

three half : ℚ
three = + 3 / 1
half = + 1 / 2

-- Compensate the normalized counting measure at every digit.
-- inner(f, reference x r) = r * f(x).
reference : ∀ {n} → Address n → ℚ → F.Field n
reference [] r = F.scalar r
reference {suc n} (neg ∷ xs) r =
  F.branch (reference xs (three * r)) (F.zeroField n) (F.zeroField n)
reference {suc n} (zer ∷ xs) r =
  F.branch (F.zeroField n) (reference xs (three * r)) (F.zeroField n)
reference {suc n} (pos ∷ xs) r =
  F.branch (F.zeroField n) (F.zeroField n) (reference xs (three * r))

leafComm : ∀ (a r : ℚ) → a * r ≡ r * a
leafComm = Q.solve-∀

leftMean : ∀ (r a : ℚ) → F.mean ((three * r) * a) 0ℚ 0ℚ ≡ r * a
leftMean = Q.solve-∀

middleMean : ∀ (r a : ℚ) → F.mean 0ℚ ((three * r) * a) 0ℚ ≡ r * a
middleMean = Q.solve-∀

rightMean : ∀ (r a : ℚ) → F.mean 0ℚ 0ℚ ((three * r) * a) ≡ r * a
rightMean = Q.solve-∀

referenceInner : ∀ {n} (f : F.Field n) (x : Address n) r →
  F.inner f (reference x r) ≡ r * at f x
referenceInner (F.scalar a) [] r = leafComm a r
referenceInner (F.branch a b c) (neg ∷ xs) r
  rewrite referenceInner a xs (three * r) | F.innerZero b | F.innerZero c =
    leftMean r (at a xs)
referenceInner (F.branch a b c) (zer ∷ xs) r
  rewrite F.innerZero a | referenceInner b xs (three * r) | F.innerZero c =
    middleMean r (at b xs)
referenceInner (F.branch a b c) (pos ∷ xs) r
  rewrite F.innerZero a | F.innerZero b | referenceInner c xs (three * r) =
    rightMean r (at c xs)

contrast : ∀ {n} → F.Field n → F.Field n → ℚ
contrast f g = half * (F.energy (F.zip _+_ f g) - F.energy f - F.energy g)

contrastScalar : ∀ (a b i : ℚ) → half * ((a + b + (i + i)) - a - b) ≡ i
contrastScalar = Q.solve-∀

contrastExact : ∀ {n} (f g : F.Field n) → contrast f g ≡ F.inner f g
contrastExact f g rewrite F.energyAdd f g =
  contrastScalar (F.energy f) (F.energy g) (F.inner f g)

unit : ℚ
unit = + 1 / 1

unitScale : ∀ (a : ℚ) → unit * a ≡ a
unitScale = Q.solve-∀

pointReadback : ∀ {n} (f : F.Field n) (x : Address n) →
  contrast f (reference x unit) ≡ at f x
pointReadback f x = trans (contrastExact f (reference x unit))
  (trans (referenceInner f x unit) (unitScale (at f x)))

fieldExt : ∀ {n} (f g : F.Field n) →
  (∀ x → at f x ≡ at g x) → f ≡ g
fieldExt (F.scalar a) (F.scalar b) same = cong F.scalar (same [])
fieldExt (F.branch a b c) (F.branch d e f) same
  rewrite fieldExt a d (λ x → same (neg ∷ x))
        | fieldExt b e (λ x → same (zer ∷ x))
        | fieldExt c f (λ x → same (pos ∷ x)) = refl

open import DASHI.Core.Prelude using (sym)

allReferencesSeparate : ∀ {n} (f g : F.Field n) →
  (∀ x → contrast f (reference x unit) ≡ contrast g (reference x unit)) →
  f ≡ g
allReferencesSeparate f g same = fieldExt f g
  (λ x → trans (sym (pointReadback f x))
    (trans (same x) (pointReadback g x)))

-- Difference of point contrasts gives the anchor-relative readout.
-- The retained conditional mean then fixes the common offset.
-- The 80-reference minimality per 81-cell fibre is a finite linear-
-- algebra theorem in the Loewner roadmap, not a universal nonlinear
-- measurement lower bound.
