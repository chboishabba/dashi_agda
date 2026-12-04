module DASHI.Geometry.SignedCoordinationCurvatureMinimumExact where

-- Classical Euler/Gauss-Bonnet for equilateral triangular surfaces.
-- This is the exact discrete signed residual optimization, not a claim
-- that arbitrary physical triangulations minimize this cost.
-- Residual magnitude m+1 is encoded with an explicit sign.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
open import Data.Nat.Base using (_≤_)
import Data.Nat.Properties as N
open import Data.Product using (_×_; _,_)

data Defect : Set where
  flat : Defect
  pos neg : Nat → Defect

magnitude : Defect → Nat
magnitude flat = zero
magnitude (pos n) = suc n
magnitude (neg n) = suc n

positive negative : Defect → Nat
positive flat = zero
positive (pos n) = suc n
positive (neg n) = zero
negative flat = zero
negative (pos n) = zero
negative (neg n) = suc n

extra : Defect → Nat
extra flat = zero
extra (pos n) = n * suc n
extra (neg n) = n * suc n

square : Defect → Nat
square d = magnitude d * magnitude d

-- Pointwise integer gap: a nonzero residual of magnitude 1+m costs
-- magnitude + m(m+1). No real relaxation of the discrete defects.
squareSplit : (d : Defect) → square d ≡ magnitude d + extra d
squareSplit flat = refl
squareSplit (pos n) = refl
squareSplit (neg n) = refl

absSplit : (d : Defect) → magnitude d ≡ positive d + negative d
absSplit flat = refl
absSplit (pos n) = sym (N.+-identityʳ (suc n))
absSplit (neg n) = refl

sum : (Defect → Nat) → List Defect → Nat
sum f [] = zero
sum f (d ∷ ds) = f d + sum f ds

sumCong : (f g : Defect → Nat) → ((d : Defect) → f d ≡ g d) →
  (ds : List Defect) → sum f ds ≡ sum g ds
sumCong f g eq [] = refl
sumCong f g eq (d ∷ ds) = cong₂ _+_ (eq d) (sumCong f g eq ds)

shuffle : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
shuffle a b c d =
  trans (N.+-assoc a b (c + d))
    (trans (cong (a +_) (sym (N.+-assoc b c d)))
      (trans (cong (λ z → a + (z + d)) (N.+-comm b c))
        (trans (cong (a +_) (N.+-assoc c b d))
          (sym (N.+-assoc a c (b + d))))))

sumSplit : (f g : Defect → Nat) → (ds : List Defect) →
  sum (λ d → f d + g d) ds ≡ sum f ds + sum g ds
sumSplit f g [] = refl
sumSplit f g (d ∷ ds) =
  trans (cong ((f d + g d) +_) (sumSplit f g ds))
    (shuffle (f d) (g d) (sum f ds) (sum g ds))

energy positiveMass negativeMass excess : List Defect → Nat
energy = sum square
positiveMass = sum positive
negativeMass = sum negative
excess = sum extra

energyExact : (ds : List Defect) →
  energy ds ≡ (positiveMass ds + negativeMass ds) + excess ds
energyExact ds =
  trans (sumCong square (λ d → magnitude d + extra d) squareSplit ds)
    (trans (sumSplit magnitude extra ds)
      (cong (_+ excess ds)
        (trans (sumCong magnitude (λ d → positive d + negative d) absSplit ds)
          (sumSplit positive negative ds))))

-- If sum of positive residual minus negative residual = target,
-- the complete energy gap is twice negative mass plus excess.
positiveBudget : (ds : List Defect) (target : Nat) →
  positiveMass ds ≡ target + negativeMass ds →
  energy ds ≡ target + (negativeMass ds + (negativeMass ds + excess ds))
positiveBudget ds target h =
  trans (energyExact ds)
    (trans (cong (λ p → (p + negativeMass ds) + excess ds) h)
      (trans (N.+-assoc (target + negativeMass ds) (negativeMass ds) (excess ds))
        (N.+-assoc target (negativeMass ds) (negativeMass ds + excess ds))))

negativeBudget : (ds : List Defect) (target : Nat) →
  negativeMass ds ≡ target + positiveMass ds →
  energy ds ≡ target + (positiveMass ds + (positiveMass ds + excess ds))
negativeBudget ds target h =
  trans (energyExact ds)
    (trans (cong (_+ excess ds) (N.+-comm (positiveMass ds) (negativeMass ds)))
      (trans (cong (λ p → (p + positiveMass ds) + excess ds) h)
        (trans (N.+-assoc (target + positiveMass ds) (positiveMass ds) (excess ds))
          (N.+-assoc target (positiveMass ds) (positiveMass ds + excess ds)))))

sphereBound : (ds : List Defect) →
  positiveMass ds ≡ 12 + negativeMass ds → 12 ≤ energy ds
sphereBound ds budget rewrite positiveBudget ds 12 budget =
  N.m≤m+n 12 (negativeMass ds + (negativeMass ds + excess ds))

leftZero : (a b : Nat) → a + b ≡ zero → a ≡ zero
leftZero zero b eq = refl
leftZero (suc a) b ()

rightZero : (a b : Nat) → a + b ≡ zero → b ≡ zero
rightZero zero b eq = eq
rightZero (suc a) b ()

cancelPrefix : (a b : Nat) → a + b ≡ a → b ≡ zero
cancelPrefix zero b eq = eq
cancelPrefix (suc a) b eq = cancelPrefix a b (sucInject eq)
  where
  sucInject : ∀ {x y : Nat} → suc x ≡ suc y → x ≡ y
  sucInject refl = refl

-- Exactly the allowed local minimizing configurations.
data FlatOrPositiveOne : List Defect → Set where
  empty : FlatOrPositiveOne []
  keepFlat : ∀ {ds} → FlatOrPositiveOne ds → FlatOrPositiveOne (flat ∷ ds)
  keepFive : ∀ {ds} → FlatOrPositiveOne ds → FlatOrPositiveOne (pos zero ∷ ds)

localMinimal : (ds : List Defect) → negativeMass ds ≡ zero →
  excess ds ≡ zero → FlatOrPositiveOne ds
localMinimal [] n e = empty
localMinimal (flat ∷ ds) n e = keepFlat (localMinimal ds n e)
localMinimal (pos zero ∷ ds) n e = keepFive (localMinimal ds n e)
localMinimal (pos (suc n) ∷ ds) negZero ()
localMinimal (neg n ∷ ds) () e

fiveCount : List Defect → Nat
fiveCount [] = zero
fiveCount (pos zero ∷ ds) = suc (fiveCount ds)
fiveCount (_ ∷ ds) = fiveCount ds

positiveCount : ∀ {ds} → FlatOrPositiveOne ds → positiveMass ds ≡ fiveCount ds
positiveCount empty = refl
positiveCount (keepFlat h) = positiveCount h
positiveCount (keepFive h) = cong suc (positiveCount h)

sphereEquality : (ds : List Defect) → positiveMass ds ≡ 12 + negativeMass ds →
  energy ds ≡ 12 → FlatOrPositiveOne ds × (fiveCount ds ≡ 12)
sphereEquality ds budget minimum = shape , count
  where
  gapZero : negativeMass ds + (negativeMass ds + excess ds) ≡ zero
  gapZero = cancelPrefix 12 _ (trans (sym (positiveBudget ds 12 budget)) minimum)
  nZero : negativeMass ds ≡ zero
  nZero = leftZero (negativeMass ds) _ gapZero
  eZero : excess ds ≡ zero
  eZero = rightZero (negativeMass ds) (excess ds)
    (rightZero (negativeMass ds) _ gapZero)
  shape : FlatOrPositiveOne ds
  shape = localMinimal ds nZero eZero
  count : fiveCount ds ≡ 12
  count = trans (sym (positiveCount shape))
    (trans budget (trans (cong (12 +_) nZero) refl))

-- Actual minimizing 12-site residual witness (icosahedron vertices).
icosahedralDefects : List Defect
icosahedralDefects = pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ pos zero ∷ []

icosahedralBudget : positiveMass icosahedralDefects ≡ 12 + negativeMass icosahedralDefects
icosahedralBudget = refl

icosahedralEnergy : energy icosahedralDefects ≡ 12
icosahedralEnergy = refl
