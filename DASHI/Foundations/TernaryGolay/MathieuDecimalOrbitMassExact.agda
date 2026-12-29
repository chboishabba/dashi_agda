module DASHI.Foundations.TernaryGolay.MathieuDecimalOrbitMassExact where

-- Actual 10 x 9 x 8 transversal of the existing Mathieu generators.
-- Computational checks and native count transport; kernel pending.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.List.Base using (map; _++_; length)
open import Data.Nat.Base using (_^_; _<_; z≤n; s≤s)
open import Data.Nat.DivMod using (_/_; _%_)
open import Data.Product using (Σ; _,_; proj₁)
open import Data.Bool.Base using (not; _∧_; _∨_)
open import Relation.Nullary using (yes; no)
import Data.Nat.Properties as NP
import DASHI.Algebra.FiniteQuaternionDoubleCover as Q
open import DASHI.Algebra.Trit using (Trit; zer; pos; neg)
import DASHI.Foundations.TernaryGolay.MathieuPresentationAction as M
import DASHI.Foundations.TernaryGolay.MathieuQuaternionAffineNineExact as A
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as N

open M using (Coordinate12; c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11)
open A using (Generator; sStep; tStep)

cosetWords : List (List Generator)
cosetWords =
  ([]) ∷
  (sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ []) ∷
  (sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ []) ∷
  (tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ []) ∷
  (tStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ []) ∷
  (sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ []) ∷
  (sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ []) ∷
  (sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ []) ∷
  (sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ []) ∷
  (tStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ sStep ∷ tStep ∷ []) ∷
  []

trits : List Trit
trits = zer ∷ pos ∷ neg ∷ []

quaternions : List Q.Q8
quaternions = Q.plusOne ∷ Q.minusOne ∷ Q.plusI ∷ Q.minusI ∷
  Q.plusJ ∷ Q.minusJ ∷ Q.plusK ∷ Q.minusK ∷ []

concatMap : ∀ {A B : Set} → (A → List B) → List A → List B
concatMap f [] = []
concatMap f (x ∷ xs) = f x ++ concatMap f xs

action : List Generator → Trit → Trit → Q.Q8 → Coordinate12 → Coordinate12
action w a b q x = A.wordAct w (A.translateNine a b (A.qAction q x))

actions : List (Coordinate12 → Coordinate12)
actions = concatMap (λ w → concatMap (λ a → concatMap
  (λ b → map (action w a b) quaternions) trits) trits) cosetWords

actionCount : length actions ≡ 720
actionCount = refl

digitCoordinate : Nat → Coordinate12
digitCoordinate 0 = c2
digitCoordinate 1 = c3
digitCoordinate 2 = c4
digitCoordinate 3 = c5
digitCoordinate 4 = c6
digitCoordinate 5 = c7
digitCoordinate 6 = c8
digitCoordinate 7 = c9
digitCoordinate 8 = c10
digitCoordinate 9 = c11
digitCoordinate _ = c2

coordinateDigit : Coordinate12 → Nat
coordinateDigit c0 = 0
coordinateDigit c1 = 0
coordinateDigit c2 = 0
coordinateDigit c3 = 1
coordinateDigit c4 = 2
coordinateDigit c5 = 3
coordinateDigit c6 = 4
coordinateDigit c7 = 5
coordinateDigit c8 = 6
coordinateDigit c9 = 7
coordinateDigit c10 = 8
coordinateDigit c11 = 9

-- Fixed-width leading zeros retained. Action is simultaneous, not
-- independent per digit, and not decimal time evolution.
wordImage : (Coordinate12 → Coordinate12) → Nat → Nat → Nat
wordImage f zero w = zero
wordImage f (suc m) w =
  10 * wordImage f m (w / 10) + coordinateDigit (f (digitCoordinate (w % 10)))

images : Nat → Nat → List Nat
images m w = map (λ f → wordImage f m w) actions

member : Nat → List Nat → Bool
member w [] = false
member w (v ∷ vs) = (w == v) ∨ member w vs

-- Bounded enumeration ensures duplicate-free mass by selecting each
-- valid numeric word once, independently of stabilizer multiplicity.
Bounded : Nat → Set
Bounded B = Σ Nat (λ w → w < B)

allBelow : ∀ B → List (Bounded B)
allBelow zero = []
allBelow (suc B) = (zero , s≤s z≤n) ∷
  map (λ { (w , h) → suc w , s≤s h }) (allBelow B)

select : ∀ {B} → (Nat → Bool) → List (Bounded B) → List (Bounded B)
select f [] = []
select f (x ∷ xs) with f (proj₁ x)
... | true = x ∷ select f xs
... | false = select f xs

orbitTail : ∀ m → Nat → List (Bounded (10 ^ m))
orbitTail m w =
  let candidates = images m w
  in select (λ v → not (v == w) ∧ member v candidates) (allBelow (10 ^ m))

sizePred : Nat → Nat → Nat
sizePred m w = length (orbitTail m w)

sumCounts : ∀ {B} → (Nat → Nat) → List (Bounded B) → Nat
sumCounts f [] = zero
sumCounts f (x ∷ xs) = f (proj₁ x) + sumCounts f xs

mass : (Nat → Nat) → Nat → Nat → Nat → Nat
mass p m w n = N.count p m w n +
  sumCounts (λ v → N.count p m v n) (orbitTail m w)

-- The head is explicitly retained, so no empty orbit or lost zero.
orbitWords : ∀ m w → w < 10 ^ m → List (Bounded (10 ^ m))
orbitWords m w h = (w , h) ∷ orbitTail m w
