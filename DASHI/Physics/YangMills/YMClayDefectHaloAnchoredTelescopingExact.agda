{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.YMClayDefectHaloAnchoredTelescopingExact where

-- Finite integer shadow of the nested anchored release expansion.
-- No real/Haar/Neumann or physical localization theorem is asserted here.
open import Agda.Builtin.Equality using (_≡_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Integer.Base using (ℤ; +_; _+_; -_)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)

difference : ℤ → ℤ → ℤ
difference x y = y + (- x)

addDifference : ∀ x y → x + difference x y ≡ y
addDifference x y =
  trans (cong (λ t → x + t) (Z.+-comm y (- x)))
    (trans (sym (Z.+-assoc x (- x) y))
      (trans (cong (λ t → t + y) (Z.+-inverseʳ x))
        (Z.+-identityˡ y)))

sum : List ℤ → ℤ
sum [] = + 0
sum (x ∷ xs) = x + sum xs

endpoint : ∀ {A : Set} → A → List A → A
endpoint x [] = x
endpoint x (y ∷ ys) = endpoint y ys

release : ∀ {A : Set} → (A → ℤ) → A → List A → List ℤ
release f x [] = []
release f x (y ∷ ys) = difference (f x) (f y) ∷ release f y ys

releaseTelescopes :
  ∀ {A : Set} (f : A → ℤ) x xs →
  f x + sum (release f x xs) ≡ f (endpoint x xs)
releaseTelescopes f x [] = Z.+-identityʳ (f x)
releaseTelescopes f x (y ∷ ys) =
  trans (sym (Z.+-assoc (f x) (difference (f x) (f y))
    (sum (release f y ys))))
    (trans (cong (λ t → t + sum (release f y ys))
      (addDifference (f x) (f y)))
      (releaseTelescopes f y ys))

-- Site insertion is the difference of evaluations with the site set to
-- its anchored and released values. Releasing neighbouring sites in
-- geometric order produces differences of these insertions, i.e.
-- rectangular differences, with exact reconstruction.
insertion : ∀ {A : Set} → (A → ℤ) → (A → A) → (A → A) → A → ℤ
insertion f anchored released x = difference (f (anchored x)) (f (released x))

rectangularReleaseTelescopes :
  ∀ {A : Set} (f : A → ℤ) (anchored released : A → A) x xs →
  insertion f anchored released x +
    sum (release (insertion f anchored released) x xs)
  ≡ insertion f anchored released (endpoint x xs)
rectangularReleaseTelescopes f anchored released =
  releaseTelescopes (insertion f anchored released)
