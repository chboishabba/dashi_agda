{-# OPTIONS --safe #-}
module DASHI.Mathematics.SudokuParityDegreeSaturation where

open import DASHI.Core.Prelude

-- The actual parity Fourier receiver is sound at the full-degree target:
-- every odd occupancy is positive, and the total nonnegative degree is
-- exactly the number of required rows. No double occupancy can survive.

sum : List Nat → Nat
sum [] = 0
sum (x ∷ xs) = x + sum xs

length : List Nat → Nat
length [] = 0
length (_ ∷ xs) = suc (length xs)

increment : List Nat → List Nat
increment [] = []
increment (x ∷ xs) = suc x ∷ increment xs

sumIncrement : (xs : List Nat) →
  sum (increment xs) ≡ length xs + sum xs
sumIncrement [] = refl
sumIncrement (x ∷ xs)
  rewrite sumIncrement xs
        | sym (+-assoc x (length xs) (sum xs))
        | +-comm x (length xs)
        | +-assoc (length xs) x (sum xs) = refl

cancelLeft : (k : Nat) {a b : Nat} → k + a ≡ k + b → a ≡ b
cancelLeft zero p = p
cancelLeft (suc k) p = cancelLeft k (suc-injective p)

data AllZero : List Nat → Set where
  empty : AllZero []
  cons : ∀ {xs} → AllZero xs → AllZero (0 ∷ xs)

data AllOne : List Nat → Set where
  empty : AllOne []
  cons : ∀ {xs} → AllOne xs → AllOne (1 ∷ xs)

zeroSum : (xs : List Nat) → sum xs ≡ 0 → AllZero xs
zeroSum [] p = empty
zeroSum (zero ∷ xs) p = cons (zeroSum xs p)
zeroSum (suc x ∷ xs) ()

ones : ∀ {xs} → AllZero xs → AllOne (increment xs)
ones empty = empty
ones (cons z) = cons (ones z)

saturated : (xs : List Nat) →
  sum (increment xs) ≡ length xs → AllOne (increment xs)
saturated xs degree =
  ones (zeroSum xs (cancelLeft (length xs)
    (trans (sym (sumIncrement xs))
      (trans degree (sym (+-identityʳ (length xs)))))))

data AllOdd : List Nat → Set where
  empty : AllOdd []
  cons : ∀ {xs} (k : Nat) → AllOdd xs → AllOdd (suc (k + k) ∷ xs)

excess : ∀ {ys} → AllOdd ys →
  Σ (List Nat) (λ xs → (increment xs ≡ ys) × (length xs ≡ length ys))
excess empty = [] , refl , refl
excess (cons k rest) with excess rest
... | xs , p , q = (k + k ∷ xs) , cong (suc (k + k) ∷_) p , cong suc q

parityAtFullDegree : (ys : List Nat) →
  AllOdd ys → sum ys ≡ length ys → AllOne ys
parityAtFullDegree ys odd degree with excess odd
... | xs , p , q =
  subst AllOne p (saturated xs
    (trans (cong sum p) (trans degree (sym q))))

-- The remaining concrete finite-sum weld: incidence degree of the live
-- cell factors, nonnegative integer occupancy, parity from character
-- orthogonality and the affine rank coordinate compiler. The theorem
-- above pays the exact no-alias step; it does not pay 2^rank acquisition.
