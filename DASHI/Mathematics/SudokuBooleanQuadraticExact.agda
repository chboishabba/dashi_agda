{-# OPTIONS --safe #-}
module DASHI.Mathematics.SudokuBooleanQuadraticExact where

open import DASHI.Core.Prelude

-- Original live-fibre Boolean receiver. PNP #1548 at fa4ddbe4
-- (PNPRelativeGramReopening20261208.md) motivates affine chart plus
-- mixed product row-span. This is its F2 Sudoku-specific counterpart,
-- not an identification with the donor's full-support F3 encoding.
xor : Bool → Bool → Bool
xor false y = y
xor true false = true
xor true true = false

mul : Bool → Bool → Bool
mul false y = false
mul true y = y

parity : List Bool → Bool
parity [] = false
parity (x ∷ xs) = xor x (parity xs)

data AllFalse : List Bool → Set where
  none : AllFalse []
  zeroHead : ∀ {xs} → AllFalse xs → AllFalse (false ∷ xs)

data ExactlyOne : List Bool → Set where
  here : ∀ {xs} → AllFalse xs → ExactlyOne (true ∷ xs)
  there : ∀ {xs} → ExactlyOne xs → ExactlyOne (false ∷ xs)

ProductsZero : Bool → List Bool → Set
ProductsZero x [] = ⊤
ProductsZero x (y ∷ ys) = (mul x y ≡ false) × ProductsZero x ys

PairZero : List Bool → Set
PairZero [] = ⊤
PairZero (x ∷ xs) = ProductsZero x xs × PairZero xs

falseParity : ∀ {xs} → AllFalse xs → parity xs ≡ false
falseParity none = refl
falseParity (zeroHead p) = falseParity p

productsFalse : (xs : List Bool) → ProductsZero false xs
productsFalse [] = tt
productsFalse (x ∷ xs) = refl , productsFalse xs

trueProducts : (xs : List Bool) → ProductsZero true xs → AllFalse xs
trueProducts [] p = none
trueProducts (false ∷ xs) (refl , p) = zeroHead (trueProducts xs p)
trueProducts (true ∷ xs) (() , p)

trueProductsBack : ∀ {xs} → AllFalse xs → ProductsZero true xs
trueProductsBack none = tt
trueProductsBack (zeroHead p) = refl , trueProductsBack p

allFalsePairs : ∀ {xs} → AllFalse xs → PairZero xs
allFalsePairs none = tt
allFalsePairs (zeroHead {xs} p) = productsFalse xs , allFalsePairs p

-- Odd incidence plus every original conflict product vanishing is
-- exactly the same Boolean fibre, without a modulus/degree alias.
toExactOne : (xs : List Bool) →
  parity xs ≡ true → PairZero xs → ExactlyOne xs
toExactOne [] () p
toExactOne (false ∷ xs) e (p , q) = there (toExactOne xs e q)
toExactOne (true ∷ xs) e (p , q) = here (trueProducts xs p)

fromExactOne : ∀ {xs} → ExactlyOne xs →
  (parity xs ≡ true) × PairZero xs
fromExactOne (here p) rewrite falseParity p =
  refl , (trueProductsBack p , allFalsePairs p)
fromExactOne (there {xs} p) with fromExactOne p
... | e , q = e , (productsFalse xs , q)

-- Actual retained product consequences. A row-span proof of p=0
-- excludes co-selection; a row-span proof of p+x=0 reopens the
-- original coordinate y whenever x is selected.
coSelectionExcluded : (x y : Bool) → mul x y ≡ false →
  x ≡ true → y ≡ true → ⊥
coSelectionExcluded true true () refl refl

relativeImplication : (x y : Bool) →
  xor (mul x y) x ≡ false → x ≡ true → y ≡ true
relativeImplication true false () refl
relativeImplication true true e refl = refl

-- Finite F2 row-operation evaluation, affine substitution and native
-- packed monomial-address correspondence still require kernel lowering.
-- These laws are the exact original-fibre and pair receiver, not a
-- claim that arbitrary nonlinear row span is complete.
