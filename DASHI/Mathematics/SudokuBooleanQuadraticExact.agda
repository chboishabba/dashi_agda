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
coSelectionExcluded false y p () sy
coSelectionExcluded true false p refl ()
coSelectionExcluded true true () refl refl

relativeImplication : (x y : Bool) →
  xor (mul x y) x ≡ false → x ≡ true → y ≡ true
relativeImplication false y e ()
relativeImplication true false () refl
relativeImplication true true e refl = refl

-- Finite F2 row-operation evaluation, affine substitution and native
-- packed monomial-address correspondence still require kernel lowering.
-- These laws are the exact original-fibre and pair receiver, not a
-- claim that arbitrary nonlinear row span is complete.


-- Actual packed-row arithmetic receiver, over the same Boolean
-- monomial valuation. This proves addition of two valid equations
-- preserves validity; applying it repeatedly covers XOR row steps.
import Data.Vec.Base as V

mulXor : (a b x : Bool) → mul (xor a b) x ≡ xor (mul a x) (mul b x)
mulXor false false false = refl
mulXor false false true = refl
mulXor false true false = refl
mulXor false true true = refl
mulXor true false false = refl
mulXor true false true = refl
mulXor true true false = refl
mulXor true true true = refl

xorInterchange : (a b c d : Bool) →
  xor (xor a b) (xor c d) ≡ xor (xor a c) (xor b d)
xorInterchange false false false false = refl
xorInterchange false false false true = refl
xorInterchange false false true false = refl
xorInterchange false false true true = refl
xorInterchange false true false false = refl
xorInterchange false true false true = refl
xorInterchange false true true false = refl
xorInterchange false true true true = refl
xorInterchange true false false false = refl
xorInterchange true false false true = refl
xorInterchange true false true false = refl
xorInterchange true false true true = refl
xorInterchange true true false false = refl
xorInterchange true true false true = refl
xorInterchange true true true false = refl
xorInterchange true true true true = refl

rowAdd : ∀ {n} → V.Vec Bool n → V.Vec Bool n → V.Vec Bool n
rowAdd V.[] V.[] = V.[]
rowAdd (a V.∷ as) (b V.∷ bs) = xor a b V.∷ rowAdd as bs

evalRow : ∀ {n} → V.Vec Bool n → V.Vec Bool n → Bool
evalRow V.[] V.[] = false
evalRow (a V.∷ as) (x V.∷ xs) = xor (mul a x) (evalRow as xs)

rowAddExact : ∀ {n} (a b v : V.Vec Bool n) →
  evalRow (rowAdd a b) v ≡ xor (evalRow a v) (evalRow b v)
rowAddExact V.[] V.[] V.[] = refl
rowAddExact (a V.∷ as) (b V.∷ bs) (x V.∷ xs)
  rewrite mulXor a b x | rowAddExact as bs xs =
  xorInterchange (mul a x) (mul b x) (evalRow as xs) (evalRow bs xs)

rowAddSound : ∀ {n} (a b v : V.Vec Bool n) →
  evalRow a v ≡ false → evalRow b v ≡ false →
  evalRow (rowAdd a b) v ≡ false
rowAddSound a b v p q rewrite rowAddExact a b v | p | q = refl
