module DASHI.Analysis.GeometricFourierProductWeldExact where

-- Original chart, Bezout and Eisenstein three-product owner:
-- GeometricFourierPackedAlgebraExact.
-- Carry composition donor: Paper9SPVCarryPrefixExact (PR #1546),
-- kept on its original branch. The new independent refusal coordinate
-- is an ordered-map x Boolean-OR product, not a new carry algorithm.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Integer using (ℤ; +_; _+_; _*_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A

or : Bool → Bool → Bool
or false b = b
or true b = true

orAssoc : ∀ a b c → or a (or b c) ≡ or (or a b) c
orAssoc false b c = refl
orAssoc true b c = refl

record Scan (C : Set) : Set where
  constructor scan
  field
    act : C → C
    bad : Bool
open Scan public

compose : ∀ {C} → Scan C → Scan C → Scan C
compose r l = scan (λ c → act r (act l c)) (or (bad r) (bad l))

carryAssoc : ∀ {C} (r m l : Scan C) c →
  act (compose r (compose m l)) c ≡ act (compose (compose r m) l) c
carryAssoc r m l c = refl

statusAssoc : ∀ {C} (r m l : Scan C) →
  bad (compose r (compose m l)) ≡ bad (compose (compose r m) l)
statusAssoc r m l = orAssoc (bad r) (bad m) (bad l)

statusRight : ∀ {C} (l : Scan C) → bad (compose (scan (λ x → x) true) l) ≡ true
statusRight l = refl

statusLeft : ∀ {C} (r : Scan C) → bad (compose r (scan (λ x → x) true)) ≡ true
statusLeft (scan f false) = refl
statusLeft (scan f true) = refl

-- Character-labelled finite coefficient terms. The field quotient,
-- enumeration of fibres and modular character laws are separate
-- transport hypotheses supplied by the concrete quotient constructors.
record Term : Set where
  constructor term
  field coefficient character : ℤ
open Term public

weight : Term → ℤ
weight (term a x) = a * x

evaluate : List Term → ℤ
evaluate [] = + 0
evaluate (x ∷ xs) = weight x + evaluate xs

productTerm : Term → Term → Term
productTerm (term a x) (term b y) = term (a * b) (x * y)

row : Term → List Term → ℤ
row x [] = + 0
row x (y ∷ ys) = weight (productTerm x y) + row x ys

allPairs : List Term → List Term → ℤ
allPairs [] ys = + 0
allPairs (x ∷ xs) ys = row x ys + allPairs xs ys

rowExact : ∀ x ys → row x ys ≡ weight x * evaluate ys
rowExact (term a x) [] = solve 2
  (λ a x → con (+ 0) := (a :* x) :* con (+ 0)) refl a x
rowExact (term a x) (term b y ∷ ys) rewrite rowExact (term a x) ys =
  solve 5
    (λ a x b y t → (a :* b) :* (x :* y) :+ (a :* x) :* t
      := (a :* x) :* (b :* y :+ t))
    refl a x b y (evaluate ys)

productExact : ∀ xs ys → allPairs xs ys ≡ evaluate xs * evaluate ys
productExact [] ys = solve 1 (λ t → con (+ 0) := con (+ 0) :* t) refl (evaluate ys)
productExact (x ∷ xs) ys rewrite rowExact x ys | productExact xs ys =
  solve 3 (λ a b t → a :* t :+ b :* t := (a :+ b) :* t)
    refl (weight x) (evaluate xs) (evaluate ys)

-- In a fibre with constant character, merging terms before evaluation
-- preserves the result. Iterate this identity for each enumerated fibre.
mergeExact : ∀ a b z → weight (term a z) + weight (term b z) ≡ weight (term (a + b) z)
mergeExact a b z = solve 3
  (λ a b z → a :* z :+ b :* z := (a :+ b) :* z) refl a b z

-- Radix-three shared product: use omega^2 = -1-omega. The
-- quotient polynomial is still owned by A.coprimeNumerator.
radix3One : ∀ a b c w →
  a + w * b + A.sub A.minusOne w * c ≡ A.sub a c + w * A.sub b c
radix3One a b c w = solve 4
  (λ a b c w → a :+ w :* b :+ (con A.minusOne :+ con A.minusOne :* w) :* c
    := (a :+ con A.minusOne :* c) :+ w :* (b :+ con A.minusOne :* c))
  refl a b c w

radix3Two : ∀ a b c w →
  a + A.sub A.minusOne w * b + w * c ≡ A.sub (A.sub a b) (w * A.sub b c)
radix3Two a b c w = solve 4
  (λ a b c w → a :+ (con A.minusOne :+ con A.minusOne :* w) :* b :+ w :* c
    := a :+ con A.minusOne :* b :+ con A.minusOne :* (w :* (b :+ con A.minusOne :* c)))
  refl a b c w

radix4Odd : ∀ a b c d w →
  a + w * b + A.minusOne * c + A.minusOne * w * d ≡ A.sub a c + w * A.sub b d
radix4Odd a b c d w = solve 5
  (λ a b c d w → a :+ w :* b :+ con A.minusOne :* c :+ con A.minusOne :* w :* d
    := a :+ con A.minusOne :* c :+ w :* (b :+ con A.minusOne :* d))
  refl a b c d w
