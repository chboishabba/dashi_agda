module DASHI.Foundations.Paper9SPVNTTBlockedExact where

-- Classical distributivity of radix-shifted blocks. A bounded exact
-- NTT product is supplied by its existing CRT/transform owner.
-- No assertion of device correctness or a completed instruction lowering.
open import DASHI.Core.Prelude
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_)

twoBlocks : (a b c d r s : Nat) →
  (a + r * b) * (c + s * d) ≡
  a * c + r * (b * c) + s * (a * d) + (r * s) * (b * d)
twoBlocks = solve 6 (λ a b c d r s →
  (a :+ r :* b) :* (c :+ s :* d) :=
  a :* c :+ r :* (b :* c) :+ s :* (a :* d) :+ (r :* s) :* (b :* d)) refl

-- One row against an arbitrary weighted list of other blocks.
weighted : List (Nat × Nat) → Nat
weighted [] = zero
weighted ((r , a) ∷ xs) = r * a + weighted xs

row : Nat → List (Nat × Nat) → Nat
row a [] = zero
row a ((s , b) ∷ xs) = s * (a * b) + row a xs

rowExact : (a : Nat) (xs : List (Nat × Nat)) → a * weighted xs ≡ row a xs
rowExact a [] = *-zeroʳ a
rowExact a ((s , b) ∷ xs) =
  trans (solve 4 (λ a s b t → a :* (s :* b :+ t) := s :* (a :* b) :+ a :* t)
    refl a s b (weighted xs))
    (cong (s * (a * b) +_) (rowExact a xs))

grid : List (Nat × Nat) → List (Nat × Nat) → Nat
grid [] ys = zero
grid ((r , a) ∷ xs) ys = r * row a ys + grid xs ys

gridExact : (xs ys : List (Nat × Nat)) → weighted xs * weighted ys ≡ grid xs ys
gridExact [] ys = *-zeroˡ (weighted ys)
gridExact ((r , a) ∷ xs) ys =
  trans (solve 4 (λ r a t y → (r :* a :+ t) :* y := r :* (a :* y) :+ t :* y)
    refl r a (weighted xs) (weighted ys))
    (cong₂ _+_ (cong (r *_) (rowExact a ys)) (gridExact xs ys))

-- Decoder/address coverage, finite carry normalization, NTT transform
-- correctness and concrete device lowering are separate obligations.
