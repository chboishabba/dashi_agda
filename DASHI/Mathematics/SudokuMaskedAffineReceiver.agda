module DASHI.Mathematics.SudokuMaskedAffineReceiver where

open import DASHI.Core.Prelude

-- The finite Boolean residue receiver is independent of the field
-- elimination producer. R can be F2, F3 or any additive carrier; no group
-- laws are needed to prove that the explicit Boolean sums are reachable.
module Residue (R : Set) (zeroR : R) (_+R_ : R → R → R) where

  eval : List (R × Bool) → R
  eval [] = zeroR
  eval ((a , false) ∷ xs) = eval xs
  eval ((a , true) ∷ xs) = a +R eval xs

  coefficients : List (R × Bool) → List R
  coefficients [] = []
  coefficients ((a , b) ∷ xs) = a ∷ coefficients xs

  data Reachable : List R → R → Set where
    nil : Reachable [] zeroR
    skip : ∀ {a as v} → Reachable as v → Reachable (a ∷ as) v
    take : ∀ {a as v} → Reachable as v → Reachable (a ∷ as) (a +R v)

  actualReachable : (xs : List (R × Bool)) →
    Reachable (coefficients xs) (eval xs)
  actualReachable [] = nil
  actualReachable ((a , false) ∷ xs) = skip (actualReachable xs)
  actualReachable ((a , true) ∷ xs) = take (actualReachable xs)

  impossibleResidue : (xs : List (R × Bool)) (rhs : R) →
    (Reachable (coefficients xs) rhs → ⊥) → eval xs ≡ rhs → ⊥
  impossibleResidue xs rhs absent equality =
    absent (subst (Reachable (coefficients xs)) equality (actualReachable xs))

  -- To reject a selected coordinate, put it at the front of the row.
  -- Reindexing the finite additive sum is a separate adapter obligation.
  excludeTrue : (a : R) (xs : List (R × Bool)) (rhs : R) →
    (∀ v → Reachable (coefficients xs) v → a +R v ≡ rhs → ⊥) →
    eval ((a , true) ∷ xs) ≡ rhs → ⊥
  excludeTrue a xs rhs absent equality =
    absent (eval xs) (actualReachable xs) equality

  excludeFalse : (a : R) (xs : List (R × Bool)) (rhs : R) →
    (Reachable (coefficients xs) rhs → ⊥) →
    eval ((a , false) ∷ xs) ≡ rhs → ⊥
  excludeFalse a xs rhs absent equality =
    impossibleResidue xs rhs absent equality

-- Exact real/integer/modular dual receiver, abstracted over the common
-- pairing. The matrix-transpose/distributivity weld is explicit, not
-- silently manufactured from a modular zero.
module Dual (State Residual Weight Scalar : Set)
  (apply : State → Residual)
  (pair : Weight → Residual → Scalar)
  (zeroS : Scalar) where

  obstruct : (w : Weight) (b : Residual) →
    (∀ x → pair w (apply x) ≡ zeroS) →
    (pair w b ≡ zeroS → ⊥) →
    (x : State) → apply x ≡ b → ⊥
  obstruct w b annihilates nonzero x equality =
    nonzero (trans (sym (cong (pair w) equality)) (annihilates x))

-- The native verifier must establish the concrete row-combination and
-- matrix transpose identities, and membership in the finite reachable
-- residue set. This file proves the receiver implications, not the
-- unimplemented native-to-kernel simulation or the real Cauchy bound.
