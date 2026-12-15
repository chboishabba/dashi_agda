{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPJointRowPriceExact where

open import DASHI.Core.Prelude using
  (Nat; zero; suc; _+_; _≤_; z≤n; s≤s; ≤-trans; +-mono-≤;
   List; []; _∷_; _≡_; subst; ⊥)

-- All scores are already scaled by three. The executable owner reconstructs
-- them from the entire bank-demand vector on each original column.
-- The row-cover conservation equality is supplied by an original exact cover,
-- not assumed for an arbitrary partial packing.
record Payment : Set where
  constructor payment
  field
    score rowA rowB rowC : Nat
    pays : score ≤ (rowA + rowB) + rowC

open Payment

scoreTotal : List Payment → Nat
scoreTotal [] = 0
scoreTotal (p ∷ ps) = score p + scoreTotal ps

rowTotal : List Payment → Nat
rowTotal [] = 0
rowTotal (p ∷ ps) = ((rowA p + rowB p) + rowC p) + rowTotal ps

sumPayment : (ps : List Payment) → scoreTotal ps ≤ rowTotal ps
sumPayment [] = z≤n
sumPayment (p ∷ ps) = +-mono-≤ (pays p) (sumPayment ps)

noSucSelf : (n : Nat) → suc n ≤ n → ⊥
noSucSelf zero ()
noSucSelf (suc n) (s≤s q) = noSucSelf n q

-- For an exact cover, every original residual row occurs precisely once.
-- A strict integer dual margin therefore refutes any such realization.
strictMarginRefutes :
  (ps : List Payment) (budget demand : Nat) →
  rowTotal ps ≡ budget →
  demand ≤ scoreTotal ps →
  suc budget ≤ demand →
  ⊥
strictMarginRefutes ps budget demand conservation paid strict =
  noSucSelf budget
    (≤-trans strict
      (≤-trans paid (subst (λ x → scoreTotal ps ≤ x)
                           conservation (sumPayment ps))))

-- This closes the finite arithmetic receiver only. Discovery of affordable
-- productive prices, proof acquisition, and the Clay endpoint are not implied.

-- Selected charge plus the remaining nonnegative charges and scaled demand
-- excess is the exact residual budget. Retain the original conservation
-- equality; it must be established by the incidence receiver.
leftLeSum : (a b : Nat) → a ≤ a + b
leftLeSum zero b = z≤n
leftLeSum (suc a) b = s≤s (leftLeSum a b)

selectedChargeBound :
  (g rest budget : Nat) → g + rest ≡ budget → g ≤ budget
selectedChargeBound g rest budget conserved =
  subst (λ n → g ≤ n) conserved (leftLeSum g rest)

unaffordableRefutes :
  (g rest budget : Nat) → g + rest ≡ budget →
  suc budget ≤ g → ⊥
unaffordableRefutes g rest budget conserved expensive =
  noSucSelf budget
    (≤-trans expensive (selectedChargeBound g rest budget conserved))

-- A selected original triple contributes the same nonnegative charge to
-- all three rows. Each certified row minimum is bounded by that charge.
tripleMinimum : (a b c g : Nat) →
  a ≤ g → b ≤ g → c ≤ g → (a + b) + c ≤ (g + g) + g
tripleMinimum a b c g pa pb pc = +-mono-≤ (+-mono-≤ pa pb) pc

minimumPayment : (a b c g : Nat) →
  a ≤ g → b ≤ g → c ≤ g → Payment
minimumPayment a b c g pa pb pc =
  payment ((a + b) + c) g g g (tripleMinimum a b c g pa pb pc)

-- Fixed selected column plus the certified residual lower bound cannot
-- exceed the scaled budget. All original-row accounting remains explicit.
selfLe : (n : Nat) → n ≤ n
selfLe zero = z≤n
selfLe (suc n) = s≤s (selfLe n)

conditionedMinimumRefutes :
  (ps : List Payment) (fixed budget : Nat) →
  fixed + rowTotal ps ≤ budget →
  suc budget ≤ fixed + scoreTotal ps →
  ⊥
conditionedMinimumRefutes ps fixed budget fits strict =
  noSucSelf budget
    (≤-trans strict (≤-trans (+-mono-≤ (selfLe fixed)
      (sumPayment ps)) fits))
