{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBidiSquarefreeSupportExact where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import DASHI.Core.Prelude using (⊥)

-- Original partial payments never decrease. A row already paid twice
-- cannot reach exact-one under any continuation.
overpaymentRefuses : (a b : Nat) →
  suc (suc a) + b ≡ suc zero → ⊥
overpaymentRefuses a b ()

-- Square-free decomposition by one original row. A coefficient in
-- 'paid' retains the original payment once, not modulo three.
record RowFactor : Set where
  constructor factor
  field
    unpaid paid : Nat

disjointProduct : RowFactor → RowFactor → RowFactor
disjointProduct (factor a b) (factor c d) =
  factor (a * c) (b * c + a * d)

projectOne : RowFactor → Nat
projectOne (factor a b) = b

twoSidedPayment : (a b c d : Nat) →
  projectOne (disjointProduct (factor a b) (factor c d))
  ≡ b * c + a * d
twoSidedPayment a b c d = refl

-- Original single-row selections have exactly these admissible cases.
data DisjointPayment : Bool → Bool → Set where
  neither : DisjointPayment false false
  first : DisjointPayment true false
  second : DisjointPayment false true

doublePaymentRefuses : DisjointPayment true true → ⊥
doublePaymentRefuses ()

data ExactOnePayment : Bool → Bool → Set where
  left : ExactOnePayment true false
  right : ExactOnePayment false true

-- The exact-one contraction is exhaustive over disjoint payments.
data PaidResult : Bool → Bool → Set where
  noPayment : PaidResult false false
  onePayment : ∀ {a b} → ExactOnePayment a b → PaidResult a b

paymentCases : ∀ {a b} → DisjointPayment a b → PaidResult a b
paymentCases neither = noPayment
paymentCases first = onePayment left
paymentCases second = onePayment right

-- The weighted DAG recursion and its proof trace remain executable
-- owners. This module does not assert a polynomial DAG population.
