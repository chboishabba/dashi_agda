{-# OPTIONS --safe #-}
module DASHI.Unified.ArithmeticRootComparisonReceiptExact where

-- External donor: Jose Brox programme, Absolute shtukas: reverse engineering,
-- CP093-N1, native derived tensor descent, main 9603129d23deab9d32995ed745fe58d7094222dd.
-- https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/9603129d23deab9d32995ed745fe58d7094222dd/research/intrinsic-comparison/derived-tensor-descent-and-integral-paths.md
-- This is a DASHI typed scalar-cleared comparison receiver, not a proof
-- of the external derived theorem, an absolute shtuka, or an exact
-- CoarseFineReopening without the original relative-fine receipt.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.String using (String)
import DASHI.Core.CoarseFineRelativeFibreExact as Fibre

private
  cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
  cong f refl = refl
  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

record ClearedComparison (A B : Set)
    (scaleA : Nat → A → A) (scaleB : Nat → B → B) : Set where
  field
    forward : A → B
    backward : B → A
    budget : Nat
    forward-backward : (y : B) → forward (backward y) ≡ scaleB budget y
    backward-forward : (x : A) → backward (forward x) ≡ scaleA budget x
    forward-scale : (n : Nat) (x : A) →
      forward (scaleA n x) ≡ scaleB n (forward x)
    backward-scale : (n : Nat) (y : B) →
      backward (scaleB n y) ≡ scaleA n (backward y)
    sourceReceipt : String

open ClearedComparison public

module Compose {A B C : Set}
  (sA : Nat → A → A) (sB : Nat → B → B) (sC : Nat → C → C)
  (f : ClearedComparison A B sA sB)
  (g : ClearedComparison B C sB sC)
  (lawA : (m n : Nat) (x : A) → sA m (sA n x) ≡ sA (m + n) x)
  (lawC : (m n : Nat) (x : C) → sC m (sC n x) ≡ sC (m + n) x)
  where
  -- The two ordered budgets are recorded separately; no commutativity
  -- or exact inverse is silently assumed.
  composite-backward-forward : (x : A) →
    backward f (backward g (forward g (forward f x))) ≡
    sA (budget g + budget f) x
  composite-backward-forward x =
    trans (cong (backward f) (backward-forward g (forward f x)))
      (trans (backward-scale f (budget g) (forward f x))
        (trans (cong (sA (budget g)) (backward-forward f x))
          (lawA (budget g) (budget f) x)))

  composite-forward-backward : (y : C) →
    forward g (forward f (backward f (backward g y))) ≡
    sC (budget f + budget g) y
  composite-forward-backward y =
    trans (cong (forward g) (forward-backward f (backward g y)))
      (trans (forward-scale g (budget f) (backward g y))
        (trans (cong (sC (budget f)) (forward-backward g y))
          (lawC (budget f) (budget g) y)))

-- Exact reopening remains a separate original carrier obligation.
record OriginalReopeningReceipt (A : Set) : Set₁ where
  field
    actualGeometry : Fibre.CoarseFineReopening A
    originalSourceReceipt : String
