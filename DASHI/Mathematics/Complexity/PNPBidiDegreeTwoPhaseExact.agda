{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBidiDegreeTwoPhaseExact where

open import DASHI.Core.Prelude using
  (Bool; true; false; Nat; zero; suc; _≡_; refl; _×_; _,_;
   _⊎_; inj₁; inj₂; ⊥)

-- The payment literal is true exactly when its phase equals its sign.
literal : Bool → Bool → Bool
literal false false = true
literal false true = false
literal true false = false
literal true true = true

flip : Bool → Bool
flip false = true
flip true = false

-- Two occurrences with equal sign are one optional edge: either both
-- endpoints are paid or neither is paid.
data SamePayment : Bool → Bool → Set where
  both : SamePayment true true
  neither : SamePayment false false

samePayment : (phase sign : Bool) →
  SamePayment (literal phase sign) (literal phase sign)
samePayment false false = both
samePayment false true = neither
samePayment true false = neither
samePayment true true = both

-- Two opposite signs are one forced auxiliary vertex, matched to
-- exactly one of its original factor endpoints.
data OppositePayment : Bool → Bool → Set where
  left : OppositePayment true false
  right : OppositePayment false true

oppositePayment : (phase sign : Bool) →
  OppositePayment (literal phase sign) (literal phase (flip sign))
oppositePayment false false = left
oppositePayment false true = right
oppositePayment true false = right
oppositePayment true true = left

sameEdgeDecode : (sign : Bool) {a b : Bool} →
  SamePayment a b →
  (Bool → Set) → Set
sameEdgeDecode sign both P = P sign
sameEdgeDecode sign neither P = P (flip sign)

-- Finite exceptional-phase assignments, independent of graph size.
data Assignment : Nat → Set where
  empty : Assignment zero
  extend : ∀ {n} → Bool → Assignment n → Assignment (suc n)

-- A completed refusal of both children is a refusal of all
-- assignments at the parent. No claim of polynomial enumeration.
splitRefusal : ∀ {n} (P : Assignment (suc n) → Set) →
  ((a : Assignment n) → P (extend false a) → ⊥) →
  ((a : Assignment n) → P (extend true a) → ⊥) →
  (a : Assignment (suc n)) → P a → ⊥
splitRefusal P noFalse noTrue (extend false a) p = noFalse a p
splitRefusal P noFalse noTrue (extend true a) p = noTrue a p
