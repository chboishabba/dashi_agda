{-# OPTIONS --safe #-}
module DASHI.Reasoning.LeechRoutePatchConsumerExact where

-- Extends the selected/inactive topology of LeechWeightedHistoryMoEBidiExact
-- to arbitrary expert-indexed masks. Original LILA: Anatolii Kornienko.
-- Local update must be the SAME function of the SAME x,h and expert ID.
-- The native source executes GELU/sign/cap and top-k separately.

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Integer using (ℤ; +_; _+_; _-_; _*_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:-_; _:*_; _:=_)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (sym; cong₂)

patch : ∀ {H : Set} → Bool → H → H → H
patch false old updated = old
patch true old updated = updated

-- Exact reverse condition: changing membership is invisible to this
-- history consumer precisely when the local update is a fixed point.
membershipCondition : ∀ {H : Set} → Bool → Bool → H → H → Set
membershipCondition false false old updated = old ≡ old
membershipCondition true true old updated = old ≡ old
membershipCondition false true old updated = old ≡ updated
membershipCondition true false old updated = old ≡ updated

reopenCondition : ∀ {H : Set} (a b : Bool) (old updated : H) →
  patch a old updated ≡ patch b old updated →
  membershipCondition a b old updated
reopenCondition false false old updated eq = refl
reopenCondition true true old updated eq = refl
reopenCondition false true old updated eq = eq
reopenCondition true false old updated eq = sym eq

decodeCondition : ∀ {H : Set} (a b : Bool) (old updated : H) →
  membershipCondition a b old updated →
  patch a old updated ≡ patch b old updated
decodeCondition false false old updated eq = refl
decodeCondition true true old updated eq = refl
decodeCondition false true old updated eq = eq
decodeCondition true false old updated eq = sym eq

-- Pointwise, so no finite-size restriction or function extensionality.
wholeHistoryCondition :
  ∀ {I H : Set} (a b : I → Bool) (old update : I → H) →
  ((i : I) → patch (a i) (old i) (update i) ≡ patch (b i) (old i) (update i))
  → ((i : I) → membershipCondition (a i) (b i) (old i) (update i))
wholeHistoryCondition a b old update eq i =
  reopenCondition (a i) (b i) (old i) (update i) (eq i)

wholeHistoryReopens :
  ∀ {I H : Set} (a b : I → Bool) (old update : I → H) →
  ((i : I) → membershipCondition (a i) (b i) (old i) (update i))
  → ((i : I) → patch (a i) (old i) (update i) ≡ patch (b i) (old i) (update i))
wholeHistoryReopens a b old update eq i =
  decodeCondition (a i) (b i) (old i) (update i) (eq i)

-- Zero-extended route weights. In exact arithmetic the weighted
-- output change is the weight difference applied to local values.
record Cell : Set where
  constructor cell
  field before after value : ℤ
open Cell

oldSum newSum residualSum : List Cell → ℤ
oldSum [] = + 0
oldSum (c ∷ cs) = before c * value c + oldSum cs
newSum [] = + 0
newSum (c ∷ cs) = after c * value c + newSum cs
residualSum [] = + 0
residualSum (c ∷ cs) = (after c - before c) * value c + residualSum cs

stepResidual : (a b v s t : ℤ) →
  (b * v + t) - (a * v + s) ≡ (b - a) * v + (t - s)
stepResidual a b v s t =
  solve 5
    (λ a b v s t →
      (((b :* v) :+ t) :- ((a :* v) :+ s))
      := (((b :- a) :* v) :+ (t :- s)))
    refl a b v s t

outputResidual : (cs : List Cell) →
  newSum cs - oldSum cs ≡ residualSum cs
outputResidual [] = refl
outputResidual (cell a b v ∷ cs)
  rewrite stepResidual a b v (oldSum cs) (newSum cs)
        | outputResidual cs = refl

-- This is the exact local consumer criterion, not a recurrent quotient:
-- future steps can observe even one retained membership residual.
