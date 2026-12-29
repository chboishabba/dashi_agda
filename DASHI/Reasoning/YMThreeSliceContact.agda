{-# OPTIONS --safe #-}
module DASHI.Reasoning.YMThreeSliceContact where

-- Johl Brown / DASHI, ChatGPT-assisted, 13 December 2026.
-- Finite reconstruction of TG106 PF5, Docs/physics/YMClayP408PerronFlux20261213.md
-- at b678a7bda. Wilson, Confinement of quarks, DOI 10.1103/PhysRevD.10.2445
-- supplies physical context only. The finite calculations here are DASHI's.
-- Fix the middle slice. Lists repeat atoms to encode rational conditional
-- masses. Scores may be signed after clearing denominators. Neither a
-- continuum limit nor a bound uniform in the middle slice is asserted.

open import Data.List.Base using (List; []; _∷_)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_)
open import Data.Integer.Properties using
  (*-zeroˡ; *-zeroʳ; *-distribˡ-+; *-distribʳ-+)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; trans; sym; cong₂)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_)

total : {A : Set} → List A → (A → ℤ) → ℤ
total [] f = + 0
total (x ∷ xs) f = f x + total xs f

scale : {A : Set} (xs : List A) (c : ℤ) (f : A → ℤ) →
  total xs (λ x → c * f x) ≡ c * total xs f
scale [] c f = sym (*-zeroʳ c)
scale (x ∷ xs) c f =
  trans (cong₂ _+_ refl (scale xs c f)) (sym (*-distribˡ-+ c (f x) (total xs f)))

linear : {A : Set} (xs : List A) (f g : A → ℤ) →
  total xs (λ x → f x + g x) ≡ total xs f + total xs g
linear [] f g = refl
linear (x ∷ xs) f g =
  trans (cong₂ _+_ refl (linear xs f g))
    (solve 4 (λ a b c d → ((a :+ b) :+ (c :+ d)) := ((a :+ c) :+ (b :+ d)))
      refl (f x) (g x) (total xs f) (total xs g))

module Rows {A B : Set} (past : List A) (future : List B) where
  joint : (A → B → ℤ) → ℤ
  joint h = total past (λ x → total future (h x))

  -- Two independent outward scores, including the PF5 choice Y − 2 A.
  factor : (f : A → ℤ) (g : B → ℤ) →
    joint (λ x y → f x * g y) ≡ total past f * total future g
  factor f g = go past
    where
    go : (xs : List A) →
      total xs (λ x → total future (λ y → f x * g y)) ≡ total xs f * total future g
    go [] = sym (*-zeroˡ (total future g))
    go (x ∷ xs) =
      trans (cong₂ _+_ (scale future (f x) g) (go xs))
        (sym (*-distribʳ-+ (total future g) (f x) (total xs f)))

  split : (h k : A → B → ℤ) →
    joint (λ x y → h x y + k x y) ≡ joint h + joint k
  split h k = go past
    where
    go : (xs : List A) →
      total xs (λ x → total future (λ y → h x y + k x y)) ≡
      total xs (λ x → total future (h x)) + total xs (λ x → total future (k x))
    go [] = refl
    go (x ∷ xs) =
      trans (cong₂ _+_ (linear future (h x) (k x)) (go xs))
        (solve 4 (λ a b c d → ((a :+ b) :+ (c :+ d)) := ((a :+ c) :+ (b :+ d)))
          refl (total future (h x)) (total future (k x))
          (total xs (λ t → total future (h t))) (total xs (λ t → total future (k t))))

  -- Pair the additive score f(x)+g(y) with a mixed test p(x)q(y).
  -- The middle-slice constant can be absorbed into f. Distribute first
  -- so that each term uses exactly one zero conditional sum.
  mixed : (f p : A → ℤ) (g q : B → ℤ) →
    total past p ≡ + 0 → total future q ≡ + 0 →
    joint (λ x y → (f x * p x) * q y + p x * (g y * q y)) ≡ + 0
  mixed f p g q hp hq =
    trans (split (λ x y → (f x * p x) * q y) (λ x y → p x * (g y * q y)))
      (trans (cong₂ _+_ (factor (λ x → f x * p x) q) (factor p (λ y → g y * q y)))
        (trans (cong₂ _+_ (cong₂ _*_ refl hq) (cong₂ _*_ hp refl))
          (cong₂ _+_ (*-zeroʳ (total past (λ x → f x * p x)))
                     (*-zeroˡ (total future (λ y → g y * q y))))))
