{-# OPTIONS --safe #-}
module DASHI.ArithmeticGeometry.PrecisionPathSaturationExact where

-- Classical multiplication-by-c snake lemma, specialized to the marked fibre.
-- Motivation: Jose Brox programme CP093-P2, 14 Dec 2026,
-- https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/main/research/intrinsic-comparison/derived-tensor-descent-and-integral-paths.md
-- This is the elementary witness equivalence, not the actual syntomic computation.
open import Data.Product using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂; trans; sym)

module Marked
  (H P : Set)
  (zeroH : H) (zeroP : P)
  (addH subH : H → H → H)
  (addP subP : P → P → P)
  (c : H → H) (f : H → P)
  (f-add : (x y : H) → f (addH x y) ≡ addP (f x) (f y))
  (f-sub : (x y : H) → f (subH x y) ≡ subP (f x) (f y))
  (c-add : (x y : H) → c (addH x y) ≡ addH (c x) (c y))
  (c-sub : (x y : H) → c (subH x y) ≡ subH (c x) (c y))
  (add-zero : (x : P) → addP x zeroP ≡ x)
  (sub-self : (x : P) → subP x x ≡ zeroP)
  (add-sub : (x : H) → addH x (subH zeroH x) ≡ zeroH)
  where

  TorsionLift : P → Set
  TorsionLift b = Σ H (λ t → (f t ≡ b) × (c t ≡ zeroH))

  Correction : H → Set
  Correction t = Σ H (λ k → (f k ≡ zeroP) ×
    (c k ≡ subH zeroH (c t)))

  lift-to-correction : (b : P) (t : H) → f t ≡ b →
    TorsionLift b → Correction t
  lift-to-correction b t ft (u , fu , cu) =
    subH u t ,
    trans (f-sub u t) (trans (cong₂ subP fu ft) (sub-self b)) ,
    trans (c-sub u t) (cong (λ a → subH a (c t)) cu)

  correction-to-lift : (b : P) (t : H) → f t ≡ b →
    Correction t → TorsionLift b
  correction-to-lift b t ft (k , fk , ck) =
    addH t k ,
    trans (f-add t k) (trans (cong₂ addP ft fk) (add-zero b)) ,
    trans (c-add t k)
      (trans (cong (addH (c t)) ck) (add-sub (c t)))
