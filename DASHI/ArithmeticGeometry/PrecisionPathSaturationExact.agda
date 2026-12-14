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

-- RA224 to CP093-P2 first-bottom restriction: the residual after subtracting
-- a k-multiple is tested by L2 on the original source and on its image.
-- This is the group-algebra step only, not the cone/Bockstein calculation.
module ImageCharge
  (A H : Set)
  (zeroA : A) (zeroH : H)
  (subA : A → A → A) (subH : H → H → H)
  (kA lA : A → A) (rho : A → H)
  (scaleH : H → H)
  (rho-zero : rho zeroA ≡ zeroH)
  (rho-sub : (x y : A) → rho (subA x y) ≡ subH (rho x) (rho y))
  (rho-l : (x : A) → rho (lA x) ≡ scaleH (rho x))
  (scale-sub : (x y : H) → scaleH (subH x y) ≡ subH (scaleH x) (scaleH y))
  (sub-self : (x : H) → subH x x ≡ zeroH)
  (sub-zero : (x y : H) → subH x y ≡ zeroH → x ≡ y)
  where

  SourceCorrection : A → Set
  SourceCorrection p = Σ A (λ a → lA (subA p (kA a)) ≡ zeroA)

  ImageCorrection : A → Set
  ImageCorrection p = Σ A (λ a →
    scaleH (subH (rho p) (rho (kA a))) ≡ zeroH)

  ImageEquality : A → Set
  ImageEquality p = Σ A (λ a → scaleH (rho p) ≡ scaleH (rho (kA a)))

  source-to-image : (p : A) → SourceCorrection p → ImageCorrection p
  source-to-image p (a , h) = a ,
    trans (cong scaleH (sym (rho-sub p (kA a))))
      (trans (sym (rho-l (subA p (kA a))))
        (trans (cong rho h) rho-zero))

  image-to-equality : (p : A) → ImageCorrection p → ImageEquality p
  image-to-equality p (a , h) = a ,
    sub-zero (scaleH (rho p)) (scaleH (rho (kA a)))
      (trans (sym (scale-sub (rho p) (rho (kA a)))) h)

  equality-to-image : (p : A) → ImageEquality p → ImageCorrection p
  equality-to-image p (a , h) = a ,
    trans (scale-sub (rho p) (rho (kA a)))
      (trans (cong (λ x → subH x (scaleH (rho (kA a)))) h)
        (sub-self (scaleH (rho (kA a)))))
