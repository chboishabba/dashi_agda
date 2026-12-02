{-# OPTIONS --safe #-}
module DASHI.Crypto.BoundedRecoveryNormChartExact where

-- Reuse literal BoundedFibre/ShortKernel, not a new security predicate.
-- A certified coordinate transport must preserve the DECLARED norm,
-- the equation and nonzero condition. No witness discovery supplied.
open import DASHI.Core.Prelude
import DASHI.Crypto.BoundedRecoveryResidualWeldExact as W

record Chart (M N : W.BoundedMap) : Set where
  field
    forth : W.Vector M → W.Vector N
    back : W.Vector N → W.Vector M
    image : W.Image M → W.Image N
    imageInjective : ∀ a b → image a ≡ image b → a ≡ b
    backForth : ∀ x → back (forth x) ≡ x
    forthBack : ∀ y → forth (back y) ≡ y
    zeroExact : forth (W.zeroVector M) ≡ W.zeroVector N
    imageZero : image (W.zeroImage M) ≡ W.zeroImage N
    commute : ∀ x → W.apply N (forth x) ≡ image (W.apply M x)
    normExact : ∀ x → W.norm N (forth x) ≡ W.norm M x
open Chart public

backZero : ∀ {M N} (C : Chart M N) → back C (W.zeroVector N) ≡ W.zeroVector M
backZero {M} C = trans (cong (back C) (sym (zeroExact C))) (backForth C (W.zeroVector M))

backNorm : ∀ {M N} (C : Chart M N) y → W.norm M (back C y) ≡ W.norm N y
backNorm {N = N} C y = trans (sym (normExact C (back C y)))
  (cong (W.norm N) (forthBack C y))

forwardFibre : ∀ {M N} (C : Chart M N) target beta x →
  W.BoundedFibre M target beta x →
  W.BoundedFibre N (image C target) beta (forth C x)
forwardFibre {N = N} C target beta x (eq , bound) =
  trans (commute C x) (cong (image C) eq) ,
  subst (_≤ beta) (sym (normExact C x)) bound

backwardFibre : ∀ {M N} (C : Chart M N) target beta y →
  W.BoundedFibre N (image C target) beta y →
  W.BoundedFibre M target beta (back C y)
backwardFibre {M} {N} C target beta y (eq , bound) =
  imageInjective C (W.apply M (back C y)) target
    (trans (sym (commute C (back C y)))
      (trans (cong (W.apply N) (forthBack C y)) eq)) ,
  subst (_≤ beta) (sym (backNorm C y)) bound

forwardNonzero : ∀ {M N} (C : Chart M N) x →
  (x ≡ W.zeroVector M → ⊥) → (forth C x ≡ W.zeroVector N → ⊥)
forwardNonzero C x nz eq = nz
  (trans (sym (backForth C x)) (trans (cong (back C) eq) (backZero C)))

backwardNonzero : ∀ {M N} (C : Chart M N) y →
  (y ≡ W.zeroVector N → ⊥) → (back C y ≡ W.zeroVector M → ⊥)
backwardNonzero C y nz eq = nz
  (trans (sym (forthBack C y)) (trans (cong (forth C) eq) (zeroExact C)))

forwardKernel : ∀ {M N} (C : Chart M N) beta x →
  W.ShortKernel M beta x → W.ShortKernel N beta (forth C x)
forwardKernel {M} {N} C beta x (w , nz) =
  subst (λ target → W.BoundedFibre N target beta (forth C x))
    (imageZero C) (forwardFibre C (W.zeroImage M) beta x w) ,
  forwardNonzero C x nz

backwardKernel : ∀ {M N} (C : Chart M N) beta y →
  W.ShortKernel N beta y → W.ShortKernel M beta (back C y)
backwardKernel {M} {N} C beta y (w , nz) =
  backwardFibre C (W.zeroImage M) beta y
    (subst (λ target → W.BoundedFibre N target beta y) (sym (imageZero C)) w) ,
  backwardNonzero C y nz

-- Pointwise completeness, distinct from an enumerator or efficient producer.
coverFibre : ∀ {M N} (C : Chart M N) target beta y →
  W.BoundedFibre N (image C target) beta y →
  Σ (W.Vector M) (λ x → W.BoundedFibre M target beta x × (forth C x ≡ y))
coverFibre C target beta y w =
  back C y , backwardFibre C target beta y w , forthBack C y

coverKernel : ∀ {M N} (C : Chart M N) beta y →
  W.ShortKernel N beta y →
  Σ (W.Vector M) (λ x → W.ShortKernel M beta x × (forth C x ≡ y))
coverKernel C beta y w =
  back C y , backwardKernel C beta y w , forthBack C y
