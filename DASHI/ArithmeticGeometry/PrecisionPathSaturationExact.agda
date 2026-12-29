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

-- Primitive precision ladder: the RA224 correction is in the finite source
-- image, and coefficient inclusion kills the reduction of c-torsion.
-- Abstract algebraic implication with explicit laws; the actual syntomic
-- coefficient triangles and primitive class identity are proved in the note.
module PrimitiveFiniteReceiver
  (A H B R T : Set)
  (zeroH : H) (zeroR : R) (zeroT : T)
  (addH : H → H → H) (addB : B → B → B)
  (addR : R → R → R) (addT : T → T → T)
  (h c : H → H) (rho : A → H)
  (redA : A → B) (redH : H → R)
  (source : B → R) (incl : R → T)
  (red-add : (x y : H) → redH (addH x y) ≡ addR (redH x) (redH y))
  (red-h : (z : H) → redH (h z) ≡ zeroR)
  (red-right-zero : (x : R) → addR x zeroR ≡ x)
  (target-right-zero : (x : T) → addT x zeroT ≡ x)
  (natural-red : (a : A) → redH (rho a) ≡ source (redA a))
  (source-add : (x y : B) → source (addB x y) ≡ addR (source x) (source y))
  (incl-add : (x y : R) → incl (addR x y) ≡ addT (incl x) (incl y))
  (torsion-killed : (u : H) → c u ≡ zeroH → incl (redH u) ≡ zeroT)
  where

  reduce-charge : (p z u : H) (a : A) →
    addH p (h z) ≡ addH (rho a) u →
    redH p ≡ addR (source (redA a)) (redH u)
  reduce-charge p z u a e =
    trans (sym (red-right-zero (redH p)))
      (trans (cong (addR (redH p)) (sym (red-h z)))
        (trans (sym (red-add p (h z)))
          (trans (cong redH e)
            (trans (red-add (rho a) u)
              (cong (λ x → addR x (redH u)) (natural-red a))))))

  finite-charge : (p z u : H) (a : A) →
    addH p (h z) ≡ addH (rho a) u → c u ≡ zeroH →
    incl (redH p) ≡ incl (source (redA a))
  finite-charge p z u a e cu =
    trans (cong incl (reduce-charge p z u a e))
      (trans (incl-add (source (redA a)) (redH u))
        (trans (cong (addT (incl (source (redA a)))) (torsion-killed u cu))
          (target-right-zero (incl (source (redA a))))))

  primitive-receiver : (p z u : H) (a : A) (s : B) (mark : R) →
    addH p (h z) ≡ addH (rho a) u → c u ≡ zeroH →
    mark ≡ addR (redH p) (source s) →
    Σ B (λ b → incl mark ≡ incl (source b))
  primitive-receiver p z u a s mark e cu m = addB (redA a) s ,
    trans (cong incl m)
      (trans (incl-add (redH p) (source s))
        (trans (cong (λ x → addT x (incl (source s))) (finite-charge p z u a e cu))
          (trans (sym (incl-add (source (redA a)) (source s)))
            (cong incl (sym (source-add (redA a) s))))))

-- At the finite Fontaine–Messing cutoff the divided Frobenius vanishes
-- on the common filtration tail, so its comparison is negative identity.
-- This supplies a boundary for every cycle of that tail's mapping fibre.
module NegativeIdentityTail
  (A B C : Set)
  (zeroC : C) (zeroA : A)
  (negA : A → A) (negB : B → B)
  (subA : A → A → A)
  (d : A → B) (e : C → A)
  (d-neg : (b : A) → d (negA b) ≡ negB (d b))
  (neg-negA : (b : A) → negA (negA b) ≡ b)
  (neg-negB : (a : B) → negB (negB a) ≡ a)
  (e-zero : e zeroC ≡ zeroA)
  (sub-zero : (b : A) → subA b zeroA ≡ b)
  where

  tail-cycle-boundary : (a : B) (b : A) → negB a ≡ d b →
    Σ A (λ x → Σ C (λ y → (d x ≡ a) × (subA (negA x) (e y) ≡ b)))
  tail-cycle-boundary a b h =
    negA b , zeroC ,
    trans (d-neg b) (trans (cong negB (sym h)) (neg-negB a)) ,
    trans (cong₂ subA (neg-negA b) e-zero) (sub-zero b)

-- Grade-wise contraction must transport the source-cycle defect when the
-- original precision map does not preserve the chosen splitting.
-- The polynomial/PD grading and nilpotent inverse are proved in the note.
module PrecisionSourceCharge
  (S0 S1 S2 T0 T1 : Set)
  (addS : S1 → S1 → S1)
  (addT subT : T1 → T1 → T1)
  (d0 : S0 → S1) (d1 : S1 → S2) (e0 : T0 → T1)
  (h1 : S1 → S0) (h2 : S2 → S1)
  (P : S1 → S1) (rho0 : S0 → T0) (rho1 : S1 → T1)
  (split : (x : S1) → x ≡ addS (P x) (addS (d0 (h1 x)) (h2 (d1 x))))
  (rho-add : (x y : S1) → rho1 (addS x y) ≡ addT (rho1 x) (rho1 y))
  (rho-chain : (x : S0) → rho1 (d0 x) ≡ e0 (rho0 x))
  (assocT : (x y z : T1) → addT x (addT y z) ≡ addT (addT x y) z)
  (cancelT : (x y : T1) → subT (addT x y) y ≡ x)
  where

  corrected-precision : (x : S1) →
    subT (rho1 x) (rho1 (h2 (d1 x))) ≡
    addT (rho1 (P x)) (e0 (rho0 (h1 x)))
  corrected-precision x =
    trans (cong (λ y → subT y (rho1 (h2 (d1 x)))) (cong rho1 (split x)))
      (trans (cong (λ y → subT y (rho1 (h2 (d1 x))))
          (trans (rho-add (P x) (addS (d0 (h1 x)) (h2 (d1 x))))
            (trans (cong (addT (rho1 (P x))) (rho-add (d0 (h1 x)) (h2 (d1 x))))
              (trans (cong (λ y → addT (rho1 (P x)) (addT y (rho1 (h2 (d1 x))))) (rho-chain (h1 x)))
                (assocT (rho1 (P x)) (e0 (rho0 (h1 x))) (rho1 (h2 (d1 x)))))))
        (cancelT (addT (rho1 (P x)) (e0 (rho0 (h1 x)))) (rho1 (h2 (d1 x)))))

-- Ordinary periodic multiplication has a relation-valued curvature in the
-- PD envelope. The relation direction cannot be discarded before reduction.
module PeriodicConormalPayment
  (R : Set) (zero : R)
  (mul sub : R → R → R)
  (sub-self : (x : R) → sub x x ≡ zero)
  where

  uncurve : (a b z f : R) → mul a b ≡ mul z f →
    sub (mul a b) (mul z f) ≡ zero
  uncurve a b z f h =
    trans (cong (λ x → sub x (mul z f)) h) (sub-self (mul z f))

-- Keep the annihilator of a nonunit original row after a pivot update.
module PersistentRowPayment
  (R : Set) (zero : R)
  (add mul : R → R → R)
  (dist : (k x y : R) → mul k (add x y) ≡ add (mul k x) (mul k y))
  (assoc : (k v x : R) → mul k (mul v x) ≡ mul (mul k v) x)
  (zero-mul : (x : R) → mul zero x ≡ zero)
  (zero-add : (x : R) → add zero x ≡ x)
  where

  annihilator-tail : (k v x r b : R) → mul k v ≡ zero →
    add (mul v x) r ≡ b → mul k r ≡ mul k b
  annihilator-tail k v x r b hk hr =
    sym (trans (cong (mul k) (sym hr))
      (trans (dist k (mul v x) r)
        (trans (cong (λ t → add t (mul k r)) (assoc k v x))
          (trans (cong (λ t → add (mul t x) (mul k r)) hk)
            (trans (cong (λ t → add t (mul k r)) (zero-mul x))
              (zero-add (mul k r)))))))

-- Unit ambiguity in the integral syntomic comparison is immaterial for
-- the marked image consumer. These are explicit inverse witnesses.
module UnitMarkedConsumer
  (S T : Set)
  (f : S → T)
  (scaleS unscaleS : S → S)
  (scaleT unscaleT : T → T)
  (f-scale : (x : S) → f (scaleS x) ≡ scaleT (f x))
  (f-unscale : (x : S) → f (unscaleS x) ≡ unscaleT (f x))
  (unscale-scale : (y : T) → unscaleT (scaleT y) ≡ y)
  where

  scale-witness : (m : T) → Σ S (λ x → f x ≡ m) →
    Σ S (λ x → f x ≡ scaleT m)
  scale-witness m (x , h) =
    scaleS x , trans (f-scale x) (cong scaleT h)

  unscale-witness : (m : T) → Σ S (λ x → f x ≡ scaleT m) →
    Σ S (λ x → f x ≡ m)
  unscale-witness m (x , h) =
    unscaleS x , trans (f-unscale x)
      (trans (cong unscaleT h) (unscale-scale m))

-- Restore the original positive witness after the midpoint lift was
-- made reversal-equivariant. On a source cycle the lift difference
-- has the explicit boundary dJ; the coefficient inclusion is retained.
module MidpointWitnessReplay
  (S U T : Set)
  (r rEq : S → T) (j : S → U) (d : U → T)
  (addU : U → U → U) (addT : T → T → T)
  (cU : U → U) (cT : T → T)
  (d-add : (u v : U) → d (addU u v) ≡ addT (d u) (d v))
  (d-c : (u : U) → d (cU u) ≡ cT (d u))
  (c-add : (a b : T) → cT (addT a b) ≡ addT (cT a) (cT b))
  (assoc : (a b c : T) → addT a (addT b c) ≡ addT (addT a b) c)
  (comm : (a b : T) → addT a b ≡ addT b a)
  where

  replay : (x : S) (u : U) (m : T) →
    rEq x ≡ addT (r x) (d (j x)) →
    addT (cT (rEq x)) (d u) ≡ m →
    addT (cT (r x)) (d (addU u (cU (j x)))) ≡ m
  replay x u m defect witness =
    trans (cong (addT (cT (r x))) (d-add u (cU (j x))))
      (trans (cong (λ y → addT (cT (r x)) (addT (d u) y)) (d-c (j x)))
        (trans (cong (addT (cT (r x))) (comm (d u) (cT (d (j x)))))
          (trans (assoc (cT (r x)) (cT (d (j x))) (d u))
            (trans (cong (λ y → addT y (d u)) (sym (c-add (r x) (d (j x)))))
              (trans (cong (λ y → addT (cT y) (d u)) (sym defect)) witness)))))

-- Exact reuse of the original lifted pullback on an odd functional.
-- The additive sign law is a property of the admitted original linear map.
module OddPullReuse
  (A B : Set) (pull : A → B) (rev negA : A → A) (negB : B → B)
  (pull-neg : (a : A) → pull (negA a) ≡ negB (pull a))
  where

  odd-reuse : (a : A) → rev a ≡ negA a →
    pull (rev a) ≡ negB (pull a)
  odd-reuse a h = trans (cong pull h) (pull-neg a)
