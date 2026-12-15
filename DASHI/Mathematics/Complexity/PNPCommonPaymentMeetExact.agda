{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPCommonPaymentMeetExact where

open import DASHI.Core.Prelude using
  (Σ; _,_; _×_; _⊎_; inj₁; inj₂; _≡_; sym; subst)

-- Johl Brown / DASHI, ChatGPT-assisted. Exact common-payment contraction.
-- Classical constraint propagation and disjointness; no solver axiom.
-- 'Chosen' is membership in an original disjoint cover, and 'cross'
-- is the verified consequence of original incidence and disjointness.

Payment : {C : Set} → (C → Set) → (C → Set) → Set
Payment {C} E Chosen = Σ C (λ j → E j × Chosen j)

commonPayment : {C : Set} {D E Chosen : C → Set} →
  ((j k : C) → D j → E k → Chosen j → Chosen k → j ≡ k) →
  Payment D Chosen → Payment E Chosen →
  Payment (λ j → D j × E j) Chosen
commonPayment {E = E} cross (j , (dj , wj)) (k , (ek , wk)) =
  j , ((dj , subst E (sym (cross j k dj ek wj wk)) ek) , wj)

-- The fixed live bank is a decidable partition represented by evidence.
-- Outside payments must be retained when transporting a scoped meet.
Escape : {C : Set} → (C → Set) → (C → Set) →
  (C → Set) → (C → Set) → C → Set
Escape D E Live Outside j =
  (((D j ⊎ E j) × Outside j) ⊎ ((D j × E j) × Live j))

globalMeet : {C : Set} {D E Chosen Live Outside : C → Set} →
  ((j : C) → Live j ⊎ Outside j) →
  ((j k : C) → D j → E k → Live j → Live k →
    Chosen j → Chosen k → j ≡ k) →
  Payment D Chosen → Payment E Chosen →
  Payment (Escape D E Live Outside) Chosen
globalMeet {E = E} {Live = Live} split cross
  (j , (dj , wj)) (k , (ek , wk)) with split j | split k
... | inj₂ outj | _ =
  j , (inj₁ (inj₁ dj , outj) , wj)
... | inj₁ lj | inj₂ outk =
  k , (inj₁ (inj₂ ek , outk) , wk)
... | inj₁ lj | inj₁ lk =
  j , (inj₂ ((dj , subst E (sym (cross j k dj ek lj lk wj wk)) ek) , lj) , wj)

-- A guarded source-global requirement is an implication producing an
-- original selected payment; both original activation guards are retained.
guardedMeet : {C : Set} {D E Chosen Live Outside : C → Set} {G H : Set} →
  ((j : C) → Live j ⊎ Outside j) →
  ((j k : C) → D j → E k → Live j → Live k →
    Chosen j → Chosen k → j ≡ k) →
  (G → Payment D Chosen) → (H → Payment E Chosen) →
  G × H → Payment (Escape D E Live Outside) Chosen
guardedMeet split cross d e (g , h) = globalMeet split cross (d g) (e h)
