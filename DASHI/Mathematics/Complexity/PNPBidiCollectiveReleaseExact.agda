{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBidiCollectiveReleaseExact where

open import DASHI.Core.Prelude using
  (Nat; zero; suc; _+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans;
   +-mono-≤; +-comm; subst; Σ; _,_; _×_; _⊎_; inj₁; inj₂; ⊥)
open import DASHI.Mathematics.Complexity.PNPBidiGlobalPaymentExact using (Hit)

-- All predicates refer to original columns, not projected column IDs.
Blocker : ∀ {Col : Set} →
  (Col → Set) → (Col → Col → Set) → Col → Col → Set
Blocker Y conflict j k = Y k × conflict j k

Released : ∀ {Col : Set} → (Col → Set) → (Col → Set) → Col → Set
Released Y W k = Y k × (W k → ⊥)

Within : ∀ {Col : Set} → (Col → Set) → (Col → Set) → Set
Within {Col} A D = (k : Col) → A k → D k

Requirement : ∀ {Col : Set} →
  (Col → Set) → (Col → Col → Set) → (Col → Set) → Set
Requirement {Col} E B D = Σ Col (λ j → E j × Within (B j) D)

-- Global necessary payment plus original disjointness forces the release
-- of every original conflicting anchor column for at least one payer.
necessaryRelease : ∀ {Col : Set}
  (Y W E : Col → Set) (conflict : Col → Col → Set) →
  ((j k : Col) → W j → W k → conflict j k → ⊥) →
  Hit W E → Requirement E (Blocker Y conflict) (Released Y W)
necessaryRelease Y W E conflict apart (j , (w , e)) =
  j , (e , λ k y → first y , λ wk → apart j k w wk (second y))
  where
  first : ∀ {A B : Set} → A × B → A
  first (a , b) = a
  second : ∀ {A B : Set} → A × B → B
  second (a , b) = b

-- A subfamily of blocker sets that covers every original alternative
-- from below defines the same upward-closed requirement.
compress : ∀ {Col : Set} {E F D : Col → Set}
  {B : Col → Col → Set} →
  ((j : Col) → E j → Σ Col (λ k → F k × Within (B k) (B j))) →
  Requirement E B D → Requirement F B D
compress lower (j , (e , included)) with lower j e
... | k , (f , below) = k , (f , λ x bx → included x (below x bx))

expand : ∀ {Col : Set} {E F D : Col → Set}
  {B : Col → Col → Set} →
  ((j : Col) → F j → E j) →
  Requirement F B D → Requirement E B D
expand included (j , (f , paid)) = j , (included j f , paid)

Union : ∀ {Col : Set} → (Col → Set) → (Col → Set) → Col → Set
Union A B k = A k ⊎ B k

Joint : ∀ {Col : Set} →
  (Col → Set) → (Col → Set) →
  (Col → Col → Set) → (Col → Set) → Set
Joint {Col} E F B D =
  Σ Col (λ j → Σ Col (λ k → E j × (F k × Within (Union (B j) (B k)) D)))

meet : ∀ {Col : Set} {E F D : Col → Set} {B : Col → Col → Set} →
  Requirement E B D → Requirement F B D → Joint E F B D
meet {Col = Col} {D = D} {B = B} (j , (e , left)) (k , (f , right)) =
  j , (k , (e , (f , join)))
  where
  join : (x : Col) → Union (B j) (B k) x → D x
  join x (inj₁ a) = left x a
  join x (inj₂ b) = right x b

unmeet : ∀ {Col : Set} {E F D : Col → Set} {B : Col → Col → Set} →
  Joint E F B D → Requirement E B D × Requirement F B D
unmeet (j , (k , (e , (f , paid)))) =
  (j , (e , λ x bx → paid x (inj₁ bx))) ,
  (k , (f , λ x bx → paid x (inj₂ bx)))

-- Pointwise set-difference inclusion for the old and new anchors.
differenceTriangle : ∀ {Col : Set} {Y Z W : Col → Set} →
  ((j : Col) → Z j ⊎ (Z j → ⊥)) →
  (j : Col) → Released Y W j → Released Y Z j ⊎ Released Z W j
differenceTriangle decide j (y , nw) with decide j
... | inj₁ z = inj₂ (z , nw)
... | inj₂ nz = inj₁ (y , nz)

cancelLeft : (k a b : Nat) → k + a ≤ k + b → a ≤ b
cancelLeft zero a b p = p
cancelLeft (suc k) a b (s≤s p) = cancelLeft k a b p

cancelRight : (a b k : Nat) → a + k ≤ b + k → a ≤ b
cancelRight a b k p =
  cancelLeft k a b
    (subst (λ x → k + a ≤ x) (+-comm b k)
      (subst (λ x → x ≤ b + k) (+-comm a k) p))

-- The executable counts original sets. Here the cardinality budget
-- dOld + outside ≤ difference + dNew is an explicit premise.
transportRadius : (dOld dNew difference outside rOld rNew : Nat) →
  dOld + outside ≤ difference + dNew →
  dNew ≤ rNew →
  difference + rNew ≤ rOld + outside →
  dOld ≤ rOld
transportRadius dOld dNew difference outside rOld rNew triangle within fits =
  cancelRight dOld rOld outside
    (≤-trans triangle (≤-trans (+-mono-≤ ≤-refl within) fits))

transportRefusal : (dOld dNew difference outside rOld rNew : Nat) →
  (dOld ≤ rOld → ⊥) →
  dOld + outside ≤ difference + dNew →
  dNew ≤ rNew →
  difference + rNew ≤ rOld + outside →
  ⊥
transportRefusal dOld dNew difference outside rOld rNew refuse triangle within fits =
  refuse (transportRadius dOld dNew difference outside rOld rNew triangle within fits)
