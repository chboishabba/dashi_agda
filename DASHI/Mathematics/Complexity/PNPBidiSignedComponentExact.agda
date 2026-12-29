{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBidiSignedComponentExact where

open import DASHI.Core.Prelude using
  (Nat; List; []; _∷_; Σ; _,_; _×_; _⊎_; inj₁; inj₂;
   ⊤; tt; ⊥; ⊥-elim; _≡_; refl)
open import DASHI.Mathematics.Complexity.PNPBidiGlobalPaymentExact using (Hit)

-- Original positive selected and negative excluded support.
record Guard (Col : Set) : Set₁ where
  field
    pos neg : Col → Set

Holds : ∀ {Col : Set} → (Col → Set) → Guard Col → Set
Holds {Col} W g =
  ((j : Col) → Guard.pos g j → W j) ×
  ((j : Col) → Guard.neg g j → W j → ⊥)

Refuses : ∀ {Col : Set} →
  ((Col → Set) → Set) → Guard Col → Set₁
Refuses {Col} Complete g =
  (W : Col → Set) → Complete W → Holds W g → ⊥

-- The original disjointness law is used to discharge the negative
-- requirements of a newly selected original payer.
releaseBlocker : ∀ {Col : Set} (W : Col → Set)
  (conflict : Col → Col → Set) →
  ((j k : Col) → W j → W k → conflict j k → ⊥) →
  (j k : Col) → W j → conflict j k → W k → ⊥
releaseBlocker W conflict apart j k wj hit wk = apart j k wj wk hit

-- A necessary original payer domain plus a refutation of every payer
-- is a refutation of the common parent requirements.
allPayersRefute : ∀ {Col : Set}
  (Complete : (Col → Set) → Set)
  (g : Guard Col) (E : Col → Set) →
  ((W : Col → Set) → Complete W → Hit W E) →
  ((W : Col → Set) → Complete W → Holds W g →
    (j : Col) → E j → W j → ⊥) →
  Refuses Complete g
allPayersRefute Complete g E pay refuse W c holds with pay W c
... | j , (w , e) = refuse W c holds j e w

-- A surplus has two conflicting original columns. At least one must
-- be absent. Both backward alternatives must be discharged.
overlapRefute : ∀ {Col : Set}
  (W : Col → Set) (j k : Col) →
  (W j ⊎ (W j → ⊥)) →
  (W j → W k → ⊥) →
  ((W j → ⊥) → ⊥) →
  ((W k → ⊥) → ⊥) → ⊥
overlapRefute W j k (inj₁ wj) apart left right =
  right (apart wj)
overlapRefute W j k (inj₂ nwj) apart left right = left nwj

data All {Col : Set} (P : Col → Set) : List Col → Set where
  nil : All P []
  cons : ∀ {j js} → P j → All P js → All P (j ∷ js)

data Any {Col : Set} (P : Col → Set) : List Col → Set where
  here : ∀ {j js} → P j → Any P (j ∷ js)
  there : ∀ {j js} → Any P js → Any P (j ∷ js)

splitSelected : ∀ {Col : Set} (W : Col → Set)
  (decide : (j : Col) → W j ⊎ (W j → ⊥))
  (js : List Col) → All W js ⊎ Any (λ j → W j → ⊥) js
splitSelected W decide [] = inj₁ nil
splitSelected W decide (j ∷ js) with decide j
... | inj₂ absent = inj₂ (here absent)
... | inj₁ w with splitSelected W decide js
...   | inj₁ all = inj₁ (cons w all)
...   | inj₂ absent = inj₂ (there absent)

splitExcluded : ∀ {Col : Set} (W : Col → Set)
  (decide : (j : Col) → W j ⊎ (W j → ⊥))
  (js : List Col) → All (λ j → W j → ⊥) js ⊎ Any W js
splitExcluded W decide [] = inj₁ nil
splitExcluded W decide (j ∷ js) with decide j
... | inj₁ w = inj₂ (here w)
... | inj₂ absent with splitExcluded W decide js
...   | inj₁ all = inj₁ (cons absent all)
...   | inj₂ w = inj₂ (there w)

-- Direct signed original clause: some required positive column is
-- absent OR some required negative column is present.
signedReturn : ∀ {Col : Set} (W : Col → Set)
  (decide : (j : Col) → W j ⊎ (W j → ⊥))
  (P N : List Col) →
  (All W P → All (λ j → W j → ⊥) N → ⊥) →
  Any (λ j → W j → ⊥) P ⊎ Any W N
signedReturn W decide P N refuse with splitSelected W decide P
... | inj₂ absent = inj₁ absent
... | inj₁ selected with splitExcluded W decide N
...   | inj₂ chosen = inj₂ chosen
...   | inj₁ excluded = ⊥-elim (refuse selected excluded)

-- If a negative original premise has no live representative, the
-- restricted signed clause is already satisfied.
negativeOutside : ∀ {Col : Set} (W V : Col → Set)
  ((j : Col) → W j → V j) →
  (j : Col) → (V j → ⊥) → W j → ⊥
negativeOutside W V within j absent w = absent (within j w)

-- Exact pointwise frontier update: original row-count equality outside
-- the affected incidence support is explicit. No assumption of a small
-- affected component or a uniform polynomial acquisition bound.
frontierUpdate : ∀ {Row : Set}
  (affected : Row → Set)
  (decide : (r : Row) → affected r ⊎ (affected r → ⊥))
  (before after : Row → Nat) →
  ((r : Row) → (affected r → ⊥) → before r ≡ after r) →
  (r : Row) → Σ Nat (λ v → v ≡ after r)
frontierUpdate affected decide before after unchanged r with decide r
... | inj₁ hit = after r , refl
... | inj₂ miss = before r , unchanged r miss


-- A known backward endpoint supplies a forward move at every defect.
-- This is conditional witness extraction, not an acquisition oracle.
deficitPayer : ∀ {Col : Set} (W Live E : Col → Set) →
  Hit W E →
  ((j : Col) → E j → Live j → ⊥) →
  Σ Col (λ j → W j × (E j × (Live j → ⊥)))
deficitPayer W Live E (j , (w , e)) unpaid =
  j , (w , (e , unpaid j e))

surplusRelease : ∀ {Col : Set} (W : Col → Set) (j k : Col) →
  (W j ⊎ (W j → ⊥)) →
  (W j → W k → ⊥) →
  (W j → ⊥) ⊎ (W k → ⊥)
surplusRelease W j k (inj₁ w) apart = inj₂ (apart w)
surplusRelease W j k (inj₂ nw) apart = inj₁ nw

-- The same previously checked child guard can be consumed before
-- choosing the original payer, if the original transition implies it.
prospectiveRefusal : ∀ {Col : Set}
  (Complete : (Col → Set) → Set)
  (parent child : Guard Col) (j : Col) →
  Refuses Complete child →
  ((W : Col → Set) → Complete W → Holds W parent →
    W j → Holds W child) →
  (W : Col → Set) → Complete W → Holds W parent → W j → ⊥
prospectiveRefusal Complete parent child j refuse transport W c h w =
  refuse W c (transport W c h w)

-- A guard watch is only an index.  A prospective refusal requires
-- an actual proof of the child's whole support, never just its watch.
