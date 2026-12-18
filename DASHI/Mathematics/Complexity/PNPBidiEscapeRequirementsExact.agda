{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBidiEscapeRequirementsExact where

open import DASHI.Core.Prelude using
  (Bool; true; false; List; []; _∷_; Σ; _×_; _,_; _⊎_; inj₁; inj₂;
   ⊤; tt; ⊥; ⊥-elim; _≡_; refl; sym; trans)

-- A dummy row has exactly two possible payers: an incumbent and a switch.
-- The executable reduction supplies the actual connected incidence graph.
flip : Bool → Bool
flip true = false
flip false = true

flip-forces-off : ∀ {i : Bool} → flip i ≡ true → i ≡ false
flip-forces-off {false} p = refl
flip-forces-off {true} ()

switchStep : ∀ {u v i : Bool} →
  u ≡ flip i → v ≡ flip i → u ≡ true → v ≡ true
switchStep u v h = trans (trans v (sym u)) h

switchRelease : ∀ {u i : Bool} →
  u ≡ flip i → u ≡ true → i ≡ false
switchRelease u h = flip-forces-off (trans (sym u) h)

data SwitchPath : Bool → Bool → Set where
  stop : ∀ {u} → SwitchPath u u
  step : ∀ {u v z i} →
    u ≡ flip i → v ≡ flip i → SwitchPath v z → SwitchPath u z

propagateSwitch : ∀ {u v} → SwitchPath u v → u ≡ true → v ≡ true
propagateSwitch stop h = h
propagateSwitch (step u v path) h =
  propagateSwitch path (switchStep u v h)

-- Forward guards forbid simultaneous hits of their support families.
-- A backward row that has to be paid, and whose entire remaining domain
-- belongs to a support, forces a hit of that support.
Hit : ∀ {Col : Set} → (Col → Set) → (Col → Set) → Set
Hit {Col} W S = Σ Col (λ j → W j × S j)

rowForcesHit : ∀ {Col : Set} (W D S : Col → Set) →
  Hit W D → ((j : Col) → D j → S j) → Hit W S
rowForcesHit W D S (j , (selected , payer)) contained =
  j , (selected , contained j payer)

AllHit : ∀ {Col : Set} → (Col → Set) → List (Col → Set) → Set
AllHit W [] = ⊤
AllHit W (S ∷ SS) = Hit W S × AllHit W SS

Escape : ∀ {Col : Set} → (Col → Set) → List (Col → Set) → Set
Escape W [] = ⊥
Escape W (S ∷ SS) = (Hit W S → ⊥) ⊎ Escape W SS

-- Finite original selections supply decidability. There is no unrestricted
-- excluded-middle postulate and no polynomial discovery assertion.
allOrEscape : ∀ {Col : Set} (W : Col → Set) (SS : List (Col → Set)) →
  ((S : Col → Set) → Hit W S ⊎ (Hit W S → ⊥)) →
  AllHit W SS ⊎ Escape W SS
allOrEscape W [] decide = inj₁ tt
allOrEscape W (S ∷ SS) decide with decide S
... | inj₂ miss = inj₂ (inj₁ miss)
... | inj₁ hit with allOrEscape W SS decide
...   | inj₁ rest = inj₁ (hit , rest)
...   | inj₂ escape = inj₂ (inj₂ escape)

requiredEscape : ∀ {Col : Set} (W : Col → Set) (SS : List (Col → Set)) →
  ((S : Col → Set) → Hit W S ⊎ (Hit W S → ⊥)) →
  (AllHit W SS → ⊥) → Escape W SS
requiredEscape W SS decide refuse with allOrEscape W SS decide
... | inj₁ hits = ⊥-elim (refuse hits)
... | inj₂ escape = escape

-- A superset escape is covered by the branch avoiding its subset.
escapeSubset : ∀ {Col : Set} (W S T : Col → Set) →
  ((j : Col) → S j → T j) → (Hit W T → ⊥) → Hit W S → ⊥
escapeSubset W S T contained miss (j , (selected , supported)) =
  miss (j , (selected , contained j supported))
