{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBidiGlobalPaymentExact where

open import DASHI.Core.Prelude using
  (List; []; _∷_; Σ; _×_; _,_; _⊎_; inj₁; inj₂; ⊤; tt;
   ⊥; ⊥-elim; _≡_; refl)
open import DASHI.Mathematics.Complexity.PNPBidiResidualQuotientExact
  using (Cover)

Hit : ∀ {Col : Set} → (Col → Set) → (Col → Set) → Set
Hit {Col} W E = Σ Col (λ j → W j × E j)

-- For each original support, the selected payer of a chosen original row
-- lies either in the support or in its alternative payment domain.
record PaymentLink (Col : Set) : Set₁ where
  field
    support alternative : Col → Set

AllSupports : ∀ {Col : Set} → (Col → Set) → List (PaymentLink Col) → Set
AllSupports W [] = ⊤
AllSupports W (p ∷ ps) = Hit W (PaymentLink.support p) × AllSupports W ps

AnyAlternative : ∀ {Col : Set} → (Col → Set) → List (PaymentLink Col) → Set
AnyAlternative W [] = ⊥
AnyAlternative W (p ∷ ps) =
  Hit W (PaymentLink.alternative p) ⊎ AnyAlternative W ps

splitPayments : ∀ {Col : Set} (W : Col → Set)
  (ps : List (PaymentLink Col)) →
  ((p : PaymentLink Col) →
    Hit W (PaymentLink.support p) ⊎ Hit W (PaymentLink.alternative p)) →
  AllSupports W ps ⊎ AnyAlternative W ps
splitPayments W [] payer = inj₁ tt
splitPayments W (p ∷ ps) payer with payer p
... | inj₂ alternative = inj₂ (inj₁ alternative)
... | inj₁ hit with splitPayments W ps payer
...   | inj₁ hits = inj₁ (hit , hits)
...   | inj₂ alternative = inj₂ (inj₂ alternative)

-- A verified forward guard forbids simultaneous support payments.
-- Consequently some original alternative payment is necessary.
demandFromGuard : ∀ {Col : Set} (W : Col → Set)
  (ps : List (PaymentLink Col)) →
  ((p : PaymentLink Col) →
    Hit W (PaymentLink.support p) ⊎ Hit W (PaymentLink.alternative p)) →
  (AllSupports W ps → ⊥) → AnyAlternative W ps
demandFromGuard W ps payer refuse with splitPayments W ps payer
... | inj₁ all = ⊥-elim (refuse all)
... | inj₂ alternative = alternative

-- A demand column crossing the paid-row boundary cannot belong to a
-- completion containing ANY prefix cover of those paid rows.
record Crossing {Row Col : Set} (inc : Col → Row → Set)
  (P : Row → Set) (j : Col) : Set where
  field
    p q : Row
    hitP : inc j p
    hitQ : inc j q
    paid : P p
    unpaid : P q → ⊥

crossingRefutes : ∀ {Row Col : Set} {inc : Col → Row → Set}
  {P U : Row → Set} {A B E : Col → Set}
  (prefix : Cover inc P A) (full : Cover inc U B) →
  ((j : Col) → Cover.selected prefix j → Cover.selected full j) →
  Hit (Cover.selected full) E →
  ((j : Col) → E j → Crossing inc P j) →
  ⊥
crossingRefutes {inc = inc} {P = P} prefix full contained (j , (selected , demanded)) cross =
  reject (cross j demanded)
  where
  reject : Crossing inc P j → ⊥
  reject c with Cover.pays prefix (Crossing.p c) (Crossing.paid c)
  ... | k , (chosen , incident) with
    Cover.unique full (Crossing.p c) j k selected (contained k chosen)
      (Crossing.hitP c) incident
  ...   | refl = Crossing.unpaid c
    (Cover.inRows prefix j (Crossing.q c) chosen (Crossing.hitQ c))

-- Resolution of a source-global necessary payment with another demand.
-- For selected pivot j, every selected payer of H must avoid its conflict
-- set. The original exact-one geometry discharges this premise.
discharge : ∀ {Col : Set} (W E H : Col → Set)
  (pivot : Col) (conflict : Col → Set) →
  ((j : Col) → (j ≡ pivot) ⊎ (j ≡ pivot → ⊥)) →
  (W pivot → (j : Col) → W j → H j → conflict j → ⊥) →
  Hit W E → Hit W H →
  Hit W (λ j → (E j × (j ≡ pivot → ⊥)) ⊎
               (H j × (conflict j → ⊥)))
discharge W E H pivot conflict decide apart (j , (selected , e)) h
  with decide j
... | inj₂ different = j , (selected , inj₁ (e , different))
... | inj₁ refl with h
...   | k , (chosen , demand) =
  k , (chosen , inj₂ (demand , apart selected k chosen demand))
