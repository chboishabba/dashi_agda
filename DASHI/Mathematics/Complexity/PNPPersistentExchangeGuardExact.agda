{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPPersistentExchangeGuardExact where

open import DASHI.Core.Prelude using (Σ; _×_; _,_; proj₁; proj₂; _⊎_; inj₁; inj₂; ⊥; ⊥-elim)

-- Original paid rows and released owners are intentionally different sorts.
-- A guard requires positive paid rows, negative paid rows, and releases.
record Carrier (Row Owner : Set) : Set₁ where
  field
    paid : Row → Set
    released : Owner → Set

record Guard (Row Owner : Set) : Set₁ where
  field
    positive negative : Row → Set
    owners : Owner → Set

record Column (Row Owner : Set) : Set₁ where
  field
    rows : Row → Set
    blockers : Owner → Set
    rowChoice : (r : Row) → rows r ⊎ (rows r → ⊥)
    ownerChoice : (j : Owner) → blockers j ⊎ (blockers j → ⊥)

record Holds {Row Owner : Set}
  (g : Guard Row Owner) (s : Carrier Row Owner) : Set where
  field
    positivePaid : (r : Row) → Guard.positive g r → Carrier.paid s r
    negativeUnpaid : (r : Row) → Guard.negative g r → Carrier.paid s r → ⊥
    ownersReleased : (j : Owner) → Guard.owners g j → Carrier.released s j

advance : ∀ {Row Owner} → Carrier Row Owner → Column Row Owner → Carrier Row Owner
advance s c = record
  { paid = λ r → Carrier.paid s r ⊎ Column.rows c r
  ; released = λ j → Carrier.released s j ⊎ Column.blockers c j
  }

pull : ∀ {Row Owner} → Guard Row Owner → Column Row Owner → Guard Row Owner
pull g c = record
  { positive = λ r → Guard.positive g r × (Column.rows c r → ⊥)
  ; negative = Guard.negative g
  ; owners = λ j → Guard.owners g j × (Column.blockers c j → ⊥)
  }

-- This is the exact backwards transport rule. The negative guard must not
-- intersect the newly paid column; membership is decided on the original
-- finite incidence carrier by the executable receiver.
transport : ∀ {Row Owner} (g : Guard Row Owner) (s : Carrier Row Owner)
  (c : Column Row Owner) →
  ((r : Row) → Guard.negative g r → Column.rows c r → ⊥) →
  Holds (pull g c) s → Holds g (advance s c)
transport g s c disjoint h = record
  { positivePaid = pos
  ; negativeUnpaid = neg
  ; ownersReleased = own
  }
  where
  pos : (r : _) → Guard.positive g r → Carrier.paid (advance s c) r
  pos r q with Column.rowChoice c r
  ... | inj₁ a = inj₂ a
  ... | inj₂ a = inj₁ (Holds.positivePaid h r (q , a))

  neg : (r : _) → Guard.negative g r → Carrier.paid (advance s c) r → ⊥
  neg r q (inj₁ a) = Holds.negativeUnpaid h r q a
  neg r q (inj₂ a) = disjoint r q a

  own : (j : _) → Guard.owners g j → Carrier.released (advance s c) j
  own j q with Column.ownerChoice c j
  ... | inj₁ a = inj₂ a
  ... | inj₂ a = inj₁ (Holds.ownersReleased h j (q , a))

-- A transported guard can reuse an existing obstruction on the child.
-- The obstruction's validity and depth scope are established separately.
reuseRefutation : ∀ {Row Owner} (g : Guard Row Owner) (s : Carrier Row Owner)
  (c : Column Row Owner) →
  ((r : Row) → Guard.negative g r → Column.rows c r → ⊥) →
  (Holds g (advance s c) → ⊥) → Holds (pull g c) s → ⊥
reuseRefutation g s c disjoint refuse h =
  refuse (transport g s c disjoint h)

-- Full endpoint -> eligible exterior prefix -> original guard.
-- An eligible selected column is exterior and avoids every negative row.
-- No inference from a depth-limited guard to an unrestricted endpoint.
record EndpointSelection (Row Owner Col : Set) (g : Guard Row Owner) : Set₁ where
  field
    column : Col → Column Row Owner
    selected exterior : Col → Set

  Eligible : Col → Set
  Eligible j = selected j × (exterior j ×
    ((r : Row) → Guard.negative g r → Column.rows (column j) r → ⊥))

  rowSupport : Row → Set
  rowSupport r = Σ Col (λ j → Eligible j × Column.rows (column j) r)

  ownerSupport : Owner → Set
  ownerSupport o = Σ Col (λ j → Eligible j × Column.blockers (column j) o)

  prefixCarrier : Carrier Row Owner
  prefixCarrier = record { paid = rowSupport ; released = ownerSupport }

  -- This is the exact compact endpoint support family receiver:
  -- if every positive row and released owner has an eligible selected
  -- payer, their union realizes the original signed guard.
  supportHolds :
    ((r : Row) → Guard.positive g r → rowSupport r) →
    ((o : Owner) → Guard.owners g o → ownerSupport o) →
    Holds g prefixCarrier
  supportHolds rows owners = record
    { positivePaid = rows
    ; negativeUnpaid = negative
    ; ownersReleased = owners
    }
    where
    negative : (r : Row) → Guard.negative g r → rowSupport r → ⊥
    negative r q (j , ((_ , (_ , avoids)) , hit)) = avoids r q hit

  endpointNogood :
    (Holds g prefixCarrier → ⊥) →
    ((r : Row) → Guard.positive g r → rowSupport r) →
    ((o : Owner) → Guard.owners g o → ownerSupport o) →
    ⊥
  endpointNogood refuse rows owners = refuse (supportHolds rows owners)

