module DASHI.Biology.BidirectionalEmbodiedConsumerExact where

open import DASHI.Core.Prelude

-- Classical commuting quotient. Independent CNS/LILA sections and
-- actual common consumers must be inhabited, not inferred from a
-- Procrustes fit. No equality of full states or universality asserted.
module Common (C L Z U O : Set)
  (c : C → Z) (l : L → Z)
  (cStep : C → U → C) (lStep : L → U → L)
  (zStep : Z → U → Z)
  (cRead : C → O) (lRead : L → O) (read : Z → O)
  (cCommute : ∀ x u → c (cStep x u) ≡ zStep (c x) u)
  (lCommute : ∀ x u → l (lStep x u) ≡ zStep (l x) u)
  (cFactors : ∀ x → cRead x ≡ read (c x))
  (lFactors : ∀ x → lRead x ≡ read (l x)) where

  stepSame : ∀ x y u → c x ≡ l y →
    c (cStep x u) ≡ l (lStep y u)
  stepSame x y u same =
    trans (cCommute x u)
      (trans (cong (λ z → zStep z u) same) (sym (lCommute y u)))

  readSame : ∀ x y → c x ≡ l y → cRead x ≡ lRead y
  readSame x y same =
    trans (cFactors x) (trans (cong read same) (sym (lFactors y)))

  cTrace : C → List U → List O
  cTrace x [] = cRead x ∷ []
  cTrace x (u ∷ us) = cRead x ∷ cTrace (cStep x u) us

  lTrace : L → List U → List O
  lTrace y [] = lRead y ∷ []
  lTrace y (u ∷ us) = lRead y ∷ lTrace (lStep y u) us

  sharedTrace : ∀ x y us → c x ≡ l y → cTrace x us ≡ lTrace y us
  sharedTrace x y [] same rewrite readSame x y same = refl
  sharedTrace x y (u ∷ us) same rewrite readSame x y same |
    sharedTrace (cStep x u) (lStep y u) us (stepSame x y u same) = refl

  -- Both directions can seed the common carrier if the respective
  -- recipient has a section. This is NOT the inverse of a full state.
  module Transport (liftC : Z → C) (liftL : Z → L)
    (sectionC : ∀ z → c (liftC z) ≡ z)
    (sectionL : ∀ z → l (liftL z) ≡ z) where

    cToL : ∀ x us → cTrace x us ≡ lTrace (liftL (c x)) us
    cToL x us = sharedTrace x (liftL (c x)) us (sym (sectionL (c x)))

    lToC : ∀ y us → cTrace (liftC (l y)) us ≡ lTrace y us
    lToC y us = sharedTrace (liftC (l y)) y us (sectionC (l y))

-- The source theorem owner X369PlatonicTeacherCarrierExact in #1550
-- already supplies section triangle, collision refutation and coverage.
-- The present cross-recipient lemma specializes common future transport
-- without depending on an unmerged PR. Actual commuting/section/read
-- assumptions are outstanding; no formal proof of learning or biology.
