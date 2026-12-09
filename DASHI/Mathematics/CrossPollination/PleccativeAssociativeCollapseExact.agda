{-# OPTIONS --safe #-}
module DASHI.Mathematics.CrossPollination.PleccativeAssociativeCollapseExact where

-- JMD/DASHI: universal obstruction for the selected three-ray
-- equal-magnitude cancellation rule. No order or decidable equality
-- on the target is needed. Source-written; kernel acceptance pending.
open import Agda.Builtin.Equality using (_≡_; refl)

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

module Target {A : Set}
  (zero : A) (_⊕_ : A → A → A)
  (assoc : ∀ a b c → (a ⊕ b) ⊕ c ≡ a ⊕ (b ⊕ c))
  (leftId : ∀ a → zero ⊕ a ≡ a)
  (rightId : ∀ a → a ⊕ zero ≡ a)
  where

  oppositeSame : ∀ a b c → a ⊕ b ≡ zero → b ⊕ c ≡ zero → a ≡ c
  oppositeSame a b c ab bc =
    trans (sym (rightId a))
      (trans (cong (λ t → a ⊕ t) (sym bc))
        (trans (sym (assoc a b c))
          (trans (cong (λ t → t ⊕ c) ab) (leftId c))))

  -- All ordered distinct-ray cancellations, as required by the
  -- commutative source operation; target need not be commutative.
  threeCollapse : ∀ a b c →
    a ⊕ b ≡ zero → b ⊕ c ≡ zero →
    a ⊕ c ≡ zero → c ⊕ b ≡ zero →
    (a ⊕ a) ≡ zero
  threeCollapse a b c ab bc ac cb =
    trans (cong (λ t → a ⊕ t) (oppositeSame a c b ac cb)) ab

  module Magnitudes {M : Set}
    (half : M → M) (pos neg third : M → A)
    (posNeg : ∀ r → pos r ⊕ neg r ≡ zero)
    (negThird : ∀ r → neg r ⊕ third r ≡ zero)
    (posThird : ∀ r → pos r ⊕ third r ≡ zero)
    (thirdNeg : ∀ r → third r ⊕ neg r ≡ zero)
    (posDouble : ∀ r → pos (half r) ⊕ pos (half r) ≡ pos r)
    where

    posZero : ∀ r → pos r ≡ zero
    posZero r = trans (sym (posDouble r))
      (threeCollapse (pos (half r)) (neg (half r)) (third (half r))
        (posNeg (half r)) (negThird (half r))
        (posThird (half r)) (thirdNeg (half r)))

    negZero : ∀ r → neg r ≡ zero
    negZero r =
      trans (sym (oppositeSame (pos r) (third r) (neg r)
        (posThird r) (thirdNeg r))) (posZero r)

    thirdZero : ∀ r → third r ≡ zero
    thirdZero r =
      trans (sym (oppositeSame (pos r) (neg r) (third r)
        (posNeg r) (negThird r))) (posZero r)
