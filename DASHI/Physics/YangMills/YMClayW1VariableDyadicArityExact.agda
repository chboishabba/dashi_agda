module DASHI.Physics.YangMills.YMClayW1VariableDyadicArityExact where

-- Existing DASHI arities, moved verbatim to break the source/geometry cycle.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Data.Nat.Properties using (*-assoc; *-comm; *-distribˡ-+; +-suc; +-identityʳ)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; subst; trans)

import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayOriginalWilsonF19ConcreteWeightExact as Original

twiceDoubleSucc : ∀ n → suc (suc (2 * n)) ≡ 2 * suc n
twiceDoubleSucc n = cong suc (sym (+-suc n (n + 0)))

originalTwiceIsTwoMul : ∀ n → Original.twice n ≡ 2 * n
originalTwiceIsTwoMul zero = refl
originalTwiceIsTwoMul (suc n) =
  trans
    (cong (λ value → suc (suc value)) (originalTwiceIsTwoMul n))
    (twiceDoubleSucc n)

twoPlusFourteenIsSixteen : ∀ p → 2 * p + 14 * p ≡ 16 * p
twoPlusFourteenIsSixteen p =
  trans
    (cong₂ _+_ (*-comm 2 p) (*-comm 14 p))
    (trans
      (sym (*-distribˡ-+ p 2 14))
      (*-comm p 16))

originalTwicePlusFourteenIsSixteen :
  ∀ p → Original.twice p + 14 * p ≡ 16 * p
originalTwicePlusFourteenIsSixteen p =
  trans
    (cong (λ value → value + 14 * p) (originalTwiceIsTwoMul p))
    (twoPlusFourteenIsSixteen p)

fineSideDouble : ∀ m → suc (m + suc m) ≡ 2 * suc m
fineSideDouble m = cong (λ t → suc (m + suc t)) (sym (+-identityʳ m))

polynomialFineSide :
  ∀ m →
  ((suc (m + suc m) * suc (m + suc m)) *
   (suc (m + suc m) * suc (m + suc m))) * 4
    ≡
  (((2 * suc m) * (2 * suc m)) * ((2 * suc m) * (2 * suc m))) * 4
polynomialFineSide m =
  cong (λ side → ((side * side) * (side * side)) * 4) (fineSideDouble m)

multiplySquare : ∀ c x → (c * x) * (c * x) ≡ (c * c) * (x * x)
multiplySquare c x =
  trans
    (*-assoc c x (c * x))
    (trans
      (cong (λ t → c * t)
        (trans
          (sym (*-assoc x c x))
          (trans
            (cong (λ t → t * x) (*-comm x c))
            (*-assoc c x x))))
      (sym (*-assoc c c (x * x))))

twoMulSquare : ∀ a → (2 * a) * (2 * a) ≡ 4 * (a * a)
twoMulSquare = multiplySquare 2

fourSquareTimesFour : ∀ x → ((4 * x) * (4 * x)) * 4 ≡ 16 * (x * x * 4)
fourSquareTimesFour x =
  trans
    (cong (λ square → square * 4) (multiplySquare 4 x))
    (*-assoc 16 (x * x) 4)

sixteenBondCount :
  ∀ a →
  (((2 * a) * (2 * a)) * ((2 * a) * (2 * a))) * 4
    ≡ 16 * ((a * a) * (a * a) * 4)
sixteenBondCount a =
  trans
    (cong (λ square → (square * square) * 4) (twoMulSquare a))
    (fourSquareTimesFour (a * a))

pairCount : Nat → Nat
pairCount m = Codec.originalPositiveBondCount (suc m)

fineCount : Nat → Nat
fineCount m = Codec.originalPositiveBondCount (suc (m + suc m))

spectatorCount : Nat → Nat
spectatorCount m = 14 * pairCount m

pairCountFormula :
  ∀ m →
  pairCount m ≡ ((suc m * suc m) * (suc m * suc m)) * 4
pairCountFormula m =
  Codec.originalPositiveBondCountFormula (suc m)

fineCountFormula :
  ∀ m →
  fineCount m ≡ (((2 * suc m) * (2 * suc m)) * ((2 * suc m) * (2 * suc m))) * 4
fineCountFormula m =
  trans
    (Codec.originalPositiveBondCountFormula (suc (m + suc m)))
    (polynomialFineSide m)

fineCountIsSixteenPairCount :
  ∀ m → fineCount m ≡ 16 * pairCount m
fineCountIsSixteenPairCount m =
  trans
    (fineCountFormula m)
    (trans
      (sixteenBondCount (suc m))
      (cong (λ value → 16 * value) (sym (pairCountFormula m))))

codecLength :
  ∀ m → Original.twice (pairCount m) + spectatorCount m ≡ fineCount m
codecLength m =
  trans
    (originalTwicePlusFourteenIsSixteen (pairCount m))
    (sym (fineCountIsSixteenPairCount m))

substThenUnsubst :
  ∀ {A : Set} {n m : Nat}
    (eq : n ≡ m) (xs : Vec A m) →
  subst (Vec A) eq (subst (Vec A) (sym eq) xs) ≡ xs
substThenUnsubst refl xs = refl

unsubstThenSubst :
  ∀ {A : Set} {n m : Nat}
    (eq : n ≡ m) (xs : Vec A n) →
  subst (Vec A) (sym eq) (subst (Vec A) eq xs) ≡ xs
unsubstThenSubst refl xs = refl

