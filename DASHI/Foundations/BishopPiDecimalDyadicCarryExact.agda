module DASHI.Foundations.BishopPiDecimalDyadicCarryExact where

-- Source-written, kernel pending. Generalize the existing Syracuse
-- doubleModuloPow2 proof to a retained arbitrary positive denominator,
-- and consume the literal Paper 9 dyadic endpoint. No new radix carrier.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_^_)
open import Data.Nat.DivMod using (m%n<n)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as C
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.BishopChudnovskyAdaptiveDyadicWindowExact as A

-- Denominator predecessor of 2*(d+1).
doubleDen : Nat → Nat
doubleDen d = d + 1 * suc d

doubleDecompose : ∀ a d →
  2 * a ≡ 2 * C.rem a d + C.quot a d * suc (doubleDen d)
doubleDecompose a d = trans (cong (2 *_) (C.decompose a d))
  (solve 3 (λ r q D →
    con 2 :* (r :+ q :* D) := con 2 :* r :+ q :* (con 2 :* D))
    refl (C.rem a d) (C.quot a d) (suc d))

doubleQuotient : ∀ a d → C.quot (2 * a) (doubleDen d) ≡ C.quot a d
doubleQuotient a d =
  trans (cong (λ x → C.quot x (doubleDen d)) (doubleDecompose a d))
    (C.readQuot (C.quot a d) (2 * C.rem a d) (doubleDen d)
      (NP.*-monoʳ-< 2 (m%n<n a (suc d))))

doubleRemainder : ∀ a d → C.rem (2 * a) (doubleDen d) ≡ 2 * C.rem a d
doubleRemainder a d =
  trans (cong (λ x → C.rem x (doubleDen d)) (doubleDecompose a d))
    (C.readRem (C.quot a d) (2 * C.rem a d) (doubleDen d)
      (NP.*-monoʳ-< 2 (m%n<n a (suc d))))

decimalIsTwoTimesFive : ∀ a → 10 * a ≡ 2 * (5 * a)
decimalIsTwoTimesFive = solve 1
  (λ x → con 10 :* x := con 2 :* (con 5 :* x)) refl

decimalQuotient : ∀ a d → C.quot (10 * a) (doubleDen d) ≡ C.quot (5 * a) d
decimalQuotient a d =
  trans (cong (λ x → C.quot x (doubleDen d)) (decimalIsTwoTimesFive a))
    (doubleQuotient (5 * a) d)

decimalRemainder : ∀ a d → C.rem (10 * a) (doubleDen d) ≡ 2 * C.rem (5 * a) d
decimalRemainder a d =
  trans (cong (λ x → C.rem x (doubleDen d)) (decimalIsTwoTimesFive a))
    (doubleRemainder (5 * a) d)

dyadicDen : Nat → Nat → Nat
dyadicDen zero d = d
dyadicDen (suc j) d = doubleDen (dyadicDen j d)

dyadicDenValue : ∀ j d → suc (dyadicDen j d) ≡ (2 ^ j) * suc d
dyadicDenValue zero d = sym (NP.*-identityˡ (suc d))
dyadicDenValue (suc j) d =
  trans (cong (2 *_) (dyadicDenValue j d))
    (sym (NP.*-assoc 2 (2 ^ j) (suc d)))

fiveScale : Nat → Nat → Nat
fiveScale zero a = a
fiveScale (suc j) a = fiveScale j (5 * a)

twoScale : Nat → Nat → Nat
twoScale zero a = a
twoScale (suc j) a = 2 * twoScale j a

fiveCommutes : ∀ j a → 5 * C.scaleNumerator a j ≡ C.scaleNumerator (5 * a) j
fiveCommutes zero a = refl
fiveCommutes (suc j) a =
  trans (solve 1 (λ x → con 5 :* (con 10 :* x) :=
    con 10 :* (con 5 :* x)) refl (C.scaleNumerator a j))
    (cong (10 *_) (fiveCommutes j a))

-- Peel all j powers of two, retaining the remaining k depth and the
-- independent arbitrary positive denominator. BOTH readouts are exact.
peelQuotient : ∀ j k a d →
  C.quot (C.scaleNumerator a j) (dyadicDen (j + k) d)
  ≡ C.quot (fiveScale j a) (dyadicDen k d)
peelQuotient zero k a d = refl
peelQuotient (suc j) k a d =
  trans (decimalQuotient (C.scaleNumerator a j) (dyadicDen (j + k) d))
    (trans (cong (λ x → C.quot x (dyadicDen (j + k) d)) (fiveCommutes j a))
      (peelQuotient j k (5 * a) d))

peelRemainder : ∀ j k a d →
  C.rem (C.scaleNumerator a j) (dyadicDen (j + k) d)
  ≡ twoScale j (C.rem (fiveScale j a) (dyadicDen k d))
peelRemainder zero k a d = refl
peelRemainder (suc j) k a d =
  trans (decimalRemainder (C.scaleNumerator a j) (dyadicDen (j + k) d))
    (cong (2 *_)
      (trans (cong (λ x → C.rem x (dyadicDen (j + k) d)) (fiveCommutes j a))
        (peelRemainder j k (5 * a) d)))

-- Actual raw Chudnovsky lower denominator is 2^b*num(high).
-- No assumption about the valuation of the reduced numerator.
sourceDyadicDepth : ∀ b sp hi → A.scale b ≡ suc sp →
  C.lowerDPred sp hi ≡ dyadicDen b (CH.PositiveSum.numeratorPred hi)
sourceDyadicDepth b sp hi se = NP.suc-injective
  (trans (C.lowerDIsActual sp hi)
    (trans (cong (λ x → x * CH.num hi) (sym se))
      (sym (dyadicDenValue b (CH.PositiveSum.numeratorPred hi)))))

receiptPeelQuotient : ∀ j k sp r x y →
  A.scale (j + k) ≡ suc sp →
  C.receiptPrefix sp r x y j ≡
  C.quot (fiveScale j (C.lowerA r (A.highBackend x y)))
    (dyadicDen k (CH.PositiveSum.numeratorPred (A.highBackend x y)))
receiptPeelQuotient j k sp r x y se =
  trans (cong (C.quot (C.scaleNumerator (C.lowerA r (A.highBackend x y)) j))
    (sourceDyadicDepth (j + k) sp (A.highBackend x y) se))
    (peelQuotient j k (C.lowerA r (A.highBackend x y))
      (CH.PositiveSum.numeratorPred (A.highBackend x y)))

receiptPeelRemainder : ∀ j k sp r x y →
  A.scale (j + k) ≡ suc sp →
  C.residual (C.lowerA r (A.highBackend x y))
    (C.lowerDPred sp (A.highBackend x y)) j ≡
  twoScale j (C.rem (fiveScale j (C.lowerA r (A.highBackend x y)))
    (dyadicDen k (CH.PositiveSum.numeratorPred (A.highBackend x y))))
receiptPeelRemainder j k sp r x y se =
  trans (cong (C.rem (C.scaleNumerator (C.lowerA r (A.highBackend x y)) j))
    (sourceDyadicDepth (j + k) sp (A.highBackend x y) se))
    (peelRemainder j k (C.lowerA r (A.highBackend x y))
      (CH.PositiveSum.numeratorPred (A.highBackend x y)))
