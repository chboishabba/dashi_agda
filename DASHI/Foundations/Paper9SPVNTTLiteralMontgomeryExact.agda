module DASHI.Foundations.Paper9SPVNTTLiteralMontgomeryExact where

-- Literal scalar u32 word computation, with Euclidean semantics for
-- umulExtended/uaddCarry and the wrap of lo*negativeInverse.
-- Not a SPIR-V compiler or memory model theorem.
open import DASHI.Core.Prelude
open import Data.Nat.DivMod using (_%_; m%n<n)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (from-yes)
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as E
import DASHI.Foundations.Paper9SPVNTTWordWeldExact as W

R : Nat
R = 4294967296

r : Nat
r = 4294967295

lo hi : Nat → Nat
lo x = E.rem x r
hi x = E.quot x r

qword : Nat → Nat → Nat
qword ni xy = lo (lo xy * ni)

highSum : Nat → Nat → Nat → Nat
highSum p ni xy = hi xy + hi (qword ni xy * p) + hi (lo xy + lo (qword ni xy * p))

reduce : Nat → Nat → Nat
reduce p t with t <? p
... | yes _ = t
... | no _ = t ∸ p

reductionCut : ∀ p t → Σ Nat (λ k → t ≡ reduce p t + k * p)
reductionCut p t with t <? p
... | yes _ = zero , sym (+-identityʳ t)
... | no bad = 1 , trans (sym (m+[n∸m]≡n (≮⇒≥ bad)))
  (trans (+-comm p (t ∸ p)) (cong ((t ∸ p) +_) (sym (*-identityˡ p))))

reduceBound : ∀ p t → t < 2 * p → reduce p t < p
reduceBound p t bound with t <? p
... | yes lt = lt
... | no bad =
  +-cancelˡ-< p (t ∸ p) p
    (subst₂Less (sym (m+[n∸m]≡n (≮⇒≥ bad))) (cong (p +_) (*-identityˡ p)) bound)
  where
  subst₂Less : ∀ {a b c d} → a ≡ b → c ≡ d → a < c → b < d
  subst₂Less refl refl h = h

module Lane (pPred ni k : Nat)
  (inverseWord : ni * suc pPred + 1 ≡ k * R)
  (range : 2 * suc pPred ≤ R) where

  p = suc pPred

  lowZero : ∀ xy → lo (lo xy + lo (qword ni xy * p)) ≡ zero
  lowZero xy =
    W.montgomeryLowZero r p ni (lo xy) (qword ni xy) (lo (qword ni xy * p))
      (hi (lo xy * ni)) (hi (qword ni xy * p)) k inverseWord
      (E.decompose (lo xy * ni) r) (E.decompose (qword ni xy * p) r)

  exactLift : ∀ xy → xy + qword ni xy * p ≡ R * highSum p ni xy
  exactLift xy =
    W.montgomeryLift R xy (qword ni xy * p) (lo xy) (hi xy)
      (lo (qword ni xy * p)) (hi (qword ni xy * p))
      (hi (lo xy + lo (qword ni xy * p)))
      (trans (E.decompose xy r) (cong (lo xy +_) (*-comm (hi xy) R)))
      (W.extendedProduct r (qword ni xy) p)
      (W.montgomeryCarry r p ni (lo xy) (qword ni xy) (lo (qword ni xy * p))
        (hi (lo xy * ni)) (hi (qword ni xy * p)) k inverseWord
        (E.decompose (lo xy * ni) r) (E.decompose (qword ni xy * p) r))

  highBound : ∀ a b → a < p → b < p → highSum p ni (a * b) < 2 * p
  highBound a b ab bb =
    W.upperBound r p (a * b) (qword ni (a * b) * p) (highSum p ni (a * b))
      (W.productBound r p a b ab (≤-trans (<⇒≤ bb)
        (≤-trans (m≤m+n p p) (subst (_≤ R) (cong (p +_) (*-identityˡ p)) range))))
      (subst (qword ni (a * b) * p <_) (*-comm p R)
        (subst (λ v → v < p * R) (*-comm p (qword ni (a * b)))
          (*-monoʳ-< p (m%n<n (lo (a * b) * ni) R))))
      (exactLift (a * b))

  mont : Nat → Nat → Nat
  mont a b = reduce p (highSum p ni (a * b))

  fits : ∀ a b → a < p → b < p → highSum p ni (a * b) < R
  fits a b ab bb = W.upperFits r p _ (highBound a b ab bb) range

  canonical : ∀ a b → a < p → b < p → mont a b < p
  canonical a b ab bb = reduceBound p _ (highBound a b ab bb)

  residue : ∀ a b → (a * b) % p ≡ (R * mont a b) % p
  residue a b with reductionCut p (highSum p ni (a * b))
  ... | c , cut =
    W.montgomeryResidue pPred R (a * b) (qword ni (a * b))
      (highSum p ni (a * b)) (mont a b) c (exactLift (a * b)) cut

module Lane0 = Lane 998244352 998244351 232013824 refl (from-yes (2 * 998244353 ≤? R))

module Lane1 = Lane 1004535808 1004535807 234947584 refl (from-yes (2 * 1004535809 ≤? R))

-- General DASHI Fourier lanes: same literal Montgomery word theorem.
-- No additional primality premise is needed for canonical word reduction.
module Lane1811939329 = Lane 1811939328 1811939327 764411904 refl (from-yes (2 * 1811939329 ≤? R))
module Lane2013265921 = Lane 2013265920 2013265919 943718400 refl (from-yes (2 * 2013265921 ≤? R))
module Lane483729409 = Lane 483729408 3637846015 409719791 refl (from-yes (2 * 483729409 ≤? R))
module Lane1088391169 = Lane 1088391168 144672767 36661644 refl (from-yes (2 * 1088391169 ≤? R))
