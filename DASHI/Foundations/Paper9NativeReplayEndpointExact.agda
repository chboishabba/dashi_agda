module DASHI.Foundations.Paper9NativeReplayEndpointExact where

-- Algebraic removal of redundant certificate work, retaining the
-- literal signed source, positive views, and deepest strict inequalities.
open import DASHI.Core.Prelude
import Data.Integer as I

module IntegerCut where
  open import Data.Integer.Solver using (module +-*-Solver)
  open +-*-Solver using (solve; _:+_; _:*_; _:=_)

  -- B=1 specialization of HypergeometricBSplitIntegerMergeExact.merge.
  -- Positive q gives the adjacent ordering from the sign of p*t'.
  adjacentCross : (p q t q′ t′ : I.ℤ) →
    (I._*_ (I._+_ (I._*_ t q′) (I._*_ p t′)) q) ≡
    I._+_ (I._*_ t (I._*_ q q′)) (I._*_ (I._*_ p t′) q)
  adjacentCross p q t q′ t′ =
    solve 5 (λ p q t r s →
      (t :* r :+ p :* s) :* q :=
      t :* (q :* r) :+ (p :* s) :* q) refl p q t q′ t′

module NaturalCut where
  open import Data.Nat.Solver using (module +-*-Solver)
  open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)

  successorSquare : ∀ r → suc r * suc r ≡ r * r + 2 * r + 1
  successorSquare r =
    solve 1 (λ r → (con 1 :+ r) :* (con 1 :+ r) :=
      r :* r :+ con 2 :* r :+ con 1) refl r

  -- Ordered series views tLow/qLow <= tHigh/qHigh, and root r<=r+1.
  -- This is exactly ln*ud <= un*ld after multiplying by 426880*s.
  cornerCross : (r s qLow qHigh tLow tHigh : Nat) →
    tLow * qHigh ≤ tHigh * qLow →
    (426880 * r * qHigh) * (s * tLow) ≤
    (426880 * suc r * qLow) * (s * tHigh)
  cornerCross r s qLow qHigh tLow tHigh ordered =
    subst (λ x → x ≤ (426880 * suc r * qLow) * (s * tHigh))
      (sym left) (subst ((426880 * s) * (r * (tLow * qHigh)) ≤_)
        (sym right) (*-mono-≤ ≤-refl (*-mono-≤ (n≤1+n r) ordered)))
    where
    left : (426880 * r * qHigh) * (s * tLow) ≡
      (426880 * s) * (r * (tLow * qHigh))
    left = solve 4 (λ r q s t →
      (con 426880 :* r :* q) :* (s :* t) :=
      (con 426880 :* s) :* (r :* (t :* q))) refl r qHigh s tLow

    right : (426880 * suc r * qLow) * (s * tHigh) ≡
      (426880 * s) * (suc r * (tHigh * qLow))
    right = solve 4 (λ r q s t →
      (con 426880 :* r :* q) :* (s :* t) :=
      (con 426880 :* s) :* (r :* (t :* q))) refl (suc r) qLow s tHigh

-- The existing BishopPiDecimalSourceCarryExact coarsening owner pays
-- the projection of the deepest bucket. Decoder and sign implementation
-- correspondence are still explicit refinement obligations.

-- Shared residual transport in additive balance form. No subtraction
-- syntax or division authority: the signed residuals are literal integers
-- and their balance equations can be transported by ring congruence.
module SharedResidual where
  open import Data.Integer.Solver using (module +-*-Solver)
  open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)

  parentBalance : (r h x b t : I.ℤ) →
    I._+_ (I._*_ (I._+_ r (I.+ 1)) h) (I._*_ (I._+_ x (I.+ 1)) (I._*_ b t)) ≡
    I._+_ (I._+_ (I._*_ r h) (I._*_ x (I._*_ b t))) (I._+_ h (I._*_ b t))
  parentBalance r h x b t =
    solve 5 (λ r h x b t →
      (r :+ con (I.+ 1)) :* h :+ (x :+ con (I.+ 1)) :* (b :* t) :=
      (r :* h :+ x :* (b :* t)) :+ (h :+ b :* t)) refl r h x b t

  adjacentBalance : (q x b t delta : I.ℤ) →
    I._*_ x (I._*_ b (I._+_ (I._*_ q t) delta)) ≡
    I._+_ (I._*_ q (I._*_ x (I._*_ b t))) (I._*_ x (I._*_ b delta))
  adjacentBalance q x b t delta =
    solve 5 (λ q x b t delta →
      x :* (b :* (q :* t :+ delta)) :=
      q :* (x :* (b :* t)) :+ x :* (b :* delta)) refl q x b t delta

  -- If E+xBT=rH, then qE+xB(qT+delta)=qrH+xBdelta.
  -- Consequently E'=qE-xBdelta is the unique adjacent lower residual.
  lowerTransport : (q e x b t delta r h : I.ℤ) →
    I._+_ e (I._*_ x (I._*_ b t)) ≡ I._*_ r h →
    I._+_ (I._*_ q e) (I._*_ x (I._*_ b (I._+_ (I._*_ q t) delta))) ≡
    I._+_ (I._*_ q (I._*_ r h)) (I._*_ x (I._*_ b delta))
  lowerTransport q e x b t delta r h eq =
    trans (solve 6 (λ q e x b t delta →
      q :* e :+ x :* (b :* (q :* t :+ delta)) :=
      q :* (e :+ x :* (b :* t)) :+ x :* (b :* delta)) refl q e x b t delta)
      (cong (λ z → I._+_ (I._*_ q z) (I._*_ x (I._*_ b delta))) eq)

  -- If U+(r+1)H=(x+1)BT, the adjacent upper residual is
  -- qU+(x+1)Bdelta. This balance retains its sign.
  upperTransport : (q u x b t delta r h : I.ℤ) →
    I._+_ u (I._*_ (I._+_ r (I.+ 1)) h) ≡ I._*_ (I._+_ x (I.+ 1)) (I._*_ b t) →
    I._+_ (I._+_ (I._*_ q u) (I._*_ (I._+_ x (I.+ 1)) (I._*_ b delta)))
      (I._*_ q (I._*_ (I._+_ r (I.+ 1)) h)) ≡
    I._*_ (I._+_ x (I.+ 1)) (I._*_ b (I._+_ (I._*_ q t) delta))
  upperTransport q u x b t delta r h eq =
    trans (solve 7 (λ q u x b delta r h →
      (q :* u :+ (x :+ con (I.+ 1)) :* (b :* delta)) :+
      q :* ((r :+ con (I.+ 1)) :* h) :=
      q :* (u :+ (r :+ con (I.+ 1)) :* h) :+
      (x :+ con (I.+ 1)) :* (b :* delta)) refl q u x b delta r h)
      (trans (cong (λ z → I._+_ (I._*_ q z) (I._*_ (I._+_ x (I.+ 1)) (I._*_ b delta))) eq)
        (sym (adjacentBalance q (I._+_ x (I.+ 1)) b t delta)))

-- Positive common dyadic scale and executable subtraction refinement
-- remain explicit obligations. No kernel execution claimed here.
