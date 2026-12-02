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
