module DASHI.Foundations.Paper9ProducerFactorizedEndpointExact where

-- Reuse the existing strict literal endpoint and adjacent transport
-- owners. The lower Euclidean division supplies its complement, not a
-- second expanded cross-product. Source-written; kernel not executed.
open import DASHI.Core.Prelude
import Data.Integer as I
import Data.Integer.Properties as IP
import DASHI.Foundations.Paper9NativeReplayEndpointExact as E

module PeeledGap where
  open import Data.Nat.Solver using (module +-*-Solver)
  open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)

  -- k is the retained positive dyadic factor. The two quotient
  -- remainder equations are exact, including the discarded low bits.
  gapExact : (x odd k rem lo gap n : Nat) →
    n ≡ (x * odd + rem) * k + lo →
    gap + lo + rem * k ≡ odd * k →
    gap + n ≡ suc x * (odd * k)
  gapExact x odd k rem lo gap n eq complement =
    trans (cong (gap +_) eq)
      (trans (solve 6 (λ x o k r l g →
        g :+ ((x :* o :+ r) :* k :+ l) :=
        x :* (o :* k) :+ (g :+ l :+ r :* k))
        refl x odd k rem lo gap)
        (trans (cong (λ z → x * (odd * k) + z) complement)
          (sym (solve 3 (λ x o k →
            (con 1 :+ x) :* (o :* k) :=
            x :* (o :* k) :+ o :* k) refl x odd k))))

module Transport where
  open import Data.Integer.Solver using (module +-*-Solver)
  open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
  open E.SharedResidual using (upperTransport; adjacentBalance)

  -- u = gap - H. The parent lower quotient complement supplies the
  -- upper residual without another multiplication of x by BT.
  parentFromGap : (g r h x b t u : I.ℤ) →
    g I.+ (r I.* h) ≡ (x I.+ I.+ 1) I.* (b I.* t) →
    u I.+ h ≡ g →
    u I.+ ((r I.+ I.+ 1) I.* h) ≡ (x I.+ I.+ 1) I.* (b I.* t)
  parentFromGap g r h x b t u gap complement =
    trans (solve 3 (λ u r h →
      u :+ (r :+ con (I.+ 1)) :* h :=
      (u :+ h) :+ r :* h) refl u r h)
      (trans (cong (λ z → z I.+ (r I.* h)) complement) gap)

  -- Parent high-series orientation: existing exact affine transport.
  parentHigh : (q g r h x b t delta u : I.ℤ) →
    g I.+ (r I.* h) ≡ (x I.+ I.+ 1) I.* (b I.* t) →
    u I.+ h ≡ g →
    ((q I.* u) I.+ ((x I.+ I.+ 1) I.* (b I.* delta))) I.+
      (q I.* ((r I.+ I.+ 1) I.* h)) ≡
      (x I.+ I.+ 1) I.* (b I.* ((q I.* t) I.+ delta))
  parentHigh q g r h x b t delta u gap complement =
    upperTransport q u x b t delta r h
      (parentFromGap g r h x b t u gap complement)

  -- Adjacent high-series orientation: the returned residual v is q
  -- times the parent's upper residual; retain the common additive
  -- transport explicitly until cancellation by the integer ring.
  adjacentHighBalance : (q g r h y b t delta v : I.ℤ) →
    g I.+ (q I.* (r I.* h)) ≡ y I.* (b I.* ((q I.* t) I.+ delta)) →
    ((v I.+ (q I.* h)) I.+ (y I.* (b I.* delta))) ≡ g →
    (v I.+ (q I.* ((r I.+ I.+ 1) I.* h))) I.+ (y I.* (b I.* delta)) ≡
    (q I.* (y I.* (b I.* t))) I.+ (y I.* (b I.* delta))
  adjacentHighBalance q g r h y b t delta v gap residual =
    trans (solve 7 (λ q r h y b delta v →
      (v :+ q :* ((r :+ con (I.+ 1)) :* h)) :+ y :* (b :* delta) :=
      ((v :+ q :* h) :+ y :* (b :* delta)) :+ q :* (r :* h))
      refl q r h y b delta v)
      (trans (cong (λ z → z I.+ (q I.* (r I.* h))) residual)
        (trans gap (adjacentBalance q y b t delta)))

  adjacentHigh : (q g r h y b t delta v : I.ℤ) →
    g I.+ (q I.* (r I.* h)) ≡ y I.* (b I.* ((q I.* t) I.+ delta)) →
    ((v I.+ (q I.* h)) I.+ (y I.* (b I.* delta))) ≡ g →
    v I.+ (q I.* ((r I.+ I.+ 1) I.* h)) ≡ q I.* (y I.* (b I.* t))
  adjacentHigh q g r h y b t delta v gap residual =
    IP.+-cancelʳ-≡ _ _ _ (adjacentHighBalance q g r h y b t delta v gap residual)

-- Remaining refinement: the concrete GMP quotient/low-bit extraction
-- and signed residual readout must instantiate the exact balance
-- equations, positive common-scale order transport, and original
-- source bucket theorem. No kernel or physical execution claim.
