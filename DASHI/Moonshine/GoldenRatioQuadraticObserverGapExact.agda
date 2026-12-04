module DASHI.Moonshine.GoldenRatioQuadraticObserverGapExact where

-- Classical Fibonacci/Cassini and quadratic frame theory.
-- DASHI contribution: the original signed FRACTRAN norm-one invariant
-- supplies the exact numerator of the six-line observer score gap.
-- Rational division, order/limit and physical action are separate consumers.
open import DASHI.Core.Prelude
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Moonshine.GoldenRatioBalancedFRACTRANNormOneInvariantExact as N

productSquare : (p q : Nat) →
  (p * q) * (p * q) ≡ (p * p) * (q * q)
productSquare = solve 2
  (λ p q → (p :* q) :* (p :* q) := (p :* p) :* (q :* q)) refl

expandNormProduct : (p q : Nat) →
  (p * q + q * q + 1) * (q * q) ≡
  (p * q) * (q * q) + (q * q) * (q * q) + q * q
expandNormProduct = solve 2
  (λ p q → ((p :* q) :+ (q :* q) :+ con 1) :* (q :* q)
    := ((p :* q) :* (q :* q)) :+ ((q :* q) :* (q :* q)) :+ (q :* q)) refl

normProduct : (p q : Nat) → N.NormOne p q →
  (p * q) * (p * q) ≡
  (p * q) * (q * q) + (q * q) * (q * q) + q * q
normProduct p q h =
  trans (productSquare p q)
    (trans (cong (λ x → x * (q * q)) h) (expandNormProduct p q))

expandGap : (a b : Nat) →
  (a + b + b + 1) * (a + b + b + 1) ≡
  a * a + 4 * (a * b + b * b + b) + 2 * a + 1
expandGap = solve 2
  (λ a b → (a :+ b :+ b :+ con 1) :* (a :+ b :+ b :+ con 1)
    := a :* a :+ con 4 :* (a :* b :+ b :* b :+ b) :+ con 2 :* a :+ con 1) refl

collectGap : (a : Nat) →
  a * a + 4 * (a * a) + 2 * a + 1 ≡ 5 * (a * a) + 2 * a + 1
collectGap = solve 1
  (λ a → a :* a :+ con 4 :* (a :* a) :+ con 2 :* a :+ con 1
    := con 5 :* (a :* a) :+ con 2 :* a :+ con 1) refl

gapCore : (a b : Nat) → a * a ≡ a * b + b * b + b →
  (a + b + b + 1) * (a + b + b + 1) ≡ 5 * (a * a) + 2 * a + 1
gapCore a b h =
  trans (expandGap a b)
    (trans (cong (λ x → a * a + 4 * x + 2 * a + 1) (sym h))
           (collectGap a))

reorderNormSum : (a b : Nat) → (a + b + 1) + b ≡ a + b + b + 1
reorderNormSum = solve 2
  (λ a b → (a :+ b :+ con 1) :+ b := a :+ b :+ b :+ con 1) refl

normSum : (p q : Nat) → N.NormOne p q →
  p * p + q * q ≡ p * q + q * q + q * q + 1
normSum p q h = trans (cong (λ x → x + q * q) h) (reorderNormSum (p * q) (q * q))

-- With S=p²+q², a=pq, S²=5a²+2a+1.
-- Thus the rational score 4a²/S² has gap 4(2a+1)/(5S²) from 4/5.
observerGapNumerator : (p q : Nat) → N.NormOne p q →
  (p * p + q * q) * (p * p + q * q) ≡
  5 * ((p * q) * (p * q)) + 2 * (p * q) + 1
observerGapNumerator p q h
  rewrite normSum p q h = gapCore (p * q) (q * q) (normProduct p q h)
