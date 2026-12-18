module DASHI.Foundations.BishopPiRealOrderSquareResidualExact where

-- Exact integer chart at an original reciprocal corner.
-- Algebraic identities only; floor admission, source convergence and
-- asymptotic cancellation remain distinct proof obligations.
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:-_; con; _:=_)

residual : ℤ → ℤ → ℤ → ℤ
residual a b x = a - b * (x * x)

step : ∀ a b x d →
  residual ((+ 100) * a) b ((+ 10) * x + d) ≡
  (+ 100) * residual a b x - b * ((+ 20) * x * d + d * d)
step a b x d = solve 4
  (λ a b x d → con (+ 100) :* a :- b :* ((con (+ 10) :* x :+ d) :* (con (+ 10) :* x :+ d))
    := con (+ 100) :* (a :- b :* (x :* x)) :- b :* (con (+ 20) :* x :* d :+ d :* d))
  refl a b x d

threshold : ∀ a b x w k →
  residual ((k * k) * a) b (k * x + w) ≡
  (k * k) * residual a b x - b * ((+ 2) * x * k * w + w * w)
threshold a b x w k = solve 5
  (λ a b x w k → (k :* k) :* a :- b :* ((k :* x :+ w) :* (k :* x :+ w))
    := (k :* k) :* (a :- b :* (x :* x)) :- b :* (con (+ 2) :* x :* k :* w :+ w :* w))
  refl a b x w k

-- For two adjacent series corners Q/T and Q'/T', share the literal
-- square scale F=10005*(426880*10^j)^2. Retain both source indices.
cross : ∀ f q t u v x y →
  residual (f * (u * u)) (v * v) y * (t * t) -
    residual (f * (q * q)) (t * t) x * (v * v)
  ≡ f * ((u * t - q * v) * (u * t + q * v)) +
    ((t * t) * (v * v)) * (x * x - y * y)
cross f q t u v x y = solve 7
  (λ f q t u v x y →
    (f :* (u :* u) :- (v :* v) :* (y :* y)) :* (t :* t)
      :- (f :* (q :* q) :- (t :* t) :* (x :* x)) :* (v :* v)
    := f :* ((u :* t :- q :* v) :* (u :* t :+ q :* v)) :+
      ((t :* t) :* (v :* v)) :* (x :* x :- y :* y))
  refl f q t u v x y
