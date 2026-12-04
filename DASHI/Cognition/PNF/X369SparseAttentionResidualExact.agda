module DASHI.Cognition.PNF.X369SparseAttentionResidualExact where

-- DASHI extension of original Leech-LILA (Anatolii Kornienko).
-- SubQ SSA is a comparator, not a disclosed implementation.
-- Exact rational mass ledger; no assertion that exp or FP are rational.
open import DASHI.Core.Prelude using (Nat; _≡_; refl; cong; sym; trans; subst)
open import Data.Rational.Base using (ℚ; _+_; _*_; _-_; _≤_; 0ℚ; 1ℚ; nonNegative)
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:-_; _:=_)
import DASHI.Foundations.RecursiveRadixHypervoxel as H
import DASHI.Cognition.PNF.X369SelectiveDebtCutExact as Debt
import DASHI.Core.ConsumerIndexedResidualRefinementExact as Consumer

-- The native address is the source identity, not a new token carrier.
childReopens : ∀ {rank depth} (p : H.TernaryAddress rank depth)
  (c : H.AxisBlock rank) → H.coarsen (H.address-refine p c) ≡ p
childReopens = H.coarsenAfterRefine

-- A = exact retained mass; B = omitted mass; L <= A, B <= U.
-- Ratio comparison B/(A+B) <= U/(L+U) in cross-multiplied form.
-- Positive denominators are separate analytic/runtime obligations.
massRatioCross : ∀ a b l u → 0ℚ ≤ l → 0ℚ ≤ u →
  l ≤ a → b ≤ u → b * (l + u) ≤ u * (a + b)
massRatioCross a b l u hl hu hla hbu =
  subst (_≤ u * (a + b))
    (sym (solve 3 (λ b l u → b :* (l :+ u) := b :* l :+ b :* u) refl b l u))
    (subst ((b * l + b * u) ≤_)
      (sym (solve 3 (λ u a b → u :* (a :+ b) := a :* u :+ b :* u) refl u a b))
      (RP.+-mono-≤
        (RP.≤-trans
          (RP.*-monoʳ-≤-nonNeg l {{nonNegative hl}} hbu)
          (subst (λ t → t ≤ a * u) (RP.*-comm l u)
            (RP.*-monoʳ-≤-nonNeg u {{nonNegative hu}} hla)))
        RP.≤-refl))

-- Scalar component of the exact centred numerator identity.
-- N_R, N_O are unnormalised signed value moments.
centredNumerator : ∀ a b nr no →
  a * (nr + no) - nr * (a + b) ≡ a * no - b * nr
centredNumerator a b nr no =
  solve 4 (λ a b nr no →
    a :* (nr :+ no) :- nr :* (a :+ b) := a :* no :- b :* nr)
    refl a b nr no

-- Exact mixture residual when the supplied means satisfy normalization.
-- Applies coordinatewise; vector triangle and norm bound are separate.
mixtureResidual : ∀ a b dense kept omitted →
  (a + b) * dense ≡ a * kept + b * omitted →
  (a + b) * (dense - kept) ≡ b * (omitted - kept)
mixtureResidual a b dense kept omitted h =
  trans (solve 4 (λ a b dense kept →
    (a :+ b) :* (dense :- kept) :=
      (a :+ b) :* dense :- (a :+ b) :* kept)
    refl a b dense kept)
    (trans (cong (λ t → t - (a + b) * kept) h)
      (solve 4 (λ a b kept omitted →
        (a :* kept :+ b :* omitted) :- (a :+ b) :* kept :=
          b :* (omitted :- kept)) refl a b kept omitted))

-- Source owner remains Debt.Cut for per-occurrence payment; do not
-- identify the Nat accounting unit with an analytic mass bound.
-- Consumer.ConsumerSufficient is exact, not epsilon-equivalence.
-- Both imports mark the relevant separate authority boundaries.


-- Coordinatewise covariance of a normalized retained/omitted mixture.
-- a,b are mixed second moments; v,w and k,l the two first moments.
-- Substitution of score directional derivatives for k,l gives the
-- complete directional quotient rule, including shared parameters.
covarianceMix : ∀ d a b v w k l →
  (1ℚ - d) * a + d * b -
    (((1ℚ - d) * v + d * w) * ((1ℚ - d) * k + d * l))
  ≡ (1ℚ - d) * (a - v * k) + d * (b - w * l) +
    ((d * (1ℚ - d)) * ((v - w) * (k - l)))
covarianceMix d a b v w k l =
  solve 7 (λ d a b v w k l →
    ((con 1ℚ :- d) :* a :+ d :* b) :-
      (((con 1ℚ :- d) :* v :+ d :* w) :* ((con 1ℚ :- d) :* k :+ d :* l))
    := (con 1ℚ :- d) :* (a :- v :* k) :+ d :* (b :- w :* l) :+
      ((d :* (con 1ℚ :- d)) :* ((v :- w) :* (k :- l))))
    refl d a b v w k l

-- Reverse solve: the retained covariance plus the signed residual is
-- exactly the dense consumer, not merely an independent approximation.
covarianceResidualReopen : ∀ d cr co cross →
  cr + (d * (co - cr) + d * (1ℚ - d) * cross)
  ≡ (1ℚ - d) * cr + d * co + d * (1ℚ - d) * cross
covarianceResidualReopen d cr co cross =
  solve 4 (λ d cr co cross →
    cr :+ (d :* (co :- cr) :+ d :* (con 1ℚ :- d) :* cross) :=
    (con 1ℚ :- d) :* cr :+ d :* co :+ d :* (con 1ℚ :- d) :* cross)
    refl d cr co cross

-- Shared directional value moment plus score covariance: omission
-- is one signed residual, with no assumption of independent banks.
directionalResidualReopen : ∀ d vr vo cr co cross →
  (vr + cr) + (d * (vo - vr) + d * (co - cr) + d * (1ℚ - d) * cross)
  ≡ ((1ℚ - d) * vr + d * vo) +
    ((1ℚ - d) * cr + d * co + d * (1ℚ - d) * cross)
directionalResidualReopen d vr vo cr co cross =
  solve 6 (λ d vr vo cr co cross →
    (vr :+ cr) :+ (d :* (vo :- vr) :+ d :* (co :- cr) :+ d :* (con 1ℚ :- d) :* cross)
    := ((con 1ℚ :- d) :* vr :+ d :* vo) :+
       ((con 1ℚ :- d) :* cr :+ d :* co :+ d :* (con 1ℚ :- d) :* cross))
    refl d vr vo cr co cross
