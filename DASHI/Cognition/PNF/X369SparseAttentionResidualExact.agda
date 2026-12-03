module DASHI.Cognition.PNF.X369SparseAttentionResidualExact where

-- DASHI extension of original Leech-LILA (Anatolii Kornienko).
-- SubQ SSA is a comparator, not a disclosed implementation.
-- Exact rational mass ledger; no assertion that exp or FP are rational.
open import DASHI.Core.Prelude using (Nat; _≡_; refl; cong; sym; trans; subst)
open import Data.Rational.Base using (ℚ; _+_; _*_; _-_; _≤_; 0ℚ; nonNegative)
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:-_; _:=_)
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
