module DASHI.Arithmetic.GoldbachAdaptiveSignedDebtExact where

-- Reuse Goldbach signed third-order owner and PNP selective support idea.
-- A selected axis may remove only actual nonzero violation occurrences.
open import DASHI.Core.Prelude
import DASHI.Arithmetic.GoldbachSignedCRTMomentDebtExact as D

data Refine : List Nat → List Nat → Set where
  end : Refine [] []
  keep : ∀ {v xs ys} → Refine xs ys → Refine (v ∷ xs) (v ∷ ys)
  remove : ∀ {v xs ys} → Refine xs ys → Refine (suc v ∷ xs) ys

gain : ∀ {xs ys} → Refine xs ys → Nat
gain end = 0
gain (keep r) = gain r
gain (remove {v} r) = D.debt (suc v) + gain r

survivorsPreserved : ∀ {xs ys} (r : Refine xs ys) →
  D.total D.survivor xs ≡ D.total D.survivor ys
survivorsPreserved end = refl
survivorsPreserved (keep {v} r) = cong (D.survivor v +_) (survivorsPreserved r)
survivorsPreserved (remove r) = survivorsPreserved r

debtPaid : ∀ {xs ys} (r : Refine xs ys) →
  D.total D.debt xs ≡ D.total D.debt ys + gain r
debtPaid end = refl
debtPaid (keep {v} {xs} {ys} r) =
  trans (cong (D.debt v +_) (debtPaid r))
    (sym (+-assoc (D.debt v) (D.total D.debt ys) (gain r)))
debtPaid (remove {v} {xs} {ys} r) =
  trans (cong (D.debt (suc v) +_) (debtPaid r))
    (trans (sym (+-assoc (D.debt (suc v)) (D.total D.debt ys) (gain r)))
      (trans (cong (_+ gain r) (+-comm (D.debt (suc v)) (D.total D.debt ys)))
        (+-assoc (D.total D.debt ys) (D.debt (suc v)) (gain r))))

-- The proof speaks about retained original occurrences, not arbitrary
-- lists having the same length or counts. Every refinement is replayable.
debtNonincreasing : ∀ {xs ys} (r : Refine xs ys) →
  D.total D.debt ys ≤ D.total D.debt xs
debtNonincreasing {xs} {ys} r =
  subst (D.total D.debt ys ≤_) (sym (debtPaid r))
    (m≤m+n (D.total D.debt ys) (gain r))
