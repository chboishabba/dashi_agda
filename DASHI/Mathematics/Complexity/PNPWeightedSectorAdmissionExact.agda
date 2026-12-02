module DASHI.Mathematics.Complexity.PNPWeightedSectorAdmissionExact where

-- Reuse the original signed interval owner. These channels are integers
-- after clearing the positive common denominator and scaling by 8 L.
-- No proposition here asserts uniform acquisition of an interval.
open import Agda.Builtin.Nat using (Nat; _+_)
open import Data.Nat.Base using (_≤_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; +-mono-≤)
open import DASHI.Mathematics.Complexity.PNPSelectiveSupportIntervalExact

-- Admit a signed observation against an absolute, scaled slack.
admit : ∀ {p n : Nat} (I : SignedInterval p n) (slack : Nat) →
  upper (negative-bound I) ≤ lower (positive-bound I) + slack →
  n ≤ p + slack
admit I slack bound =
  ≤-trans (upper-sound (negative-bound I))
    (≤-trans bound (+-mono-≤ (lower-sound (positive-bound I)) ≤-refl))

-- Retained and omitted original occurrence channels can be joined.
-- The omitted negative channel may be nonzero; it is not silently erased.
admitJoined : ∀ {p n q r : Nat}
  (retained : SignedInterval p n) (omitted : SignedInterval q r)
  (slack : Nat) →
  upper (negative-bound (mergeSigned retained omitted)) ≤
    lower (positive-bound (mergeSigned retained omitted)) + slack →
  n + r ≤ (p + q) + slack
admitJoined retained omitted slack =
  admit (mergeSigned retained omitted) slack
