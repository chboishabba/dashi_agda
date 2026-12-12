module DASHI.Mathematics.Complexity.PNPWeightedSectorAdmissionExact where

-- Reuse the original signed interval owner. These channels are integers
-- after clearing the positive common denominator and scaling by 8 L.
-- No proposition here asserts uniform acquisition of an interval.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Data.Nat.Base using (_≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; +-mono-≤; _≤?_)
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

-- A whole-triad admission certificate. The premise is an acquired bound,
-- not a theorem that every source admits it under a polynomial clock.
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)

sum3 : Nat → Nat → Nat → Nat
sum3 a b c = (a + b) + c

step : ∀ a → a ≤ suc a
step zero = z≤n
step (suc a) = s≤s (step a)

notSucc : ∀ a → suc a ≤ a → ⊥
notSucc zero ()
notSucc (suc a) (s≤s p) = notSucc a p

notLe : ∀ a b → (a ≤ b → ⊥) → suc b ≤ a
notLe zero b f = ⊥-elim (f z≤n)
notLe (suc a) zero f = s≤s z≤n
notLe (suc a) (suc b) f = s≤s (notLe a b (λ p → f (s≤s p)))

aggregateChoice : ∀ a b c x y z →
  sum3 a b c ≤ sum3 x y z →
  (a ≤ x) ⊎ ((b ≤ y) ⊎ (c ≤ z))
aggregateChoice a b c x y z bound with a ≤? x
... | yes p = inj₁ p
... | no p with b ≤? y
...   | yes q = inj₂ (inj₁ q)
...   | no q with c ≤? z
...     | yes r = inj₂ (inj₂ r)
...     | no r = ⊥-elim (notSucc (sum3 x y z)
    (≤-trans
      (+-mono-≤
        (+-mono-≤ (notLe a x p)
          (≤-trans (step y) (notLe b y q)))
        (≤-trans (step z) (notLe c z r)))
      bound))

admitTriad : ∀ {p n q m r l : Nat}
  (A : SignedInterval p n) (B : SignedInterval q m)
  (C : SignedInterval r l) (slack : Nat) →
  sum3 (upper (negative-bound A)) (upper (negative-bound B))
       (upper (negative-bound C)) ≤
  sum3 (lower (positive-bound A) + slack)
       (lower (positive-bound B) + slack)
       (lower (positive-bound C) + slack) →
  (n ≤ p + slack) ⊎ ((m ≤ q + slack) ⊎ (l ≤ r + slack))
admitTriad A B C slack bound with aggregateChoice
  (upper (negative-bound A)) (upper (negative-bound B))
  (upper (negative-bound C))
  (lower (positive-bound A) + slack)
  (lower (positive-bound B) + slack)
  (lower (positive-bound C) + slack) bound
... | inj₁ p = inj₁ (admit A slack p)
... | inj₂ (inj₁ p) = inj₂ (inj₁ (admit B slack p))
... | inj₂ (inj₂ p) = inj₂ (inj₂ (admit C slack p))

-- Zero-hash guard: at most one retained singleton occurrence and at
-- least one unresolved integral collision occurrence. The latter has
-- weight -2 and label-zero multiplier 2. Even slack 1 cannot admit.
collisionDebtBlocks : ∀ {p q s : Nat} →
  p ≤ 1 → 1 ≤ q → s ≤ 1 →
  ((q + q) + (q + q)) ≤ ((p + p) + s) → ⊥
collisionDebtBlocks hp hq hs h =
  notSucc 3
    (≤-trans (+-mono-≤ (+-mono-≤ hq hq) (+-mono-≤ hq hq))
      (≤-trans h (+-mono-≤ (+-mono-≤ hp hp) hs)))
