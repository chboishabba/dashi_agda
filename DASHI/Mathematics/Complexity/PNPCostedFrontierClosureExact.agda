module DASHI.Mathematics.Complexity.PNPCostedFrontierClosureExact where

-- The original source consumer is fixed. A frontier retains all OR
-- alternatives until there is a verified witness or a paid discard.
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Data.Empty using (⊥)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product using (Σ; _,_; _×_)
open import Data.Nat.Base using (_≤_)
open import Data.Nat.Properties using (≤-trans; +-mono-≤; ≤-refl)

Live : ∀ {R : Set} → (R → Set) → List R → Set
Live good [] = ⊥
Live good (r ∷ rs) = good r ⊎ Live good rs

_++_ : ∀ {R : Set} → List R → List R → List R
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

appendLive : ∀ {R : Set} (good : R → Set) (xs ys : List R) →
  Live good xs ⊎ Live good ys → Live good (xs ++ ys)
appendLive good [] ys (inj₁ ())
appendLive good [] ys (inj₂ hy) = hy
appendLive good (x ∷ xs) ys (inj₁ (inj₁ hx)) = inj₁ hx
appendLive good (x ∷ xs) ys (inj₁ (inj₂ hs)) =
  inj₂ (appendLive good xs ys (inj₁ hs))
appendLive good (x ∷ xs) ys (inj₂ hy) =
  inj₂ (appendLive good xs ys (inj₂ hy))

splitLive : ∀ {R : Set} (good : R → Set) (xs ys : List R) →
  Live good (xs ++ ys) → Live good xs ⊎ Live good ys
splitLive good [] ys h = inj₂ h
splitLive good (x ∷ xs) ys (inj₁ hx) = inj₁ (inj₁ hx)
splitLive good (x ∷ xs) ys (inj₂ hs) with splitLive good xs ys hs
... | inj₁ h = inj₁ (inj₂ h)
... | inj₂ h = inj₂ h

replaceForward : ∀ {R : Set} (good : R → Set) (r : R)
  (children rest : List R) → (good r → Live good children) →
  Live good (r ∷ rest) → Live good (children ++ rest)
replaceForward good r children rest preserve (inj₁ h) =
  appendLive good children rest (inj₁ (preserve h))
replaceForward good r children rest preserve (inj₂ h) =
  appendLive good children rest (inj₂ h)

replaceReverse : ∀ {R : Set} (good : R → Set) (r : R)
  (children rest : List R) → (Live good children → good r) →
  Live good (children ++ rest) → Live good (r ∷ rest)
replaceReverse good r children rest preserve h with splitLive good children rest h
... | inj₁ hc = inj₁ (preserve hc)
... | inj₂ hr = inj₂ hr

-- Exact paid trace: sum of actual local costs plus the residual
-- budget is bounded by the original budget.
data Paid {R : Set} (pot : R → Nat) : R → Nat → R → Set where
  done : ∀ {r} → Paid pot r 0 r
  next : ∀ {r s t c d} → c + pot s ≤ pot r →
    Paid pot s d t → Paid pot r (c + d) t

open import Data.Nat.Properties using (+-assoc)

paidBudget : ∀ {R : Set} (pot : R → Nat) {r t c} →
  Paid pot r c t → c + pot t ≤ pot r
paidBudget pot done = ≤-refl
paidBudget pot (next {c = c} {d = d} hs rest)
  rewrite +-assoc c d _ =
  ≤-trans (+-mono-≤ ≤-refl (paidBudget pot rest)) hs
