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
open import Relation.Binary.PropositionalEquality using (subst; sym)

paidBudget : ∀ {R : Set} (pot : R → Nat) {r t c} →
  Paid pot r c t → c + pot t ≤ pot r
paidBudget pot done = ≤-refl
paidBudget pot (next {s = s} {t = t} {c = c} {d = d} hs rest) =
  let ih = +-mono-≤ (≤-refl {x = c}) (paidBudget pot rest) in
  ≤-trans (subst (λ x → x ≤ c + pot s) (sym (+-assoc c d (pot t))) ih) hs


------------------------------------------------------------------------
-- Existing Paid receiver specialized to a decreasing original debt:
-- for X3C, debt = number of missing triples. Row identity need not be
-- monotone, only rank. The producer still owes every local cost bound,
-- including failed acquisition and verification.
-- Lean companion: PNPCostedFrontierClosure.rankedPaidComplete.
------------------------------------------------------------------------
open import Agda.Builtin.Nat using (zero; suc; _*_)
open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Nat.Properties using (m≤m+n; +-identityʳ)
open import Relation.Binary.PropositionalEquality using (sym)

rankBudget : Nat → Nat → Nat
rankBudget B zero = B
rankBudget B (suc d) = B + rankBudget B d

rankBudgetExact : ∀ B d → rankBudget B d ≡ suc d * B
rankBudgetExact B zero = sym (+-identityʳ B)
rankBudgetExact B (suc d) rewrite rankBudgetExact B d = refl

rankBudgetMono : ∀ B {m n} → m ≤ n → rankBudget B m ≤ rankBudget B n
rankBudgetMono B {zero} {zero} z≤n = ≤-refl
rankBudgetMono B {zero} {suc n} z≤n = m≤m+n B (rankBudget B n)
rankBudgetMono B (s≤s h) = +-mono-≤ ≤-refl (rankBudgetMono B h)

rankStepPaid : ∀ {R : Set} (B : Nat) (debt : R → Nat)
  {r s : R} {c : Nat} → c ≤ B → suc (debt s) ≤ debt r →
  c + rankBudget B (debt s) ≤ rankBudget B (debt r)
rankStepPaid B debt hc drop =
  ≤-trans (+-mono-≤ hc ≤-refl) (rankBudgetMono B drop)

rankedNext : ∀ {R : Set} (B : Nat) (debt : R → Nat)
  {r s t : R} {c d : Nat} → c ≤ B → suc (debt s) ≤ debt r →
  Paid (λ x → rankBudget B (debt x)) s d t →
  Paid (λ x → rankBudget B (debt x)) r (c + d) t
rankedNext B debt hc drop rest = next (rankStepPaid B debt hc drop) rest
