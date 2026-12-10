module DASHI.Arithmetic.GoldbachSignedCRTMomentDebtExact where

-- Classical Brun/Bonferroni inclusion-exclusion. DASHI signed residual
-- application, Johl Brown direction 2026-12-02. Actual local prime axis
-- owner reused; no fixed wheel implies primality.
open import DASHI.Core.Prelude
import DASHI.Arithmetic.CertifiedPrimePairModulusExact as Axis
open import Data.Nat.DivMod using (_%_)
open import Relation.Nullary using (yes; no)

-- Number of violated certified prime axes on a reflected candidate.
-- This does NOT count distinct composite endpoints; a doubly-dividing
-- axis counts once, including the N mod p = 0 collision.
violation : Axis.CertifiedPrimeAxis → Nat → Nat → Nat
violation ax N p with p % Axis.primeModulus ax ≟ 0 |
  (N ∸ p) % Axis.primeModulus ax ≟ 0
... | yes _ | _ = 1
... | no _ | yes _ = 1
... | no _ | no _ = 0

violations : List Axis.CertifiedPrimeAxis → Nat → Nat → Nat
violations [] N p = 0
violations (ax ∷ axs) N p = violation ax N p + violations axs N p

-- C(v,2), C(v,3), using Pascal without factorial/division.
pairs : Nat → Nat
pairs zero = 0
pairs (suc v) = pairs v + v

triples : Nat → Nat
triples zero = 0
triples (suc v) = triples v + pairs v

positive : Nat → Nat
positive v = suc (pairs v)

negative : Nat → Nat
negative v = v + triples v

survivor : Nat → Nat
survivor zero = 1
survivor (suc _) = 0

debt : Nat → Nat
debt zero = 0
debt (suc v) = triples v

swapOuter : (a b c : Nat) → (a + b) + c ≡ b + (c + a)
swapOuter a b c = trans (cong (_+ c) (+-comm a b))
  (trans (+-assoc b a c) (cong (b +_) (+-comm a c)))

-- Signed third-order lower count: positive + debt = negative + survivor.
-- The debt is exactly C(v-1,3) for each v>0. No subtraction saturation.
pointDebt : (v : Nat) →
  positive v + debt v ≡ negative v + survivor v
pointDebt zero = refl
pointDebt (suc v) = cong suc
  (trans (swapOuter (pairs v) v (triples v))
    (sym (+-identityʳ (v + (triples v + pairs v)))))

total : (Nat → Nat) → List Nat → Nat
total f [] = 0
total f (v ∷ vs) = f v + total f vs

shuffle : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
shuffle a b c d = trans (+-assoc a b (c + d))
  (trans (cong (a +_) (sym (+-assoc b c d)))
    (trans (cong (λ x → a + (x + d)) (+-comm b c))
      (trans (cong (a +_) (+-assoc c b d))
        (sym (+-assoc a c (b + d))))))

totalDebt : (vs : List Nat) →
  total positive vs + total debt vs ≡
  total negative vs + total survivor vs
totalDebt [] = refl
totalDebt (v ∷ vs) =
  trans (shuffle (positive v) (total positive vs) (debt v) (total debt vs))
    (trans (cong₂ _+_ (pointDebt v) (totalDebt vs))
      (sym (shuffle (negative v) (total negative vs) (survivor v) (total survivor vs))))

data Member (v : Nat) : List Nat → Set where
  here : ∀ {vs} → Member v (v ∷ vs)
  there : ∀ {w vs} → Member v vs → Member v (w ∷ vs)

zeroFromCount : (vs : List Nat) → 1 ≤ total survivor vs → Member zero vs
zeroFromCount [] ()
zeroFromCount (zero ∷ vs) h = here
zeroFromCount (suc v ∷ vs) h = there (zeroFromCount vs h)

lowerPositive : (vs : List Nat) →
  total negative vs < total positive vs → Member zero vs
lowerPositive vs lt = zeroFromCount vs (nonzero (total survivor vs) refl)
  where
  nonzero : (n : Nat) → total survivor vs ≡ n → 1 ≤ n
  nonzero (suc n) eq = s≤s z≤n
  nonzero zero eq = ⊥-elim (<⇒≱ lt
    (subst (total positive vs ≤_)
      (trans (totalDebt vs) (trans (cong (total negative vs +_) eq) (+-identityʳ (total negative vs))))
      (m≤m+n (total positive vs) (total debt vs))))
