module DASHI.Algebra.Quantum.ShorGeneralCyclotomicDivisorIndexExact where

-- The literal Cut46 divisibility test and the actual predecessor table,
-- not a second enumeration or an assumed complete divisor list.
open import DASHI.Core.Prelude
open import Data.List.Base using (map)
open import Data.Maybe.Base using (just; nothing)
open import Relation.Nullary using (yes; no)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact

Multiple : Nat → Nat → Set
Multiple d n = Σ Nat (λ k → n ≡ k * d)

soundFuel : ∀ fuel d n → dividesFuel fuel (suc d) n ≡ true →
  Multiple (suc d) n
soundFuel fuel d zero eq = zero , refl
soundFuel zero d (suc n) ()
soundFuel (suc fuel) d (suc n) eq with suc d ≤? suc n
... | no _ = ⊥-elim (falseImpossible eq)
  where
    falseImpossible : false ≡ true → ⊥
    falseImpossible ()
... | yes le with soundFuel fuel d (suc n ∸ suc d) eq
...   | k , hk = suc k ,
  trans (sym (m∸n+n≡m le))
    (trans (cong (_+ suc d) hk) (+-comm (k * suc d) (suc d)))

completeFuel : ∀ k d fuel → k * suc d ≤ fuel →
  dividesFuel fuel (suc d) (k * suc d) ≡ true
completeFuel zero d fuel le = refl
completeFuel (suc k) d zero ()
completeFuel (suc k) d (suc fuel) (s≤s le)
  with suc d ≤? (suc k * suc d)
... | no neq = ⊥-elim (neq (m≤m+n (suc d) (k * suc d)))
... | yes _ rewrite m+n∸m≡n (suc d) (k * suc d) =
  completeFuel k d fuel (≤-trans (m≤n+m (k * suc d) d) le)

soundDivides : ∀ d n → divides (suc d) n ≡ true → Multiple (suc d) n
soundDivides d n = soundFuel (suc n) d n

completeDivides : ∀ d n → Multiple (suc d) n → divides (suc d) n ≡ true
completeDivides d n (k , refl) = completeFuel k d _ (n≤1+n _)

indices : Nat → List Nat
indices zero = []
indices (suc n) = suc n ∷ indices n

-- Exact list of previous orders if the original build succeeds.
-- No assertion here that every polynomial division succeeds.
tableIndices : ∀ n t → build n ≡ just t → map fst t ≡ indices n
tableIndices zero .[] refl = refl
tableIndices (suc n) t eq with build n in old
... | nothing = ⊥-elim (impossible eq)
  where
    impossible : nothing ≡ just t → ⊥
    impossible ()
... | just prev with removeProperDivisors (suc n) prev (xnMinusOne (suc n))
...   | nothing = ⊥-elim (impossible eq)
  where
    impossible : nothing ≡ just t → ⊥
    impossible ()
...   | just phi with eq
...     | refl = cong (suc n ∷_) (tableIndices n prev old)
