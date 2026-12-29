module DASHI.ComputerScience.HyperfabricCryptidsArithmeticExact where

-- DASHI integration, Johl Brown direction 2026-12-02.
-- Classical primality search and offset-radix arithmetic; upstream
-- Cryptids and Shunia attribution retained in vendor/cryptids/NOTICE.md.
open import DASHI.Core.Prelude
open import Relation.Nullary using (yes; no)
import Data.Nat.Primality as P
import DASHI.ComputerScience.HyperfabricCryptidsMachineWeldExact as W
import DASHI.ComputerScience.HyperfabricPrimeMultiplicityExact as V

Bounded : (Nat → Set) → Nat → Set
Bounded R k = Σ Nat (λ p → (p ≤ k) × R p)

splitBound : ∀ {p k} → p ≤ suc k → (p ≤ k) ⊎ (p ≡ suc k)
splitBound {zero} h = inj₁ z≤n
splitBound {suc zero} {zero} (s≤s z≤n) = inj₂ refl
splitBound {suc (suc p)} {zero} (s≤s ())
splitBound {suc p} {suc k} (s≤s h) with splitBound h
... | inj₁ le = inj₁ (s≤s le)
... | inj₂ eq = inj₂ (cong suc eq)

searchBound : (R : Nat → Set) →
  ((p : Nat) → R p ⊎ (R p → ⊥)) →
  (k : Nat) → Bounded R k ⊎ (Bounded R k → ⊥)
searchBound R test zero with test zero
... | inj₁ hit = inj₁ (zero , z≤n , hit)
... | inj₂ miss = inj₂ λ { (zero , z≤n , hit) → miss hit }
searchBound R test (suc k) with searchBound R test k
... | inj₁ (p , le , hit) = inj₁ (p , ≤-trans le (n≤1+n k) , hit)
... | inj₂ prior with test (suc k)
...   | inj₁ hit = inj₁ (suc k , ≤-refl , hit)
...   | inj₂ miss = inj₂ reject
  where
  reject : Bounded R (suc k) → ⊥
  reject (p , le , hit) with splitBound le
  ... | inj₁ old = prior (p , old , hit)
  ... | inj₂ eq = miss (subst R eq hit)

ReflectPair : Nat → Nat → Set
ReflectPair N p = P.Prime p × P.Prime (N ∸ p)

testPair : (N p : Nat) → ReflectPair N p ⊎ (ReflectPair N p → ⊥)
testPair N p with P.prime? p | P.prime? (N ∸ p)
... | yes a | yes b = inj₁ (a , b)
... | no a | _ = inj₂ λ pair → a (proj₁ pair)
... | yes a | no b = inj₂ λ pair → b (proj₂ pair)

Pair : Nat → Set
Pair N = Σ Nat (λ p → Σ Nat (λ q → P.Prime p × P.Prime q × (p + q ≡ N)))

reflectForward : (N : Nat) → Bounded (ReflectPair N) N → Pair N
reflectForward N (p , le , a , b) =
  p , N ∸ p , a , b , m+[n∸m]≡n le

reflectBackward : (N : Nat) → Pair N → Bounded (ReflectPair N) N
reflectBackward N (p , q , a , b , eq) =
  p , subst (p ≤_) eq (m≤m+n p q) , a ,
  subst P.Prime (trans (sym (m+n∸m≡n p q)) (cong (λ n → n ∸ p) eq)) b

decidePair : (N : Nat) → Pair N ⊎ (Pair N → ⊥)
decidePair N with searchBound (ReflectPair N) (testPair N) N
... | inj₁ hit = inj₁ (reflectForward N hit)
... | inj₂ miss = inj₂ λ pair → miss (reflectBackward N pair)

swapPair : ∀ {N} → Pair N → Pair N
swapPair (p , q , a , b , eq) = q , p , b , a , trans (+-comm q p) eq

GoldbachStage : Nat → Set
GoldbachStage w = Pair (2 * w + 4)

decideGoldbachStage : (w : Nat) → GoldbachStage w ⊎ (GoldbachStage w → ⊥)
decideGoldbachStage w = decidePair (2 * w + 4)

goldbachAttachment :
  (W.Goldbach.SourceHalts → Σ Nat (λ n → GoldbachStage n → ⊥)) →
  ((n : Nat) → (GoldbachStage n → ⊥) → W.Goldbach.SourceHalts) →
  W.Goldbach.StageAttachment GoldbachStage
goldbachAttachment toBad fromBad = record
  { decideStage = decideGoldbachStage ; haltToBad = toBad ; badToHalt = fromBad }

valuation : Nat → List Nat → Nat
valuation = V.count

offsetCap : Nat → Nat → Nat
offsetCap b zero = zero
offsetCap b (suc k) = b * suc (offsetCap b k)

radixPower : Nat → Nat → Nat
radixPower b zero = 1
radixPower b (suc k) = b * radixPower b k

width : Nat → Nat
width q = suc q * radixPower 2 q

-- Domain n>=2, A>0; exact comparison form. Equivalence to upstream
-- offsetDigits is mathematically derived in roadmap, kernel pending.
RHThreshold : Nat → Nat → Nat → Set
RHThreshold n q A =
  (width q ≤ n ∸ 1) ×
  ((n ∸ 1) * A < radixPower n (suc ((n ∸ 1) ∸ width q)))

decideRHThreshold : (n q A : Nat) →
  RHThreshold n q A ⊎ (RHThreshold n q A → ⊥)
decideRHThreshold n q A with width q ≤? (n ∸ 1) |
  ((n ∸ 1) * A) <? radixPower n (suc ((n ∸ 1) ∸ width q))
... | yes a | yes b = inj₁ (a , b)
... | no a | _ = inj₂ λ pair → a (proj₁ pair)
... | yes a | no b = inj₂ λ pair → b (proj₂ pair)
