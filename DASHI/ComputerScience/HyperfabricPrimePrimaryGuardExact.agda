module DASHI.ComputerScience.HyperfabricPrimePrimaryGuardExact where

-- Classical CRT / divisibility, Conway FRACTRAN. JMD Monster-CRT Codec
-- inspired the representation comparison, not a new group-action theorem.
-- Reuse the original CoprimeLayer product-divisibility owner. This module
-- pays the finite denominator conjunction and the fixed-chart no-go.
-- The concrete C++ prime atlas and residue extraction refinement are separate.
open import DASHI.Core.Prelude
open import Data.Nat.DivMod using (_%_)
open import Data.Nat.Divisibility using (_∣_; divides; m∣n⇒n≡m*quotient)
open import Data.Nat.Coprimality using (Coprime; coprime-divisor)
import DASHI.Arithmetic.CoprimeLayer as CP

guardProduct : List Nat → Nat
guardProduct [] = suc zero
guardProduct (p ∷ ps) = p * guardProduct ps

data CoprimeAxes : List Nat → Set where
  emptyAxes : CoprimeAxes []
  extendAxes : ∀ {p ps} → Coprime p (guardProduct ps) →
    CoprimeAxes ps → CoprimeAxes (p ∷ ps)

data LocalGuards (n : Nat) : List Nat → Set where
  emptyGuards : LocalGuards n []
  extendGuards : ∀ {p ps} → p ∣ n →
    LocalGuards n ps → LocalGuards n (p ∷ ps)

localToProduct : ∀ {n ps} → CoprimeAxes ps → LocalGuards n ps →
  guardProduct ps ∣ n
localToProduct {n} emptyAxes emptyGuards = divides n (sym (*-identityʳ n))
localToProduct {n} (extendAxes {p} {ps} c axes) (extendGuards d ds) =
  CP.coprimeProductDivides p (guardProduct ps) n c d (localToProduct axes ds)

factorLeft : ∀ {p q n} → p * q ∣ n → p ∣ n
factorLeft {p} {q} d = divides (q * _∣_.quotient d)
  (trans (m∣n⇒n≡m*quotient d)
    (trans (*-assoc p q (_∣_.quotient d))
      (*-comm p (q * _∣_.quotient d))))

factorRight : ∀ {p q n} → p * q ∣ n → q ∣ n
factorRight {p} {q} d = factorLeft {q} {p}
  (subst (λ x → x ∣ _) (*-comm p q) d)

productToLocal : ∀ {n ps} → guardProduct ps ∣ n → LocalGuards n ps
productToLocal {ps = []} d = emptyGuards
productToLocal {ps = p ∷ ps} d = extendGuards
  (factorLeft {p} {guardProduct ps} d)
  (productToLocal {ps = ps} (factorRight {p} {guardProduct ps} d))

-- Literal fractions 3/10, 2/3. Denominator LCM is 30.
-- Two actual canonical states at control prime 2, with data prime 5:
-- 2*5 and 2*5^3. Both enable the first fraction. Their next states
-- are 3 and 75. The fixed guard chart is not a step congruence.
sameFixedGuard : 10 % 30 ≡ 250 % 30
sameFixedGuard = refl

differentNextGuard : 3 % 30 ≡ 75 % 30 → ⊥
differentNextGuard ()

-- Lift only the consumed primary factor: if N = q*(r + m*k),
-- the local quotient is congruent to r modulo m. This identity
-- isolates the multiplication/distribution part of the precision law;
-- it is not a full modular inverse or native step proof.
liftedQuotientExpansion : ∀ q m r k →
  q * r + (q * m) * k ≡ q * (r + m * k)
liftedQuotientExpansion q m r k =
  trans (cong (q * r +_) (*-assoc q m k))
    (sym (*-distribˡ-+ q r (m * k)))


-- Denominator units coprime to the selected primary modulus cannot
-- conceal a missing divisibility witness in the quotient difference.
unitCancellation : ∀ m u gap → Coprime m u →
  m ∣ (u * gap) → m ∣ gap
unitCancellation m u gap c d = coprime-divisor c d

factorSwap : ∀ f a d k → (f * a) * (d * k) ≡ (f * d) * (a * k)
factorSwap f a d k =
  trans (*-assoc f a (d * k))
    (trans (cong (f *_) (sym (*-assoc a d k)))
      (trans (cong (λ x → f * (x * k)) (*-comm a d))
        (trans (cong (f *_) (*-assoc d a k))
          (sym (*-assoc f d (a * k))))))

-- If the output modulus is f*d and the numerator contains f,
-- a quotient known only modulo d suffices. No high digits are guessed.
releasedNumeratorExpansion : ∀ f a r d k →
  (f * a) * (r + d * k) ≡ (f * a) * r + (f * d) * (a * k)
releasedNumeratorExpansion f a r d k =
  trans (*-distribˡ-+ (f * a) r (d * k))
    (cong ((f * a) * r +_) (factorSwap f a d k))

-- No total function of the fixed modulus-30 observation can transport
-- both original next observations in the concrete FRACTRAN example.
fixedGuardNoGo : (next : Nat → Nat) →
  next (10 % 30) ≡ 3 % 30 →
  next (250 % 30) ≡ 75 % 30 → ⊥
fixedGuardNoGo next first second =
  differentNextGuard
    (trans (sym first) (trans (cong next sameFixedGuard) second))


-- Consumer-relative guard projection. Instantiate readL/readR with
-- the actual valuation coordinates at the same repeat index k. Equal
-- initial seed and equal drift on the clause support give SameSupport;
-- equality of full valuation vectors or complete histories is unnecessary.
data Thresholds (read : Nat → Nat) : List (Nat × Nat) → Set where
  emptyThresholds : Thresholds read []
  nextThreshold : ∀ {lane h rest} → h ≤ read lane →
    Thresholds read rest → Thresholds read ((lane , h) ∷ rest)

data SameSupport (readL readR : Nat → Nat) :
  List (Nat × Nat) → Set where
  emptySupport : SameSupport readL readR []
  nextSupport : ∀ {lane h rest} → readL lane ≡ readR lane →
    SameSupport readL readR rest →
    SameSupport readL readR ((lane , h) ∷ rest)

supportForward : ∀ {l r c} → SameSupport l r c →
  Thresholds l c → Thresholds r c
supportForward emptySupport emptyThresholds = emptyThresholds
supportForward (nextSupport {h = h} eq es) (nextThreshold p ps) =
  nextThreshold (subst (h ≤_) eq p) (supportForward es ps)

supportBackward : ∀ {l r c} → SameSupport l r c →
  Thresholds r c → Thresholds l c
supportBackward emptySupport emptyThresholds = emptyThresholds
supportBackward (nextSupport {h = h} eq es) (nextThreshold p ps) =
  nextThreshold (subst (h ≤_) (sym eq) p) (supportBackward es ps)

-- Preserve the entire negative conjunction, never freeze one
-- currently unsatisfied lane as the blocking witness.
blockedForward : ∀ {l r c} → SameSupport l r c →
  (Thresholds l c → ⊥) → Thresholds r c → ⊥
blockedForward support notL right = notL (supportBackward support right)

blockedBackward : ∀ {l r c} → SameSupport l r c →
  (Thresholds r c → ⊥) → Thresholds l c → ⊥
blockedBackward support notR left = notR (supportForward support left)

-- Exact sharing for two consumer predicates with a common obligation:
-- not a quotient of output, path identities, or original clock.
shareConsumers : ∀ {C L R : Set} →
  (C × L) × (C × R) → C × (L × R)
shareConsumers ((c , l) , (_ , r)) = c , (l , r)

reopenConsumers : ∀ {C L R : Set} →
  C × (L × R) → (C × L) × (C × R)
reopenConsumers (c , (l , r)) = (c , l) , (c , r)
