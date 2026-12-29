module DASHI.Foundations.BishopPiDecimalRankedMatchingExact where

-- Finite optimal uniform-pack mass on the ORIGINAL decimal observations.
-- No stochastic premise or replacement digit generator. The executable
-- diagnostic separately reopens occurrence-rank positions. This native
-- module proves the mass-level producer and endpoint transports.
-- JMD architecture, DASHI reconstruction, classical finite counting and
-- minimum/occupancy argument separately attributed. Source-written.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_≤_; _<_; _^_; _∸_; z≤n; s≤s; NonZero)
open import Data.Nat.DivMod using (m%n<n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Core.FiniteProjectedKernelDiscrepancyExact as Gap
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as N
import DASHI.Foundations.BishopPiDecimalSourceCylinderExact as S
import DASHI.Foundations.BishopPiDecimalMathieuNormalityBidiExact as Bidi
import DASHI.Foundations.BishopPiDecimalDeBruijnResetExact as Reset
import DASHI.Foundations.BishopPiDecimalMovingOrbitEndpointExact as Moving

sumConst : ∀ b k → N.sum b (λ _ → k) ≡ b * k
sumConst zero k = refl
sumConst (suc b) k rewrite sumConst b k = refl

sumAt : ∀ b (f : Nat → Nat) w → w < b → f w ≤ N.sum b f
sumAt zero f w ()
sumAt (suc b) f zero h = NP.m≤m+n (f zero) (N.sum b (λ i → f (suc i)))
sumAt (suc b) f (suc w) (s≤s h) =
  NP.≤-trans (sumAt b (λ i → f (suc i)) w h)
    (NP.m≤n+m (N.sum b (λ i → f (suc i))) (f zero))

oneHot : ∀ b w → w < b → N.sum b (N.indicator w) ≡ 1
oneHot zero w ()
oneHot (suc b) zero h rewrite N.sumCong b
  (λ i → N.indicator zero (suc i)) (λ _ → zero) (λ _ → refl)
  | N.sumZero b = refl
oneHot (suc b) (suc w) (s≤s h) = oneHot b w h

wordBound : ∀ p m i → N.window p m i < 10 ^ m
wordBound p m i =
  let instance nz = NP.m^n≢0 10 m
  in subst (_< 10 ^ m) (sym (S.modRead (p (i + m)) (10 ^ m)))
       (m%n<n (p (i + m)) (10 ^ m))

countTotal : ∀ p m n → N.sum (10 ^ m) (λ w → N.count p m w n) ≡ n
countTotal p m n =
  trans (N.sumSwap (10 ^ m) n (λ w i → N.indicator (N.window p m i) w))
    (trans (N.sumCong n
      (λ i → N.sum (10 ^ m) (N.indicator (N.window p m i)))
      (λ _ → 1) (λ i → oneHot (10 ^ m) (N.window p m i) (wordBound p m i)))
      (trans (sumConst n 1) (NP.*-identityʳ n)))

Minimum : Nat → (Nat → Nat) → Set
Minimum b f = Σ Nat (λ k →
  (Σ Nat (λ w → (w < b) × (f w ≡ k))) ×
  (∀ w → w < b → k ≤ f w))

minimum : ∀ b f → 0 < b → Minimum b f
minimum zero f ()
minimum (suc zero) f positive =
  f zero , (zero , s≤s z≤n , refl) ,
    λ { zero _ → NP.≤-refl ; (suc w) (s≤s ()) }
minimum (suc (suc b)) f positive
  with minimum (suc b) (λ w → f (suc w)) (s≤s z≤n)
... | k , (w , lt , eq) , lower with f zero NP.≤? k
...   | yes le =
  f zero , (zero , s≤s z≤n , refl) ,
    λ { zero _ → NP.≤-refl
      ; (suc v) (s≤s h) → NP.≤-trans le (lower v h) }
...   | no nle =
  k , (suc w , s≤s lt , eq) ,
    λ { zero _ → NP.<⇒≤ (NP.≰⇒> nle)
      ; (suc v) (s≤s h) → lower v h }

-- Retained reference mass B*k and residual mass U. A least-frequency
-- word witnesses optimality: no more than k complete packs can exist.
record PackMass (p : Nat → Nat) (m n : Nat) : Set where
  field
    packs : Nat
    bottleneck : Σ Nat (λ w → (w < 10 ^ m) × (N.count p m w n ≡ packs))
    lower : ∀ w → w < 10 ^ m → packs ≤ N.count p m w n

  excess : Nat → Nat
  excess w = N.count p m w n ∸ packs

  unmatched : Nat
  unmatched = N.sum (10 ^ m) excess

  split : ∀ w → w < 10 ^ m → N.count p m w n ≡ packs + excess w
  split w lt = sym (NP.m+[n∸m]≡n (lower w lt))

  totalEq : n ≡ (10 ^ m) * packs + unmatched
  totalEq = trans (sym (countTotal p m n))
    (trans (S.sumBoundedCong (10 ^ m) (λ w → N.count p m w n)
      (λ w → packs + excess w) split)
      (trans (N.sumPlus (10 ^ m) (λ _ → packs) excess)
        (cong (λ v → v + unmatched) (sumConst (10 ^ m) packs))))

  optimal : ∀ k → (∀ w → w < 10 ^ m → k ≤ N.count p m w n) → k ≤ packs
  optimal k candidate with bottleneck
  ... | w , lt , eq = subst (k ≤_) eq (candidate w lt)

produce : ∀ p m n → PackMass p m n
produce p m n with minimum (10 ^ m) (λ w → N.count p m w n) (NP.m^n>0 10 m)
... | k , witness , lower =
  record { packs = k ; bottleneck = witness ; lower = lower }

-- Exact signed residual readout D = B*excess-U; keep both coordinates.
gapRead : ∀ p m n (r : PackMass p m n) w → w < 10 ^ m →
  N.discrepancy p m w n ≡
  Gap.natAbsDiff ((10 ^ m) * PackMass.excess r w) (PackMass.unmatched r)
gapRead p m n r w lt =
  let B = 10 ^ m
      k = PackMass.packs r
      e = PackMass.excess r w
      U = PackMass.unmatched r
      distrib : B * (k + e) ≡ B * k + B * e
      distrib = solve 3 (λ b k e → b :* (k :+ e) := b :* k :+ b :* e) refl B k e
  in trans (cong₂ Gap.natAbsDiff
      (trans (cong (B *_) (PackMass.split r w lt)) distrib) (PackMass.totalEq r))
      (Bidi.gapShift (B * k) (B * e) U)

bottleneckGap : ∀ p m n (r : PackMass p m n) →
  Σ Nat (λ w → (w < 10 ^ m) ×
    (N.discrepancy p m w n ≡ PackMass.unmatched r))
bottleneckGap p m n r with PackMass.bottleneck r
... | w , lt , eq =
  w , lt , trans (gapRead p m n r w lt)
    (trans (cong (λ e → Gap.natAbsDiff ((10 ^ m) * e) (PackMass.unmatched r))
      (trans (cong (λ c → c ∸ PackMass.packs r) eq)
        (NP.n∸n≡0 (PackMass.packs r))))
      (cong (λ z → Gap.natAbsDiff z (PackMass.unmatched r))
        (NP.*-zeroʳ (10 ^ m))))

gapSum : ∀ a b → Gap.natAbsDiff a b ≤ a + b
gapSum a b = Reset.absDiffBound a b (a + b)
  (NP.≤-trans (NP.m≤m+n a b) (NP.m≤n+m (a + b) b))
  (NP.≤-trans (NP.m≤n+m b a) (NP.m≤n+m (a + b) a))

-- Conservative B+1 factor, avoiding truncated subtraction at depth zero.
-- The diagnostic also checks the sharper (B-1) bound for positive width.
gapUpper : ∀ p m n (r : PackMass p m n) w → w < 10 ^ m →
  N.discrepancy p m w n ≤ (10 ^ m + 1) * PackMass.unmatched r
gapUpper p m n r w lt =
  let B = 10 ^ m
      e = PackMass.excess r w
      U = PackMass.unmatched r
      eq : B * U + U ≡ (B + 1) * U
      eq = solve 2 (λ b u → b :* u :+ u := (b :+ con 1) :* u) refl B U
  in subst (λ d → d ≤ (B + 1) * U) (sym (gapRead p m n r w lt))
    (NP.≤-trans (gapSum (B * e) U)
      (subst (B * e + U ≤_) eq
        (NP.+-mono-≤ (NP.*-mono-≤ NP.≤-refl
          (sumAt B (PackMass.excess r) w lt)) NP.≤-refl)))

unmatchedAt : (Nat → Nat) → Nat → Nat → Nat
unmatchedAt p m n = PackMass.unmatched (produce p m n)

UnmatchedNormal : (Nat → Nat) → Set
UnmatchedNormal p = ∀ m q → Σ Nat (λ cutoff → ∀ n → cutoff ≤ n →
  suc q * unmatchedAt p m (suc n) ≤ suc n)

forward : ∀ p → UnmatchedNormal p → N.DecimalNormal p
forward p normal m w valid q
  with normal m (suc q * (10 ^ m + 1))
... | cutoff , estimate = cutoff , λ n le →
  let U = unmatchedAt p m (suc n)
      B = 10 ^ m + 1
      t = suc q * B
      eq : suc q * (B * U) ≡ t * U
      eq = solve 3 (λ q b u → q :* (b :* u) := (q :* b) :* u)
        refl (suc q) B U
  in NP.≤-trans (NP.*-mono-≤ NP.≤-refl (gapUpper p m (suc n) (produce p m (suc n)) w valid))
    (NP.≤-trans (subst (_≤ suc n) (sym eq)
      (NP.≤-trans (NP.*-mono-≤ (NP.≤-step NP.≤-refl) NP.≤-refl) (estimate n le)))
      NP.≤-refl)

-- Finite simultaneous cutoff, because the bottleneck word can change
-- with horizon. Never use a single fixed word as the asymptotic witness.
uniformCutoff : ∀ b (P : Nat → Nat → Set) →
  (∀ w → w < b → Σ Nat (λ k → ∀ n → k ≤ n → P w n)) →
  Σ Nat (λ k → ∀ n → k ≤ n → ∀ w → w < b → P w n)
uniformCutoff zero P pay = zero , λ n le w ()
uniformCutoff (suc b) P pay
  with pay zero (s≤s z≤n) |
    uniformCutoff b (λ w n → P (suc w) n) (λ w lt → pay (suc w) (s≤s lt))
... | i , hi | j , hj = i + j , λ n le →
  λ { zero _ → hi n (NP.≤-trans (NP.m≤m+n i j) le)
    ; (suc w) (s≤s lt) → hj n (NP.≤-trans (NP.m≤n+m j i) le) w lt }

backward : ∀ p → N.DecimalNormal p → UnmatchedNormal p
backward p normal m q
  with uniformCutoff (10 ^ m)
    (λ w n → suc q * N.discrepancy p m w (suc n) ≤ suc n)
    (λ w lt → normal m w lt q)
... | cutoff , all = cutoff , λ n le → finish n (all n le)
  where
  finish : ∀ n →
    (∀ w → w < 10 ^ m → suc q * N.discrepancy p m w (suc n) ≤ suc n) →
    suc q * unmatchedAt p m (suc n) ≤ suc n
  finish n all with bottleneckGap p m (suc n) (produce p m (suc n))
  ... | w , lt , eq = subst (λ d → suc q * d ≤ suc n) eq (all w lt)

movingFromMatching : ∀ f →
  UnmatchedNormal (N.CertifiedPrefixes.prefix (Moving.certified f)) →
  Moving.MovingOrbitNormal f
movingFromMatching f normal = Moving.backward f (forward _ normal)

matchingFromMoving : ∀ f → Moving.MovingOrbitNormal f →
  UnmatchedNormal (N.CertifiedPrefixes.prefix (Moving.certified f))
matchingFromMoving f normal = backward _ (Moving.forward f normal)
