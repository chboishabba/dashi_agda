module DASHI.Foundations.BishopPiDecimalNormalityGeometryExact where

-- Source-written; no kernel acceptance claimed.
-- Decimal normality is an additional endpoint, not a consequence of sameReal.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_; mod-helper)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_^_; _≤_; _<_)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
open import Data.Product using (Σ; _,_)
import Data.Integer.Base as Z
import Data.Rational.Unnormalised as Q
import DASHI.Core.FiniteProjectedKernelDiscrepancyExact as Gap
import DASHI.Foundations.BishopChudnovskyRawWindowFloorTransportExact as Raw
import DASHI.Moonshine.CM163BishopHecke41OriginalGlobalAcceptanceExact as Original

module Floor = Raw.From Original.sameReal

decimalScale : Nat → Q.ℚᵘ
decimalScale m = Q._/_ (Z.+_ (10 ^ m)) 1

-- Actual native floor type, not an independently asserted digit string.
-- Inhabiting the all-depth family requires total receipt production.
record CertifiedPrefixes : Set where
  field
    prefix : Nat → Nat
    certified : ∀ m → Floor.Bucket (decimalScale m) (Z.+_ (prefix m))

remainder : Nat → Nat → Nat
remainder zero x = x
remainder (suc b) x = mod-helper 0 b x b

-- The length-m window starting at fractional position n (zero based).
-- Leading zeroes are retained by the width parameter m.
window : (Nat → Nat) → Nat → Nat → Nat
window p m n = remainder (10 ^ m) (p (n + m))

indicator : Nat → Nat → Nat
indicator a b with a == b
... | true = 1
... | false = 0

sum : Nat → (Nat → Nat) → Nat
sum zero f = zero
sum (suc n) f = f zero + sum n (λ i → f (suc i))

sumEnd : ∀ n f → sum (suc n) f ≡ sum n f + f n
sumEnd zero f = NP.+-identityʳ (f zero)
sumEnd (suc n) f rewrite sumEnd n (λ i → f (suc i)) =
  sym (NP.+-assoc (f zero) (sum n (λ i → f (suc i))) (f (suc n)))

-- Exact signed flow identity without truncated subtraction:
-- C(N,f)-C(N,f shifted)=f(0)-f(N).
flowBalance : ∀ n f →
  sum n f + f n ≡ f zero + sum n (λ i → f (suc i))
flowBalance n f = trans (sym (sumEnd n f)) refl

count : (Nat → Nat) → Nat → Nat → Nat → Nat
count p m w n = sum n (λ i → indicator (window p m i) w)

countEnd : ∀ p m w n →
  count p m w (suc n) ≡ count p m w n + indicator (window p m n) w
countEnd p m w n = sumEnd n (λ i → indicator (window p m i) w)

windowFlow : ∀ p m w n →
  count p m w n + indicator (window p m n) w ≡
  indicator (window p m zero) w +
    sum n (λ i → indicator (window p m (suc i)) w)
windowFlow p m w n = flowBalance n (λ i → indicator (window p m i) w)

-- Denominator-free signed discrepancy magnitude; use the original gap owner.
discrepancy : (Nat → Nat) → Nat → Nat → Nat → Nat
discrepancy p m w n = Gap.natAbsDiff ((10 ^ m) * count p m w n) n

-- Exact epsilon=1/(k+1) formulation. The positive sample count is suc n.
-- This is the digit-frequency endpoint; not yet welded natively to Weyl.
DecimalNormal : (Nat → Nat) → Set
DecimalNormal p = ∀ m w → w < 10 ^ m → ∀ k →
  Σ Nat (λ cutoff → ∀ n → cutoff ≤ n →
    suc k * discrepancy p m w (suc n) ≤ suc n)

PiDecimalNormal : CertifiedPrefixes → Set
PiDecimalNormal p = DecimalNormal (CertifiedPrefixes.prefix p)

-- Finite test witnesses: 3.14159...; width distinguishes 01 and 1.
literalPrefix : Nat → Nat
literalPrefix zero = 3
literalPrefix (suc zero) = 31
literalPrefix (suc (suc zero)) = 314
literalPrefix (suc (suc (suc zero))) = 3141
literalPrefix (suc (suc (suc (suc zero)))) = 31415
literalPrefix _ = 314159

literalWindow : window literalPrefix 2 1 ≡ 41
literalWindow = refl

literalCount : count literalPrefix 1 1 5 ≡ 2
literalCount = refl
