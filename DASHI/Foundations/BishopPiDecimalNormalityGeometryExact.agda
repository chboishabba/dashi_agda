module DASHI.Foundations.BishopPiDecimalNormalityGeometryExact where

-- Source-written; no kernel acceptance claimed.
-- Decimal normality is an additional endpoint, not a consequence of sameReal.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_; mod-helper)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_^_; _≤_; _<_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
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


-- Finite summation is linear and the two finite indices can be exchanged.
-- This is the algebra behind the hierarchical cylinder marginal.
sumZero : ∀ n → sum n (λ _ → zero) ≡ zero
sumZero zero = refl
sumZero (suc n) = sumZero n

sumCong : ∀ n (f g : Nat → Nat) → (∀ i → f i ≡ g i) →
  sum n f ≡ sum n g
sumCong zero f g e = refl
sumCong (suc n) f g e
  rewrite e zero | sumCong n (λ i → f (suc i)) (λ i → g (suc i)) (λ i → e (suc i)) = refl

sumPlus : ∀ n (f g : Nat → Nat) →
  sum n (λ i → f i + g i) ≡ sum n f + sum n g
sumPlus zero f g = refl
sumPlus (suc n) f g
  rewrite sumPlus n (λ i → f (suc i)) (λ i → g (suc i)) =
  solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d))
    refl (f zero) (g zero) (sum n (λ i → f (suc i))) (sum n (λ i → g (suc i)))

sumSwap : ∀ n m (f : Nat → Nat → Nat) →
  sum n (λ i → sum m (f i)) ≡ sum m (λ j → sum n (λ i → f i j))
sumSwap zero m f = sym (sumZero m)
sumSwap (suc n) m f
  rewrite sumSwap n m (λ i j → f (suc i) j) =
  sym (sumPlus m (f zero) (λ j → sum n (λ i → f (suc i) j)))

marginal : ∀ n (edge : Nat → Nat → Nat) (vertex : Nat → Nat) →
  (∀ i → sum 10 (edge i) ≡ vertex i) →
  sum 10 (λ d → sum n (λ i → edge i d)) ≡ sum n vertex
marginal n edge vertex local =
  trans (sym (sumSwap n 10 edge))
    (sumCong n (λ i → sum 10 (edge i)) vertex local)

outEdge inEdge : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat
outEdge p m w i d = indicator (window p (suc m) i) (10 * w + d)
inEdge p m w i d = indicator (window p (suc m) i) ((10 ^ m) * d + w)

-- These pointwise receipts are the exact remaining decimal quotient weld.
-- They must follow from certified adjacent floors, not from a uniformity premise.
OutPartition : (Nat → Nat) → Nat → Nat → Set
OutPartition p m w = ∀ i → sum 10 (outEdge p m w i) ≡ indicator (window p m i) w

InPartition : (Nat → Nat) → Nat → Nat → Set
InPartition p m w = ∀ i → sum 10 (inEdge p m w i) ≡ indicator (window p m (suc i)) w

outgoing incoming : (Nat → Nat) → Nat → Nat → Nat → Nat
outgoing p m w n = sum 10 (λ d → sum n (λ i → outEdge p m w i d))
incoming p m w n = sum 10 (λ d → sum n (λ i → inEdge p m w i d))

outgoingMarginal : ∀ p m w n → OutPartition p m w →
  outgoing p m w n ≡ count p m w n
outgoingMarginal p m w n local =
  marginal n (outEdge p m w) (λ i → indicator (window p m i) w) local

incomingMarginal : ∀ p m w n → InPartition p m w →
  incoming p m w n ≡ sum n (λ i → indicator (window p m (suc i)) w)
incomingMarginal p m w n local =
  marginal n (inEdge p m w) (λ i → indicator (window p m (suc i)) w) local

edgeFlow : ∀ p m w n → OutPartition p m w → InPartition p m w →
  outgoing p m w n + indicator (window p m n) w ≡
  indicator (window p m zero) w + incoming p m w n
edgeFlow p m w n outPart inPart =
  trans (cong (λ c → c + indicator (window p m n) w) (outgoingMarginal p m w n outPart))
    (trans (windowFlow p m w n)
      (cong (λ c → indicator (window p m zero) w + c)
        (sym (incomingMarginal p m w n inPart))))

-- Equality in the group completion of Nat: (a-b)=(c-d) iff a+d=c+b.
-- Dchild = Dparent + B*(10*child-parent). No signed residual is discarded.
refinementBalance : ∀ B parent child n →
  (10 * B * child) + (n + B * parent) ≡
  (B * parent + B * (10 * child)) + n
refinementBalance B parent child n =
  solve 4 (λ b p c t →
    (con 10 :* b :* c) :+ (t :+ b :* p)
    := (b :* p :+ b :* (con 10 :* c)) :+ t)
    refl B parent child n

decimalRefinementBalance : ∀ p m w d n →
  let B = 10 ^ m
      parent = count p m w n
      child = count p (suc m) (10 * w + d) n
  in (10 * B * child) + (n + B * parent) ≡
     (B * parent + B * (10 * child)) + n
decimalRefinementBalance p m w d n =
  refinementBalance (10 ^ m) (count p m w n)
    (count p (suc m) (10 * w + d) n) n
