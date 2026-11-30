module DASHI.Foundations.BishopPiDecimalSourceCarryExact where

-- Source-written; native kernel pending. Actual lower rational endpoint of
-- the existing adaptive Chudnovsky certificate, not a new pi real.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_<_; _≤_)
open import Data.Nat.DivMod using (_/_; _%_; m≡m%n+[m/n]*n;
  m%n<n; m/n*n≤m; [m+kn]%n≡m%n; m<n⇒m%n≡m;
  m<n⇒m/n≡0; m*n/n≡m; +-distrib-/-∣ʳ)
open import Data.Nat.Divisibility using (divides)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym; subst)
import Data.Integer.Base as Z
import Data.Rational.Unnormalised as Q
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.BishopChudnovskyAdaptiveDyadicWindowExact as Adaptive
import DASHI.Foundations.BishopChudnovskyWindowNestingExact as W
import DASHI.Foundations.BishopPiDecimalValuationDeBruijnExact as Edge
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as Normal
import DASHI.Moonshine.CM163BishopHecke41OriginalGlobalAcceptanceExact as Original

module Receipt = Adaptive.FromPrefixes Original.sameReal

-- Denominator d+1; retain remainder independently of quotient.
quot rem : Nat → Nat → Nat
quot a d = a / suc d
rem a d = a % suc d

decompose : ∀ a d → a ≡ rem a d + quot a d * suc d
decompose a d = m≡m%n+[m/n]*n a (suc d)

readQuot : ∀ q r d → r < suc d → quot (r + q * suc d) d ≡ q
readQuot q r d bound
  rewrite +-distrib-/-∣ʳ r (divides q refl)
        | m<n⇒m/n≡0 bound | m*n/n≡m q (suc d) = refl

readRem : ∀ q r d → r < suc d → rem (r + q * suc d) d ≡ r
readRem q r d bound =
  trans ([m+kn]%n≡m%n r q (suc d)) (m<n⇒m%n≡m bound)

digit : Nat → Nat → Nat
digit a d = quot (10 * rem a d) d

digitBound : ∀ a d → digit a d < 10
digitBound a d = NP.*-cancelʳ-< (suc d) (digit a d) 10
  (NP.≤-<-trans (m/n*n≤m (10 * rem a d) (suc d))
    (NP.*-monoʳ-< 10 (m%n<n a (suc d))))

-- Euclidean carry identity on the SAME source numerator/denominator.
-- No assumption that the remainder is small in the asymptotic sense.
stepDecompose : ∀ a d →
  10 * a ≡ rem (10 * rem a d) d +
             (digit a d + quot a d * 10) * suc d
stepDecompose a d =
  trans (cong (10 *_) (decompose a d))
    (trans
      (solve 3 (λ r q D →
        con 10 :* (r :+ q :* D)
        := con 10 :* r :+ (q :* con 10) :* D)
        refl (rem a d) (quot a d) (suc d))
      (trans
        (cong (λ x → x + (quot a d * 10) * suc d)
          (decompose (10 * rem a d) d))
        (solve 4 (λ r c q D →
          (r :+ c :* D) :+ (q :* con 10) :* D
          := r :+ (c :+ q :* con 10) :* D)
          refl (rem (10 * rem a d) d) (digit a d) (quot a d) (suc d))))

stepQuotient : ∀ a d →
  quot (10 * a) d ≡ Edge.append (quot a d) (digit a d)
stepQuotient a d = trans (cong (λ x → quot x d) (stepDecompose a d))
  (readQuot (digit a d + quot a d * 10) (rem (10 * rem a d) d) d
    (m%n<n (10 * rem a d) (suc d)))

stepRemainder : ∀ a d → rem (10 * a) d ≡ rem (10 * rem a d) d
stepRemainder a d = trans (cong (λ x → rem x d) (stepDecompose a d))
  (readRem (digit a d + quot a d * 10) (rem (10 * rem a d) d) d
    (m%n<n (10 * rem a d) (suc d)))

scaleNumerator : Nat → Nat → Nat
scaleNumerator a zero = a
scaleNumerator a (suc j) = 10 * scaleNumerator a j

prefix residual : Nat → Nat → Nat → Nat
prefix a d j = quot (scaleNumerator a j) d
residual a d j = rem (scaleNumerator a j) d

prefixStep : ∀ a d j →
  prefix a d (suc j) ≡ Edge.append (prefix a d j) (digit (scaleNumerator a j) d)
prefixStep a d j = stepQuotient (scaleNumerator a j) d

residualStep : ∀ a d j →
  residual a d (suc j) ≡ rem (10 * residual a d j) d
residualStep a d j = stepRemainder (scaleNumerator a j) d

prefixParent : ∀ a d j → prefix a d (suc j) / 10 ≡ prefix a d j
prefixParent a d j = trans
  (cong (_/ 10) (prefixStep a d j))
  (Edge.appendQuotient (prefix a d j) (digit (scaleNumerator a j) d)
    (digitBound (scaleNumerator a j) d))

prefixDigit : ∀ a d j → prefix a d (suc j) % 10 ≡ digit (scaleNumerator a j) d
prefixDigit a d j = trans
  (cong (_% 10) (prefixStep a d j))
  (Edge.appendRemainder (prefix a d j) (digit (scaleNumerator a j) d)
    (digitBound (scaleNumerator a j) d))

-- Concrete existing lower endpoint: 426880*r*den(high)/(2^b*num(high)).
-- The denominator predecessor spelling retains positivity definitionally.
lowerA : Nat → CH.PositiveSum → Nat
lowerA r hi = 426880 * r * CH.den hi

lowerDPred : Nat → CH.PositiveSum → Nat
lowerDPred sp hi = CH.numeratorPred hi + sp * CH.num hi

lowerDIsActual : ∀ sp hi → suc (lowerDPred sp hi) ≡ suc sp * CH.num hi
lowerDIsActual sp hi = refl

receiptPrefix : Nat → Nat → CH.PositiveSum → CH.PositiveSum → Nat → Nat
receiptPrefix sp r x y =
  prefix (lowerA r (Adaptive.highBackend x y))
    (lowerDPred sp (Adaptive.highBackend x y))

receiptParent : ∀ sp r x y j →
  receiptPrefix sp r x y (suc j) / 10 ≡ receiptPrefix sp r x y j
receiptParent sp r x y j =
  prefixParent (lowerA r (Adaptive.highBackend x y))
    (lowerDPred sp (Adaptive.highBackend x y)) j

-- Exact same-real bucket consumer, now with the candidate quotient
-- produced by the actual source rational carry (not a supplied digit).
-- The finite cross inequalities are still proof-bearing inputs:
-- they are the existing GMP receipt obligation, not a normality premise.
receiptBucket : ∀ n b sp r x y j →
  Adaptive.scale b ≡ suc sp →
  r * r ≤ Adaptive.target b → Adaptive.target b < suc r * suc r →
  Adaptive.SamePrefix x (W.v n) → Adaptive.SamePrefix y (W.v (suc n)) →
  Q._<_ Q.0ℚᵘ (Normal.decimalScale j) →
  Q._≤_ (Z.+_ (receiptPrefix sp r x y j) Q./ 1)
    (Normal.decimalScale j Q.* CH.lower
      (Receipt.G.receiptWindow sp r (Adaptive.lowBackend x y) (Adaptive.highBackend x y))) →
  Q._<_ (Normal.decimalScale j Q.* CH.upper
      (Receipt.G.receiptWindow sp r (Adaptive.lowBackend x y) (Adaptive.highBackend x y)))
    (Z._+_ (Z.+_ (receiptPrefix sp r x y j)) (Z.+_ 1) Q./ 1) →
  Normal.Floor.Bucket (Normal.decimalScale j) (Z.+_ (receiptPrefix sp r x y j))
receiptBucket n b sp r x y j se rl ru hx hy positive lo hi =
  Receipt.bucket n b sp r x y (Normal.decimalScale j)
    (Z.+_ (receiptPrefix sp r x y j)) se rl ru hx hy positive lo hi
