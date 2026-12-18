module DASHI.Foundations.BishopChudnovskyLiteralBatchCrossExact where

-- A direct P0 consumer of literal GMP cross witnesses. No large
-- quotient reduction, no normality/carrier imports, no new pi real.
-- Source-written; kernel and proof replay cost remain pending.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_≤_; _<_; _^_; NonZero)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import Data.Integer.Base as Z
import Data.Rational.Unnormalised as Q
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.BishopChudnovskyAdaptiveDyadicWindowExact as A
import DASHI.Foundations.BishopChudnovskyWindowNestingExact as W
import DASHI.Moonshine.CM163BishopHecke41AdaptiveGMPAcceptanceExact as Accept

moveLe : ∀ {a b c d} → a ≡ b → c ≡ d → a ≤ c → b ≤ d
moveLe refl refl h = h

moveLt : ∀ {a b c d} → a ≡ b → c ≡ d → a < c → b < d
moveLt refl refl h = h

-- The tail is retained as an explicit Euclidean witness, including
-- zero. No division is performed by these generic proof terms.
parentLower : ∀ p tail t x → x ≡ tail + p * t → p * t ≤ x
parentLower p tail t x eq =
  subst (p * t ≤_) (sym eq) (NP.m≤n+m (p * t) tail)

parentUpper : ∀ p tail t x → x ≡ tail + p * t → tail < t →
  suc x ≤ suc p * t
parentUpper p tail t x eq lt =
  subst (λ z → suc z ≤ suc p * t) (sym eq)
    (NP.+-mono-≤ lt NP.≤-refl)

lowerCross : ∀ B t p tail x a D → .{{_ : NonZero t}} →
  x ≡ tail + p * t → x * D ≤ (B * t) * a →
  p * D ≤ B * a
lowerCross B t p tail x a D eq lo =
  NP.*-cancelˡ-≤ t
    (moveLe
      (solve 3 (λ p t D → (p :* t) :* D := t :* (p :* D)) refl p t D)
      (solve 3 (λ B t a → (B :* t) :* a := t :* (B :* a)) refl B t a)
      (NP.≤-trans (NP.*-mono-≤ (parentLower p tail t x eq) NP.≤-refl) lo))

upperCross : ∀ B t p tail x u V →
  x ≡ tail + p * t → tail < t → (B * t) * u < suc x * V →
  B * u < suc p * V
upperCross B t p tail x u V eq lt hi =
  NP.*-cancelˡ-< t (B * u) (suc p * V)
    (moveLt
      (solve 3 (λ B t u → (B :* t) :* u := t :* (B :* u)) refl B t u)
      (solve 3 (λ p t V → (p :* t) :* V := t :* (p :* V)) refl (suc p) t V)
      (NP.<-≤-trans hi
        (NP.*-mono-≤ (parentUpper p tail t x eq lt) NP.≤-refl)))

-- Literal original endpoint coordinates (not a separately reduced
-- rational). The denominator is positive by the original PositiveSum.
numerator : Nat → CH.PositiveSum → Nat
numerator r s = 426880 * r * CH.den s

denominator : Nat → CH.PositiveSum → Nat
denominator sp s = suc sp * CH.num s

data Cross (sp r : Nat) (x y : CH.PositiveSum) (B p : Nat) : Set where
  cross : p * denominator sp (A.highBackend x y) ≤ B * numerator r (A.highBackend x y) →
    B * numerator (suc r) (A.lowBackend x y) < suc p * denominator sp (A.lowBackend x y) →
    Cross sp r x y B p

coarsen : ∀ sp r x y j k big p tail →
  big ≡ tail + p * (10 ^ k) → tail < 10 ^ k →
  Cross sp r x y (10 ^ (j + k)) big →
  Cross sp r x y (10 ^ j) p
coarsen sp r x y j k big p tail eq lt h
  with subst (λ B → Cross sp r x y B big) (NP.^-distribˡ-+-* 10 j k) h
... | cross lo hi =
  cross
    (lowerCross (10 ^ j) (10 ^ k) p tail big _ _
      {{NP.m^n≢0 10 k}} eq lo)
    (upperCross (10 ^ j) (10 ^ k) p tail big _ _ eq lt hi)

scale : Nat → Q.ℚᵘ
scale B = Z.+_ B Q./ 1

-- Normalize only multiplication by the rational unit denominator.
-- Use a syntactic successor so the rational constructor reduces.
scaleFraction : ∀ B a d →
  (scale B Q.* (Z.+_ a Q./ suc d)) ≡ (Z.+_ (B * a) Q./ suc d)
scaleFraction B a d rewrite NP.+-identityʳ d = refl

lowerOrder : ∀ B p a d → p * suc d ≤ B * a →
  (Z.+_ p Q./ 1) Q.≤ (scale B Q.* (Z.+_ a Q./ suc d))
lowerOrder B p a d h rewrite scaleFraction B a d =
  Q.*≤* (Z.+≤+ (subst (p * suc d ≤_) (sym (NP.*-identityʳ (B * a))) h))

upperOrder : ∀ B p a d → B * a < suc p * suc d →
  (scale B Q.* (Z.+_ a Q./ suc d)) Q.< (Z._+_ (Z.+_ p) (Z.+_ 1) Q./ 1)
upperOrder B p a d h rewrite scaleFraction B a d | NP.+-comm p 1 =
  Q.*<* (Z.+<+ (subst (_< suc p * suc d) (sym (NP.*-identityʳ (B * a))) h))

lowerEndpoint : ∀ B p sp r s → p * denominator sp s ≤ B * numerator r s →
  (Z.+_ p Q./ 1) Q.≤ (scale B Q.* CH.endpoint sp r s)
lowerEndpoint B p sp r (CH.positiveSum t q) h =
  lowerOrder B p (426880 * r * suc q) (t + sp * suc t) h

upperEndpoint : ∀ B p sp r s → B * numerator r s < suc p * denominator sp s →
  (scale B Q.* CH.endpoint sp r s) Q.< (Z._+_ (Z.+_ p) (Z.+_ 1) Q./ 1)
upperEndpoint B p sp r (CH.positiveSum t q) h =
  upperOrder B p (426880 * r * suc q) (t + sp * suc t) h

-- This is the original global same-real acceptance, without a
-- computed quotient or dependency on a total digit stream.
bucket : ∀ n b sp r x y j p →
  A.scale b ≡ suc sp →
  r * r ≤ A.target b → A.target b < suc r * suc r →
  A.SamePrefix x (W.v n) → A.SamePrefix y (W.v (suc n)) →
  Cross sp r x y (10 ^ j) p →
  Accept.G.Decimal.Bucket (scale (10 ^ j)) (Z.+_ p)
bucket n b sp r x y j p se rl ru hx hy (cross lo hi) =
  Accept.bucket n b sp r x y (scale (10 ^ j)) (Z.+_ p)
    se rl ru hx hy
    (Q.*<* (Z.+<+ (NP.m^n>0 10 j)))
    (lowerEndpoint (10 ^ j) p sp r (A.highBackend x y) lo)
    (upperEndpoint (10 ^ j) p sp (suc r) (A.lowBackend x y) hi)
