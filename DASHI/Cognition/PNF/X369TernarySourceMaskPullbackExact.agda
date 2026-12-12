module DASHI.Cognition.PNF.X369TernarySourceMaskPullbackExact where

-- Original Leech-LILA Anatolii Kornienko; DASHI source attachment.
-- Actual coherent c2_c3_residual router in LeechTransformer #5,
-- history_orbit_moe.py and trialectic_wave_prior.py, source commit
-- de585cc19167b26da206658d9ae947d23896b867.
-- Reuse the ORIGINAL phaseTraceSquare and support/sign fibre, not a
-- new ternary type. Only the integer source pullback is introduced.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Data.Integer using (ℤ; _+_; _-_; _*_; +_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:-_; _:*_; con; _:=_)
import DASHI.Foundations.SSPTritCarrier as S
import DASHI.Codec.BalancedTritBitFibre as B
import DASHI.Cognition.PNF.X369TernarySupportOrientationConsumerExact as O

bit : Bool → ℤ
bit false = + 0
bit true = + 1

value : S.SSPTrit → ℤ
value S.sspNegOne = (+ 0) - (+ 1)
value S.sspZero = + 0
value S.sspPosOne = + 1

support : S.SSPTrit → ℤ
support t = bit (O.support t)

positive : S.SSPTrit → ℤ
positive t with B.signBit (O.encode t)
... | B.noSignBit = + 0
... | B.someSignBit false = + 1
... | B.someSignBit true = + 0

signedFromMasks : ∀ t → (+ 2) * positive t - support t ≡ value t
signedFromMasks S.sspNegOne = refl
signedFromMasks S.sspZero = refl
signedFromMasks S.sspPosOne = refl

supportFromSquare : ∀ t → support t ≡ value t * value t
supportFromSquare S.sspNegOne = refl
supportFromSquare S.sspZero = refl
supportFromSquare S.sspPosOne = refl

-- Per-lane form of the native popcount identities. XOR on bits p,q
-- is p+q-2pq. The sign on an inactive lane is never consulted.
signedLane : S.SSPTrit → S.SSPTrit → ℤ
signedLane x y =
  support x * support y -
  (+ 2) * ((positive x + positive y - (+ 2) * positive x * positive y)
           * (support x * support y))

signedLaneCorrect : ∀ x y → signedLane x y ≡ value x * value y
signedLaneCorrect S.sspNegOne S.sspNegOne = refl
signedLaneCorrect S.sspNegOne S.sspZero = refl
signedLaneCorrect S.sspNegOne S.sspPosOne = refl
signedLaneCorrect S.sspZero S.sspNegOne = refl
signedLaneCorrect S.sspZero S.sspZero = refl
signedLaneCorrect S.sspZero S.sspPosOne = refl
signedLaneCorrect S.sspPosOne S.sspNegOne = refl
signedLaneCorrect S.sspPosOne S.sspZero = refl
signedLaneCorrect S.sspPosOne S.sspPosOne = refl

evenLane : S.SSPTrit → S.SSPTrit → ℤ
evenLane x y = (+ 2) * (support x * positive y) - support x * support y

evenLaneCorrect : ∀ x y → evenLane x y ≡ support x * value y
evenLaneCorrect S.sspNegOne S.sspNegOne = refl
evenLaneCorrect S.sspNegOne S.sspZero = refl
evenLaneCorrect S.sspNegOne S.sspPosOne = refl
evenLaneCorrect S.sspZero S.sspNegOne = refl
evenLaneCorrect S.sspZero S.sspZero = refl
evenLaneCorrect S.sspZero S.sspPosOne = refl
evenLaneCorrect S.sspPosOne S.sspNegOne = refl
evenLaneCorrect S.sspPosOne S.sspZero = refl
evenLaneCorrect S.sspPosOne S.sspPosOne = refl

-- The exact original ordered channels on rotate3(a,b,c)=(b,c,a).
-- All nine variables are arbitrary integers (including a common
-- dyadic numerator bank), not merely finite fixture coefficients.
sourcePullback : ∀ (a b c A C₁ C₂ u v w : ℤ) →
  u * (b * A + c * C₁ + a * C₂) +
  v * (b * C₁ + c * C₂ + a * A) +
  w * (b * C₂ + c * A + a * C₁)
  ≡ (u * b + v * a + w * c) * A +
    (u * c + v * b + w * a) * C₁ +
    (u * a + v * c + w * b) * C₂
sourcePullback a b c A C₁ C₂ u v w =
  solve 9 (λ a b c A B C u v w →
    ((u :* ((b :* A) :+ (c :* B) :+ (a :* C))) :+
     (v :* ((b :* B) :+ (c :* C) :+ (a :* A))) :+
     (w :* ((b :* C) :+ (c :* A) :+ (a :* B))))
    :=
    (((u :* b :+ v :* a :+ w :* c) :* A) :+
     ((u :* c :+ v :* b :+ w :* a) :* B) :+
     ((u :* a :+ v :* c :+ w :* b) :* C))) refl a b c A C₁ C₂ u v w

commonScoreCancels : ∀ g x y → (g + x) - (g + y) ≡ x - y
commonScoreCancels g x y =
  solve 3 (λ g x y → ((g :+ x) :- (g :+ y)) := (x :- y)) refl g x y

-- Actual source FFT unary score is common; this does not establish
-- FP32 equality, learned FFN descent, mixture or arbitrary recurrence.
