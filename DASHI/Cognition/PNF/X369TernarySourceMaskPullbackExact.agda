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
import Base369 as Base
import DASHI.Foundations.Base369TriTruthField as F3
open import Relation.Binary.PropositionalEquality using (cong; trans)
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

-- Arithmetic residue chart, distinct from semantic TriTruth encoding.
residue : S.SSPTrit → Base.TriTruth
residue S.sspNegOne = Base.tri-high
residue S.sspZero = Base.tri-low
residue S.sspPosOne = Base.tri-mid

unresidue : Base.TriTruth → S.SSPTrit
unresidue Base.tri-low = S.sspZero
unresidue Base.tri-mid = S.sspPosOne
unresidue Base.tri-high = S.sspNegOne

negative : S.SSPTrit → ℤ
negative x = support x - positive x

vacancy : S.SSPTrit → ℤ
vacancy x = (+ 1) - support x

addMaskValue : S.SSPTrit → S.SSPTrit → ℤ
addMaskValue x y =
  (positive x * vacancy y + vacancy x * positive y + negative x * negative y) -
  (negative x * vacancy y + vacancy x * negative y + positive x * positive y)

addMaskCorrect : ∀ x y → addMaskValue x y ≡ value (unresidue (F3.triAdd (residue x) (residue y)))
addMaskCorrect S.sspNegOne S.sspNegOne = refl
addMaskCorrect S.sspNegOne S.sspZero = refl
addMaskCorrect S.sspNegOne S.sspPosOne = refl
addMaskCorrect S.sspZero S.sspNegOne = refl
addMaskCorrect S.sspZero S.sspZero = refl
addMaskCorrect S.sspZero S.sspPosOne = refl
addMaskCorrect S.sspPosOne S.sspNegOne = refl
addMaskCorrect S.sspPosOne S.sspZero = refl
addMaskCorrect S.sspPosOne S.sspPosOne = refl

mulMaskCorrect : ∀ x y → signedLane x y ≡ value (unresidue (F3.triMul (residue x) (residue y)))
mulMaskCorrect S.sspNegOne S.sspNegOne = refl
mulMaskCorrect S.sspNegOne S.sspZero = refl
mulMaskCorrect S.sspNegOne S.sspPosOne = refl
mulMaskCorrect S.sspZero S.sspNegOne = refl
mulMaskCorrect S.sspZero S.sspZero = refl
mulMaskCorrect S.sspZero S.sspPosOne = refl
mulMaskCorrect S.sspPosOne S.sspNegOne = refl
mulMaskCorrect S.sspPosOne S.sspZero = refl
mulMaskCorrect S.sspPosOne S.sspPosOne = refl

-- One actual carry step. Euclidean division supplies c+t=r+2q.
-- Lean mirror supplies the scan and remainder bounds.
carryReassociate : ∀ (R P c t : ℤ) → (R + P * c) + P * t ≡ R + P * (c + t)
carryReassociate R P c t =
  solve 4 (λ R P c t → ((R :+ P :* c) :+ P :* t) := (R :+ P :* (c :+ t))) refl R P c t

carrySplit : ∀ (R P r q : ℤ) → R + P * (r + (+ 2) * q) ≡ (R + P * r) + ((+ 2) * P) * q
carrySplit R P r q =
  solve 4 (λ R P r q → (R :+ P :* (r :+ con (+ 2) :* q)) := ((R :+ P :* r) :+ (con (+ 2) :* P) :* q)) refl R P r q

carryStepInvariant : ∀ (R P c t r q : ℤ) → c + t ≡ r + (+ 2) * q →
  (R + P * c) + P * t ≡ (R + P * r) + ((+ 2) * P) * q
carryStepInvariant R P c t r q eq =
  trans (carryReassociate R P c t)
    (trans (cong (λ n → R + P * n) eq) (carrySplit R P r q))
