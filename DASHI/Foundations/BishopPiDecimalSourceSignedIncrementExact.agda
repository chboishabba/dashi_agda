module DASHI.Foundations.BishopPiDecimalSourceSignedIncrementExact where

-- Source-written, kernel pending. Use the literal signed Chudnovsky
-- prefix and the existing dyadic root refinement. No new pi real.
open import Agda.Builtin.Nat using (Nat; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Data.Nat.Base using (_^_)
import Data.Nat.Properties as NP
import Data.Integer.Base as Z
open import Data.Integer using (ℤ)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.BishopChudnovskyIndexedEdgeAlgebraExact as E
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.BishopChudnovskyAdaptiveDyadicWindowExact as A
import DASHI.Mathematics.NumberTheory.FiniteNatFloorSquareRootExact as F
import DASHI.Foundations.BishopChudnovskyWidthReflectionExact as V
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as Carry

-- The bit is the actual comparison in doubleFloorBit, not an arbitrary
-- phase selection. Retain the zero bit, too.
rootBit : Nat → Nat
rootBit b with (suc (2 * A.root b) * suc (2 * A.root b)) NP.≤? (4 * A.target b)
... | yes _ = 1
... | no _ = 0

rootBitRead : ∀ b → F.doubleFloorBit (A.target b) (A.root b) ≡
  rootBit b + 2 * A.root b
rootBitRead b with (suc (2 * A.root b) * suc (2 * A.root b)) NP.≤? (4 * A.target b)
... | yes _ = refl
... | no _ = refl

rootRead : ∀ b → A.root (suc b) ≡ rootBit b + 2 * A.root b
rootRead b = trans (sym (A.rootStep b)) (rootBitRead b)

-- Work in signed integers. The unordered corner K*r*Q/(s*T)
-- uses the literal original raw nonempty prefix; it is not necessarily
-- the lower bracket until the existing sorted high/low owner is used.
K : ℤ
K = Z.+_ 426880

rawN rawD : Nat → Nat → ℤ
rawN b n = Z._*_ (Z._*_ K (Z.+_ (A.root b))) (E.Q n)
rawD b n = Z._*_ (Z.+_ (A.scale b)) (E.T n)

-- Retain the root and signed alternating source contributions on
-- opposite sides of one group-completion equality:
-- N' D + 2 K s r Q delta = N D' + K s bit Q q T.
-- The equality does not require positivity or division.
incrementAlgebra : ∀ s r bit q Q T delta →
  let N = Z._*_ (Z._*_ K r) Q
      D = Z._*_ s T
      N′ = Z._*_ (Z._*_ K (Z._+_ bit (Z._*_ (Z.+_ 2) r))) (Z._*_ Q q)
      D′ = Z._*_ (Z._*_ (Z.+_ 2) s) (Z._+_ (Z._*_ T q) delta)
      rootFlux = Z._*_ (Z._*_ (Z._*_ (Z._*_ (Z._*_ K s) bit) Q) q) T
      seriesFlux = Z._*_ (Z._*_ (Z._*_ (Z._*_ (Z._*_ (Z.+_ 2) K) s) r) Q) delta
  in Z._+_ (Z._*_ N′ D) seriesFlux ≡ Z._+_ (Z._*_ N D′) rootFlux
incrementAlgebra s r bit q Q T delta =
  solve 7 (λ s r b q Q T d →
    ((con K :* (b :+ con (Z.+_ 2) :* r)) :* (Q :* q)) :* (s :* T)
      :+ (con (Z.+_ 2) :* con K :* s :* r :* Q :* d)
    := ((con K :* r) :* Q) :* ((con (Z.+_ 2) :* s) :* (T :* q :+ d))
      :+ (con K :* s :* b :* Q :* q :* T))
    refl s r bit q Q T delta

rootFlux seriesFlux : Nat → Nat → ℤ
rootFlux b n =
  Z._*_ (Z._*_ (Z._*_ (Z._*_ (Z._*_ K (Z.+_ (A.scale b)))
    (Z.+_ (rootBit b))) (E.Q n)) (CH.sourceQ n)) (E.T n)
seriesFlux b n =
  Z._*_ (Z._*_ (Z._*_ (Z._*_ (Z._*_ (Z.+_ 2) K)
    (Z.+_ (A.scale b))) (Z.+_ (A.root b))) (E.Q n)) (E.delta n)

rawCrossIncrement : ∀ b n →
  Z._+_ (Z._*_ (rawN (suc b) (suc n)) (rawD b n)) (seriesFlux b n) ≡
  Z._+_ (Z._*_ (rawN b n) (rawD (suc b) (suc n))) (rootFlux b n)
rawCrossIncrement b n
  rewrite rootRead b | E.prefixQStep n | E.prefixTStep n =
  incrementAlgebra (Z.+_ (A.scale b)) (Z.+_ (A.root b))
    (Z.+_ (rootBit b)) (CH.sourceQ n) (E.Q n) (E.T n) (E.delta n)

-- The raw corner agrees with the actual positive source view
-- before sorting. This is exactly the existing sourceView witness.
rawNumView : ∀ b n →
  rawN b (suc n) ≡ Z.+_ (Carry.lowerA (A.root b) (V.View.value (V.sourceView n)))
rawNumView b n rewrite V.View.denEq (V.sourceView n) = refl

rawDenView : ∀ b n sp → A.scale b ≡ suc sp →
  rawD b (suc n) ≡ Z.+_ (suc (Carry.lowerDPred sp (V.View.value (V.sourceView n))))
rawDenView b n sp se
  rewrite V.View.numEq (V.sourceView n) | se | Carry.lowerDIsActual sp (V.View.value (V.sourceView n)) = refl


-- The complete Euclidean state is the signed cross observation.
-- Keep both quotient and remainder, including an exact zero remainder.
open import Data.Integer using () renaming (_+_ to _+Z_; _*_ to _*Z_)

carryMass : Nat → Nat → Nat → ℤ
carryMass a d j =
  Z.+_ (Carry.residual a d j) +Z
    Z.+_ (Carry.prefix a d j) *Z Z.+_ (suc d)

carryMassRead : ∀ a d j → carryMass a d j ≡ Z.+_ (10 ^ j) *Z Z.+_ a
carryMassRead a d j =
  trans (cong Z.+_ (sym (Carry.decompose (Carry.scaleNumerator a j) d)))
    (cong Z.+_ (Carry.scaleNumeratorPower a j))

-- This lemma transports a signed cross equality through multiplication
-- by the common decimal scale. Both fluxes are kept separately.
scaledCross : ∀ B a D a′ D′ series root →
  a′ *Z D +Z series ≡ a *Z D′ +Z root →
  (B *Z a′) *Z D +Z B *Z series ≡ (B *Z a) *Z D′ +Z B *Z root
scaledCross B a D a′ D′ series root eq =
  trans
    (solve 4 (λ b a d s → (b :* a) :* d :+ b :* s
      := b :* (a :* d :+ s)) refl B a′ D series)
    (trans (cong (B *Z_) eq)
      (solve 4 (λ b a d r → b :* (a :* d :+ r)
        := (b :* a) :* d :+ b :* r) refl B a D′ root))

-- General exact signed cross in terms of the retained quotient/remainder
-- states. This is an identity, not a bound on the flux.
carryCross : ∀ a d a′ d′ j (series root : ℤ) →
  Z.+_ a′ *Z Z.+_ (suc d) +Z series ≡
    Z.+_ a *Z Z.+_ (suc d′) +Z root →
  carryMass a′ d′ j *Z Z.+_ (suc d) +Z Z.+_ (10 ^ j) *Z series ≡
    carryMass a d j *Z Z.+_ (suc d′) +Z Z.+_ (10 ^ j) *Z root
carryCross a d a′ d′ j series root eq
  rewrite carryMassRead a′ d′ j | carryMassRead a d j =
  scaledCross (Z.+_ (10 ^ j)) (Z.+_ a) (Z.+_ (suc d))
    (Z.+_ a′) (Z.+_ (suc d′)) series root eq

-- Actual source corners at consecutive root and factorial depths.
-- Positive view is inherited from the original P,Q,T owner; no
-- independently selected numerator/denominator is admitted.
module Actual (b n sp sp′ : Nat)
    (se : A.scale b ≡ suc sp)
    (se′ : A.scale (suc b) ≡ suc sp′) where

  v = V.View.value (V.sourceView n)
  v′ = V.View.value (V.sourceView (suc n))

  a = Carry.lowerA (A.root b) v
  d = Carry.lowerDPred sp v
  a′ = Carry.lowerA (A.root (suc b)) v′
  d′ = Carry.lowerDPred sp′ v′

  sourceCross :
    Z.+_ a′ *Z Z.+_ (suc d) +Z seriesFlux b (suc n) ≡
    Z.+_ a *Z Z.+_ (suc d′) +Z rootFlux b (suc n)
  sourceCross =
    subst (λ x → x ≡ Z.+_ a *Z Z.+_ (suc d′) +Z rootFlux b (suc n))
      (cong (λ x → x +Z seriesFlux b (suc n))
        (cong₂ _*Z_ (rawNumView (suc b) (suc n)) (rawDenView b n sp se)))
      (subst (λ y → rawN (suc b) (suc (suc n)) *Z rawD b (suc n)
        +Z seriesFlux b (suc n) ≡ y)
        (cong (λ x → x +Z rootFlux b (suc n))
          (cong₂ _*Z_ (rawNumView b n) (rawDenView (suc b) (suc n) sp′ se′)))
        (rawCrossIncrement b (suc n)))

  actualCarryCross : ∀ j →
    carryMass a′ d′ j *Z Z.+_ (suc d) +Z Z.+_ (10 ^ j) *Z seriesFlux b (suc n) ≡
    carryMass a d j *Z Z.+_ (suc d′) +Z Z.+_ (10 ^ j) *Z rootFlux b (suc n)
  actualCarryCross j =
    carryCross a d a′ d′ j (seriesFlux b (suc n)) (rootFlux b (suc n)) sourceCross
