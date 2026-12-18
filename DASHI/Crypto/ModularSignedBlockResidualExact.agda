module DASHI.Crypto.ModularSignedBlockResidualExact where

-- Paper 9 donor: BishopPiDecimalOrbitResidualExact, #1546,
-- 7521898fcc4a0aa135a7e278550cadce28ff8c85, blob 9655f146809a60b2bf82d88b911ccbc004b03236.
-- Re-express the same signed identity on a common nonnegative offset chart.
-- RH donor: ConsumerIndexedResidualRefinementExact.
-- All concrete modular objects below are the EXISTING Z/5 lab, not a new field.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Nat.Base using (_≤_; z≤n; s≤s)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; subst)
import Data.Nat.Properties as NP
import DASHI.Core.FiniteProjectedKernelDiscrepancyExact as Gap
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.Crypto.FiniteMLWEVectorLabExact as Lab

-- Natural equality of the two sides after cross-adding negative terms:
-- k(c-t) = (kc-C)+(C-kt). No truncated subtraction.
signedBlockBalance : ∀ k c C t →
  k * c + (C + k * t) ≡ k * t + (k * c + C)
signedBlockBalance k c C t =
  solve 4 (λ k c C t → (k :* c) :+ (C :+ (k :* t))
    := (k :* t) :+ ((k :* c) :+ C)) refl k c C t

gapDirected : ∀ a b →
  (a ≤ b + Gap.natAbsDiff a b) × (b ≤ a + Gap.natAbsDiff a b)
gapDirected zero b = z≤n , NP.≤-refl
gapDirected (suc a) zero = NP.≤-refl , z≤n
gapDirected (suc a) (suc b) with gapDirected a b
... | l , r = s≤s l , s≤s r

gapBound : ∀ a b e → a ≤ b + e → b ≤ a + e → Gap.natAbsDiff a b ≤ e
gapBound zero b e l r = r
gapBound (suc a) zero e l r = l
gapBound (suc a) (suc b) e (s≤s l) (s≤s r) = gapBound a b e l r

gapTriangle : ∀ a b c →
  Gap.natAbsDiff a c ≤ Gap.natAbsDiff a b + Gap.natAbsDiff b c
gapTriangle a b c =
  let
    d = Gap.natAbsDiff a b
    e = Gap.natAbsDiff b c
    ac : a ≤ c + (d + e)
    ac = subst (a ≤_)
      (solve 3 (λ c d e → (c :+ e) :+ d := c :+ (d :+ e)) refl c d e)
      (NP.≤-trans (proj₁ (gapDirected a b))
        (NP.+-mono-≤ (proj₁ (gapDirected b c)) NP.≤-refl))
    ca : c ≤ a + (d + e)
    ca = subst (c ≤_)
      (solve 3 (λ a d e → (a :+ d) :+ e := a :+ (d :+ e)) refl a d e)
      (NP.≤-trans (proj₂ (gapDirected b c))
        (NP.+-mono-≤ (proj₂ (gapDirected a b)) NP.≤-refl))
  in gapBound a c (d + e) ac ca

gapRightZero : ∀ a → Gap.natAbsDiff a zero ≡ a
gapRightZero zero = refl
gapRightZero (suc a) = refl

gapShift : ∀ d a b → Gap.natAbsDiff (d + a) (d + b) ≡ Gap.natAbsDiff a b
gapShift zero a b = refl
gapShift (suc d) a b = gapShift d a b

scaleGap : ∀ k a b →
  Gap.natAbsDiff (k * a) (k * b) ≡ k * Gap.natAbsDiff a b
scaleGap k zero b rewrite NP.*-zeroʳ k = refl
scaleGap k (suc a) zero rewrite NP.*-zeroʳ k | gapRightZero (k * suc a) = refl
scaleGap k (suc a) (suc b)
  rewrite NP.*-suc k a | NP.*-suc k b
        | gapShift k (k * a) (k * b) | scaleGap k a b = refl

scaledBlockBound : ∀ k c C t →
  k * Gap.natAbsDiff c t ≤
    Gap.natAbsDiff (k * c) C + Gap.natAbsDiff C (k * t)
scaledBlockBound k c C t =
  subst (λ n → n ≤ Gap.natAbsDiff (k * c) C + Gap.natAbsDiff C (k * t))
    (scaleGap k c t) (gapTriangle (k * c) C (k * t))

-- code r = centered representative(r)+2.
-- The shared +2 offset cancels in every signed difference above.
code : Lab.Z5 → Nat
code Lab.z0 = 2
code Lab.z1 = 3
code Lab.z2 = 4
code Lab.z3 = 0
code Lab.z4 = 1

codeInjective : ∀ {a b} → code a ≡ code b → a ≡ b
codeInjective {Lab.z0} {Lab.z0} refl = refl
codeInjective {Lab.z0} {Lab.z1} ()
codeInjective {Lab.z0} {Lab.z2} ()
codeInjective {Lab.z0} {Lab.z3} ()
codeInjective {Lab.z0} {Lab.z4} ()
codeInjective {Lab.z1} {Lab.z0} ()
codeInjective {Lab.z1} {Lab.z1} refl = refl
codeInjective {Lab.z1} {Lab.z2} ()
codeInjective {Lab.z1} {Lab.z3} ()
codeInjective {Lab.z1} {Lab.z4} ()
codeInjective {Lab.z2} {Lab.z0} ()
codeInjective {Lab.z2} {Lab.z1} ()
codeInjective {Lab.z2} {Lab.z2} refl = refl
codeInjective {Lab.z2} {Lab.z3} ()
codeInjective {Lab.z2} {Lab.z4} ()
codeInjective {Lab.z3} {Lab.z0} ()
codeInjective {Lab.z3} {Lab.z1} ()
codeInjective {Lab.z3} {Lab.z2} ()
codeInjective {Lab.z3} {Lab.z3} refl = refl
codeInjective {Lab.z3} {Lab.z4} ()
codeInjective {Lab.z4} {Lab.z0} ()
codeInjective {Lab.z4} {Lab.z1} ()
codeInjective {Lab.z4} {Lab.z2} ()
codeInjective {Lab.z4} {Lab.z3} ()
codeInjective {Lab.z4} {Lab.z4} refl = refl

blockSize : List Lab.Z5 → Nat
blockSize [] = 0
blockSize (_ ∷ xs) = suc (blockSize xs)

blockMass : List Lab.Z5 → Nat
blockMass [] = 0
blockMass (x ∷ xs) = code x + blockMass xs

blockBound : ∀ xs r t →
  blockSize xs * Gap.natAbsDiff (code r) (code t) ≤
    Gap.natAbsDiff (blockSize xs * code r) (blockMass xs)
    + Gap.natAbsDiff (blockMass xs) (blockSize xs * code t)
blockBound xs r t =
  scaledBlockBound (blockSize xs) (code r) (blockMass xs) (code t)

-- Literal centred-lift wrap: r(a)+r(b)=r(a+b mod 5)+5*w.
-- The three constructors encode w=-1,0,+1 without signed Nat truncation.
data Wrap (a b : Lab.Z5) : Set where
  negativeWrap : code a + code b + 5 ≡ code (Lab.add5 a b) + 2 → Wrap a b
  noWrap : code a + code b ≡ code (Lab.add5 a b) + 2 → Wrap a b
  positiveWrap : code a + code b ≡ code (Lab.add5 a b) + 2 + 5 → Wrap a b

wrapWitness : ∀ a b → Wrap a b
wrapWitness Lab.z0 Lab.z0 = noWrap refl
wrapWitness Lab.z0 Lab.z1 = noWrap refl
wrapWitness Lab.z0 Lab.z2 = noWrap refl
wrapWitness Lab.z0 Lab.z3 = noWrap refl
wrapWitness Lab.z0 Lab.z4 = noWrap refl
wrapWitness Lab.z1 Lab.z0 = noWrap refl
wrapWitness Lab.z1 Lab.z1 = noWrap refl
wrapWitness Lab.z1 Lab.z2 = positiveWrap refl
wrapWitness Lab.z1 Lab.z3 = noWrap refl
wrapWitness Lab.z1 Lab.z4 = noWrap refl
wrapWitness Lab.z2 Lab.z0 = noWrap refl
wrapWitness Lab.z2 Lab.z1 = positiveWrap refl
wrapWitness Lab.z2 Lab.z2 = positiveWrap refl
wrapWitness Lab.z2 Lab.z3 = noWrap refl
wrapWitness Lab.z2 Lab.z4 = noWrap refl
wrapWitness Lab.z3 Lab.z0 = noWrap refl
wrapWitness Lab.z3 Lab.z1 = noWrap refl
wrapWitness Lab.z3 Lab.z2 = noWrap refl
wrapWitness Lab.z3 Lab.z3 = negativeWrap refl
wrapWitness Lab.z3 Lab.z4 = negativeWrap refl
wrapWitness Lab.z4 Lab.z0 = noWrap refl
wrapWitness Lab.z4 Lab.z1 = noWrap refl
wrapWitness Lab.z4 Lab.z2 = noWrap refl
wrapWitness Lab.z4 Lab.z3 = negativeWrap refl
wrapWitness Lab.z4 Lab.z4 = noWrap refl

errorBlock : Lab.Error2 → List Lab.Z5
errorBlock e = Lab.e0 e ∷ Lab.e1 e ∷ []

errorMass : Lab.Error2 → Nat
errorMass e = code (Lab.e0 e) + code (Lab.e1 e)

errorMassIsBlockMass : ∀ e → blockMass (errorBlock e) ≡ errorMass e
errorMassIsBlockMass e rewrite NP.+-identityʳ (code (Lab.e1 e)) = refl

errorFirst : Lab.Error2 → Nat
errorFirst e = code (Lab.e0 e)

modularMass : Lab.Error2 → Lab.Z5
modularMass e = Lab.add5 (Lab.e0 e) (Lab.e1 e)

-- Same actual candidate residual as the existing lab, no substitute map.
candidateFirstBound : ∀ p s t →
  blockSize (errorBlock (Lab.candidateResidual p s)) *
    Gap.natAbsDiff (errorFirst (Lab.candidateResidual p s)) (code t) ≤
  Gap.natAbsDiff (blockSize (errorBlock (Lab.candidateResidual p s)) *
    errorFirst (Lab.candidateResidual p s)) (blockMass (errorBlock (Lab.candidateResidual p s))) +
  Gap.natAbsDiff (blockMass (errorBlock (Lab.candidateResidual p s)))
    (blockSize (errorBlock (Lab.candidateResidual p s)) * code t)
candidateFirstBound p s t =
  blockBound (errorBlock (Lab.candidateResidual p s))
    (Lab.e0 (Lab.candidateResidual p s)) t

-- Coarse block mass is not enough for a local residual consumer.
localDifferent : errorFirst Lab.e01 ≡ errorFirst Lab.e10 → ⊥
localDifferent ()

massCollision : R.ConsumerRelevantCollision errorMass errorFirst
massCollision = R.consumer-relevant-collision Lab.e01 Lab.e10 refl localDifferent

massInsufficient : R.ConsumerSufficient errorMass errorFirst → ⊥
massInsufficient = R.coarseCollisionBlocksSufficiency massCollision

jointObserver : Lab.Error2 → Nat × Nat
jointObserver = O.pairObserver errorMass errorFirst

jointSeparates : O.Separating jointObserver
jointSeparates (Lab.error2 a b) (Lab.error2 c d) eq
  with codeInjective {a} {c} (cong proj₂ eq)
... | refl = cong (Lab.error2 a)
  (codeInjective (NP.+-cancelˡ-≡ (code a) (cong proj₁ eq)))

jointSufficient : ∀ {Outcome : Set} (consumer : Lab.Error2 → Outcome) →
  R.ConsumerSufficient jointObserver consumer
jointSufficient consumer =
  R.separatingObserverIsSufficientForEveryConsumer jointSeparates consumer

localRepair : R.ResidualRepair errorMass errorFirst errorFirst
localRepair = R.residual-repair (jointSufficient errorFirst)

-- Wrap erasure is independently consumer-relevant. Centred sums 4 and -1
-- are distinct, but both have modular sum 4.
wrapLeft wrapRight : Lab.Error2
wrapLeft = Lab.error2 Lab.z2 Lab.z2
wrapRight = Lab.error2 Lab.z4 Lab.z0

wrapMassDifferent : errorMass wrapLeft ≡ errorMass wrapRight → ⊥
wrapMassDifferent ()

wrapCollision : R.ConsumerRelevantCollision modularMass errorMass
wrapCollision = R.consumer-relevant-collision wrapLeft wrapRight refl wrapMassDifferent

modularMassInsufficient : R.ConsumerSufficient modularMass errorMass → ⊥
modularMassInsufficient = R.coarseCollisionBlocksSufficiency wrapCollision
