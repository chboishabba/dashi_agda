module DASHI.Geometry.SeaMeInItRemeshWorkExact where

open import DASHI.Core.Prelude
import DASHI.Core.ObserverIncomparabilityTypedJoinExact as Join
import DASHI.Core.ObserverRefinementLatticeExact as Obs

-- JMD / DASHI integration. Classical common refinement and adjoint
-- work transport are prior art. The joint address does not identify
-- the two carriers or assert that every observation is invertible.
commonAddress : ∀ {X A B : Set}
  (source : X → A) (target : X → B) →
  Join.LeastTypedObservationJoin source target
commonAddress = Join.canonicalLeastTypedObservationJoin

addressRefinement : ∀ {X A B C : Set}
  (source : X → A) (target : X → B) (fine : X → C) →
  Obs.Refines source fine → Obs.Refines target fine →
  Obs.Refines (Obs.pairObserver source target) fine
addressRefinement = Join.jointLeastCommonRefinement

-- Concrete nonnegative finite three-corner work identity. Rational/
-- signed real arithmetic and moving-normal differentiation are separate
-- analytic producers; this is not a proof of the floating FEM kernel.
weightedPoint : Nat → Nat → Nat → Nat → Nat → Nat → Nat
weightedPoint a b c x y z = a * x + (b * y + c * z)

threeCornerWork :
  (q a b c x y z : Nat) →
  q * weightedPoint a b c x y z ≡
  weightedPoint (q * a) (q * b) (q * c) x y z
threeCornerWork q a b c x y z =
  trans (*-distribˡ-+ q (a * x) (b * y + c * z))
    (cong₂ _+_ (sym (*-assoc q a x))
      (trans (*-distribˡ-+ q (b * y) (c * z))
        (cong₂ _+_ (sym (*-assoc q b y)) (sym (*-assoc q c z)))))

-- Once the producer pays the actual dual laws, composition requires
-- no additional independence, isometry, or inverse hypothesis.
record WorkDual (V F W G R : Set)
  (pairV : F → V → R) (pairW : G → W → R) : Set where
  field
    tangent : V → W
    pullback : G → F
    work : (g : G) (v : V) → pairW g (tangent v) ≡ pairV (pullback g) v

open WorkDual public

composeWork : ∀ {V F W G U H R : Set}
  {pv : F → V → R} {pw : G → W → R} {pu : H → U → R} →
  WorkDual V F W G R pv pw → WorkDual W G U H R pw pu →
  WorkDual V F U H R pv pu
composeWork a b = record
  { tangent = λ v → tangent b (tangent a v)
  ; pullback = λ h → pullback a (pullback b h)
  ; work = λ h v → trans (work b h (tangent a v)) (work a (pullback b h) v)
  }

-- Two source fields can agree at the coarse observer and differ on
-- fine material detail. A reverse projection is not thereby an inverse.
data Detail : Set where
  flat ridge : Detail

coarse : Detail → Nat
coarse _ = 1

fine : Detail → Nat
fine flat = 0
fine ridge = 2

coarseDoesNotRecover : (r : Nat → Detail) →
  ((x : Detail) → r (coarse x) ≡ x) → ⊥
coarseDoesNotRecover r law with trans (sym (law flat)) (law ridge)
... | ()


-- Split material load numerators. The weights may be actual reference
-- area shares after a common denominator is retained. A repeated source
-- load on every duplicate would violate this conservation law.
record AreaShare : Set where
  constructor share
  field
    weight : Nat
    displacement : Nat

open AreaShare

weightSum : List AreaShare → Nat
weightSum [] = 0
weightSum (s ∷ ss) = weight s + weightSum ss

weightedDisplacement : List AreaShare → Nat
weightedDisplacement [] = 0
weightedDisplacement (s ∷ ss) = weight s * displacement s + weightedDisplacement ss

splitWorkNumerator : Nat → List AreaShare → Nat
splitWorkNumerator q [] = 0
splitWorkNumerator q (s ∷ ss) =
  (q * weight s) * displacement s + splitWorkNumerator q ss

splitWorkExact : (q : Nat) (ss : List AreaShare) →
  q * weightedDisplacement ss ≡ splitWorkNumerator q ss
splitWorkExact q [] = *-zeroʳ q
splitWorkExact q (s ∷ ss) =
  trans (*-distribˡ-+ q (weight s * displacement s) (weightedDisplacement ss))
    (cong₂ _+_ (sym (*-assoc q (weight s) (displacement s))) (splitWorkExact q ss))

splitLoadNumerator : Nat → List AreaShare → Nat
splitLoadNumerator q [] = 0
splitLoadNumerator q (s ∷ ss) = q * weight s + splitLoadNumerator q ss

splitLoadConservation : (q : Nat) (ss : List AreaShare) →
  splitLoadNumerator q ss ≡ q * weightSum ss
splitLoadConservation q [] = sym (*-zeroʳ q)
splitLoadConservation q (s ∷ ss) =
  trans (cong (q * weight s +_) (splitLoadConservation q ss))
    (sym (*-distribˡ-+ q (weight s) (weightSum ss)))

-- When the actual shares sum to the declared denominator, the whole
-- original integrated load is conserved in that denominator.
normalizedSplitLoad : (q den : Nat) (ss : List AreaShare) →
  weightSum ss ≡ den → splitLoadNumerator q ss ≡ q * den
normalizedSplitLoad q den ss eq =
  trans (splitLoadConservation q ss) (cong (q *_) eq)

-- Mean readback is not a hard peak observer: the same weighted
-- numerator can hide a hot split side even with equal area shares.
uniformSplitMean : weightedDisplacement (share 1 2 ∷ share 1 2 ∷ []) ≡
  weightedDisplacement (share 1 1 ∷ share 1 3 ∷ [])
uniformSplitMean = refl

splitHotSideExceeds : 2 < displacement (share 1 3)
splitHotSideExceeds = s≤s (s≤s (s≤s z≤n))


-- Positive normalized interpolation preserves a pointwise cap.
-- Common denominator retained; no division or floating predicates.
data BoundedShares (cap : Nat) : List AreaShare → Set where
  noShares : BoundedShares cap []
  boundedShare : ∀ {s ss} → displacement s ≤ cap →
    BoundedShares cap ss → BoundedShares cap (s ∷ ss)

weightedCap : (cap : Nat) (ss : List AreaShare) →
  BoundedShares cap ss → weightedDisplacement ss ≤ splitLoadNumerator cap ss
weightedCap cap [] noShares = z≤n
weightedCap cap (s ∷ ss) (boundedShare p ps) =
  +-mono-≤
    (subst (λ n → weight s * displacement s ≤ n)
      (*-comm (weight s) cap) (*-mono-≤ ≤-refl p))
    (weightedCap cap ss ps)

normalizedWeightedCap : (cap den : Nat) (ss : List AreaShare) →
  BoundedShares cap ss → weightSum ss ≡ den →
  weightedDisplacement ss ≤ cap * den
normalizedWeightedCap cap den ss p eq =
  subst (λ n → weightedDisplacement ss ≤ n)
    (normalizedSplitLoad cap den ss eq) (weightedCap cap ss p)

-- Opposite diagonal triangulations of one square, with the SAME four
-- nodal heights (0,0,2,0). At the crossing the two affine interpolants
-- use different pairs. Denominator 2 is common.
diagonalCentreNumerator : Nat → Nat → Nat
diagonalCentreNumerator a b = a + b

oppositeDiagonalCentreLoss :
  diagonalCentreNumerator 0 2 ≡ diagonalCentreNumerator 0 0 → ⊥
oppositeDiagonalCentreLoss ()

-- Hence nodal agreement alone cannot pay the common-overlay residual.
-- The numerical producer checks every actual overlay polygon vertex;
-- the real-vector norm bound then follows by convexity on that cell.
