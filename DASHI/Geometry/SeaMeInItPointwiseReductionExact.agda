module DASHI.Geometry.SeaMeInItPointwiseReductionExact where

open import DASHI.Core.Prelude
import Data.Nat as N
import DASHI.Geometry.AdaptiveWearableCompilerExact as W
import DASHI.Core.ConsumerDescentMinimalObserverExact as C
import DASHI.Geometry.SeaMeInItMaterialFibreExact as M
import DASHI.Geometry.SeaMeInItMorphologyHyperfabricExact as H
import DASHI.Core.TypedEvidenceDependencyExact as E

-- Exact finite numerator/denominator semantics. Pose identity and weights
-- remain separate from the scalar field; no invented empirical probability.
record WeightedROM (Pose Site : Set) : Set₁ where
  field
    empirical : W.EmpiricalROMField Pose Site
    weight : Pose → Nat

open WeightedROM public

numerator : ∀ {Pose Site} → WeightedROM Pose Site → Site → Nat
numerator f = W.romSumOver
  (λ pose site → N._*_ (weight f pose) (W.value (empirical f) pose site))
  (W.poses (empirical f))

denominator : ∀ {Pose Site} → WeightedROM Pose Site → Site → Nat
denominator f = W.romSumOver (λ pose _ → weight f pose)
  (W.poses (empirical f))

-- Reverse readout: ordered pointwise terms, not an aggregate masquerading
-- as an inverse. No claim that the sum identifies an individual movement.
contributions : ∀ {Pose Site} →
  (Pose → Nat) → (Pose → Site → Nat) → List Pose → Site → List (Pose × Nat)
contributions w v [] p = []
contributions w v (q ∷ qs) p =
  (q , N._*_ (w q) (v q p)) ∷ contributions w v qs p

sumTerms : ∀ {Pose : Set} → List (Pose × Nat) → Nat
sumTerms [] = 0
sumTerms ((q , x) ∷ xs) = N._+_ x (sumTerms xs)

termsReconstruct : ∀ {Pose Site}
  (w : Pose → Nat) (v : Pose → Site → Nat) (qs : List Pose) (p : Site) →
  sumTerms (contributions w v qs p) ≡
  W.romSumOver (λ q s → N._*_ (w q) (v q s)) qs p
termsReconstruct w v [] p = refl
termsReconstruct w v (q ∷ qs) p =
  cong (N._+_ (N._*_ (w q) (v q p))) (termsReconstruct w v qs p)

-- Exact point pullback along an explicitly established material map.
-- This does not authorize nearest-neighbour acquisition or infer the map.
pullbackCommutes : ∀ {Pose Site Chart : Set}
  (a : Chart → Site) (w : Pose → Nat) (v : Pose → Site → Nat)
  (qs : List Pose) (p : Chart) →
  contributions w (λ q c → v q (a c)) qs p ≡
  contributions w v qs (a p)
pullbackCommutes a w v [] p = refl
pullbackCommutes a w v (q ∷ qs) p =
  cong (λ xs → (q , N._*_ (w q) (v q (a p))) ∷ xs)
    (pullbackCommutes a w v qs p)

composedPullback : ∀ {Pose Site Chart Pattern : Set}
  (a : Chart → Site) (b : Pattern → Chart)
  (w : Pose → Nat) (v : Pose → Site → Nat)
  (qs : List Pose) (p : Pattern) →
  contributions w (λ q z → v q (a (b z))) qs p ≡
  contributions w v qs (a (b p))
composedPullback a b = pullbackCommutes (λ p → a (b p))

-- Coarse sums cannot recover the identity of the demanding movement.
data Allocation : Set where
  reachDominates squatDominates : Allocation

totalDemand : Allocation → Nat
totalDemand _ = 3

reachDemand : Allocation → Nat
reachDemand reachDominates = 2
reachDemand squatDominates = 1

attributionCollision : C.ConsumerNonDescentWitness totalDemand reachDemand
attributionCollision =
  C.consumerNonDescentWitness reachDominates squatDominates refl (λ ())

sumDoesNotDetermineMovement :
  C.ConsumerSufficient totalDemand reachDemand → ⊥
sumDoesNotDetermineMovement =
  C.nonDescentWitnessBlocksSufficiency attributionCollision

-- Exact maximum counterexample: point interpolation and peak selection
-- are not interchangeable. Two poses, two endpoints, doubled midpoint.
-- Endpoint maxima are 2,2; their sum is 4. Each pose midpoint numerator
-- is only 2. Thus the physical sample-wise peak differs from interpolated
-- vertex peaks even on a single edge.
interpolatedPeaks : Nat
interpolatedPeaks = N._+_ (N._⊔_ 2 0) (N._⊔_ 0 2)

peakAfterInterpolation : Nat
peakAfterInterpolation = N._⊔_ (N._+_ 2 0) (N._+_ 0 2)

peakDoesNotCommute : interpolatedPeaks ≡ peakAfterInterpolation → ⊥
peakDoesNotCommute ()

-- Seam selection and material optimization are coupled decisions, not
-- additive movement credits. Keep dependency path and counterfactual
-- objective comparisons distinct from the exact arithmetic above.
designChangeReopens : ∀ {Artifact : Set}
  {depends : Artifact → Artifact → Set} {source field garment : Artifact} →
  E.ChangeInvalidates depends source field →
  E.ChangeInvalidates depends field garment →
  E.ChangeInvalidates depends source garment
designChangeReopens = E.invalidationIsTransitive


-- Finite nonnegative ordered codes: the same source ROM reductions
-- preserve pointwise enclosure. Real/signed interval arithmetic and
-- weighted standard-deviation estimates require their scalar producers.
maxMonotone : ∀ {Pose Site : Set}
  (lower upper : Pose → Site → Nat)
  (bound : (q : Pose) (x : Site) → lower q x ≤ upper q x)
  (qs : List Pose) (x : Site) →
  W.romMaxOver lower qs x ≤ W.romMaxOver upper qs x
maxMonotone lower upper bound [] x = ≤-refl
maxMonotone lower upper bound (q ∷ qs) x =
  ⊔-mono-≤ (bound q x) (maxMonotone lower upper bound qs x)

sumMonotone : ∀ {Pose Site : Set}
  (lower upper : Pose → Site → Nat)
  (bound : (q : Pose) (x : Site) → lower q x ≤ upper q x)
  (qs : List Pose) (x : Site) →
  W.romSumOver lower qs x ≤ W.romSumOver upper qs x
sumMonotone lower upper bound [] x = ≤-refl
sumMonotone lower upper bound (q ∷ qs) x =
  +-mono-≤ (bound q x) (sumMonotone lower upper bound qs x)

weightedSumMonotone : ∀ {Pose Site : Set}
  (w : Pose → Nat) (lower upper : Pose → Site → Nat)
  (bound : (q : Pose) (x : Site) → lower q x ≤ upper q x)
  (qs : List Pose) (x : Site) →
  W.romSumOver (λ q s → w q * lower q s) qs x ≤
  W.romSumOver (λ q s → w q * upper q s) qs x
weightedSumMonotone w lower upper bound =
  sumMonotone (λ q s → w q * lower q s)
    (λ q s → w q * upper q s)
    (λ q s → *-mono-≤ ≤-refl (bound q s))

peakEnclosure : ∀ {Pose Site : Set}
  (lower actual upper : Pose → Site → Nat)
  (lo : (q : Pose) (x : Site) → lower q x ≤ actual q x)
  (hi : (q : Pose) (x : Site) → actual q x ≤ upper q x)
  (qs : List Pose) (x : Site) →
  (W.romMaxOver lower qs x ≤ W.romMaxOver actual qs x) ×
  (W.romMaxOver actual qs x ≤ W.romMaxOver upper qs x)
peakEnclosure lower actual upper lo hi qs x =
  maxMonotone lower actual lo qs x , maxMonotone actual upper hi qs x

weightedEnclosure : ∀ {Pose Site : Set}
  (w : Pose → Nat) (lower actual upper : Pose → Site → Nat)
  (lo : (q : Pose) (x : Site) → lower q x ≤ actual q x)
  (hi : (q : Pose) (x : Site) → actual q x ≤ upper q x)
  (qs : List Pose) (x : Site) →
  (W.romSumOver (λ q s → w q * lower q s) qs x ≤
   W.romSumOver (λ q s → w q * actual q s) qs x) ×
  (W.romSumOver (λ q s → w q * actual q s) qs x ≤
   W.romSumOver (λ q s → w q * upper q s) qs x)
weightedEnclosure w lower actual upper lo hi qs x =
  weightedSumMonotone w lower actual lo qs x ,
  weightedSumMonotone w actual upper hi qs x


-- Hard physical admission is indexed by the original admitted roster,
-- NOT its positive-measure support. This construction does not assume
-- a convergent physical solve exists.
data AllHistories {Pose : Set} (P : Pose → Set) : List Pose → Set where
  empty : AllHistories P []
  retain : ∀ {q qs} → P q → AllHistories P qs → AllHistories P (q ∷ qs)

historyMember : ∀ {Pose : Set} {P : Pose → Set} {q qs} →
  AllHistories P (q ∷ qs) → P q
historyMember (retain proof rest) = proof

historyTail : ∀ {Pose : Set} {P : Pose → Set} {q qs} →
  AllHistories P (q ∷ qs) → AllHistories P qs
historyTail (retain proof rest) = rest

zeroWeightDoesNotDischarge :
  ∀ {Pose : Set} {P : Pose → Set} (w : Pose → Nat) {q qs} →
  w q ≡ 0 → (P q → ⊥) → AllHistories P (q ∷ qs) → ⊥
zeroWeightDoesNotDischarge w eq refusal all = refusal (historyMember all)

-- Consumer/source rechart is exact only with an actual inverse.
-- Use the original per-history contribution pullback, including weights.
historyReadback : ∀ {Pose Site Assembly : Set}
  (toSource : Assembly → Site) (toAssembly : Site → Assembly)
  (inverse : (s : Site) → toSource (toAssembly s) ≡ s)
  (w : Pose → Nat) (v : Pose → Site → Nat)
  (qs : List Pose) (s : Site) →
  contributions w (λ q a → v q (toSource a)) qs (toAssembly s) ≡
  contributions w v qs s
historyReadback toSource toAssembly inverse w v qs s =
  trans (pullbackCommutes toSource w v qs (toAssembly s))
    (cong (contributions w v qs) (inverse s))

-- Explicit counterexample: the weighted numerator is unchanged by
-- a hazardous zero-measure history. Admission must not descend to it.
data HistoryProbe : Set where
  routine exceptional : HistoryProbe

probeWeight : HistoryProbe → Nat
probeWeight routine = 1
probeWeight exceptional = 0

probeDemand : Nat → HistoryProbe → ⊤ → Nat
probeDemand hazard routine _ = 1
probeDemand hazard exceptional _ = hazard

zeroWeightCollision :
  sumTerms (contributions probeWeight (probeDemand 0)
    (routine ∷ exceptional ∷ []) tt) ≡
  sumTerms (contributions probeWeight (probeDemand 9)
    (routine ∷ exceptional ∷ []) tt)
zeroWeightCollision = refl

zeroWeightPeakSeparates :
  W.romMaxOver (probeDemand 0) (routine ∷ exceptional ∷ []) tt ≡
  W.romMaxOver (probeDemand 9) (routine ∷ exceptional ∷ []) tt → ⊥
zeroWeightPeakSeparates ()
