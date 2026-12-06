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
