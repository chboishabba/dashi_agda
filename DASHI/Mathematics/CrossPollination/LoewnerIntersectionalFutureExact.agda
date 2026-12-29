module DASHI.Mathematics.CrossPollination.LoewnerIntersectionalFutureExact where

-- JMD / DASHI. Crenshaw (1989, 1991) supplies conceptual intersectionality
-- prior art, not a theorem about Loewner flows. Theodosiadis (2024) supplies
-- analytic flow prior art. Reuse the original mathematical completeness,
-- recharting, contextual and consumer-indexed repair owners.

open import DASHI.Core.Prelude using
  (_≡_; refl; cong; sym; trans; ⊥; _×_; _,_; proj₁; proj₂; []; _∷_; ⊤; tt)
import DASHI.Core.IntersectionalNonFactorability as I
import DASHI.Core.FactorisationSpineCrosswalkExact as Spine
import DASHI.Core.ObserverFactorizedRefinementExact as Factor
import DASHI.Core.TopDownObservationCalculusExact as Top
import DASHI.Analysis.PickoverAnalyticJHistoricalPhaseConsumerExact as Pi
import DASHI.Foundations.BishopPowerSeriesElementaryBridgeExact as Elementary
import DASHI.Analysis.BishopComplexSeriesConvergenceExact as Complex
import Real as Real
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.FactorsThroughCompletenessExact as F
import DASHI.Core.QueryFactorisationSufficiency as Q
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as P
import DASHI.Mathematics.CrossPollination.BasrakPolySignThreeExact as A
import DASHI.Mathematics.CrossPollination.LoewnerPleccativeResidualExact as L

-- The original witness simultaneously defeats all three existing
-- factorization/completeness interfaces, not three new notions.
intersectionalCollision : I.NonFactorabilityWitness P.coarse L.antiFuture
intersectionalCollision = Spine.nonDescentToNonFactorability L.antiCollision

noRechart : ∀ {S : Set} (r : E.Eisenstein → S) →
  I.FactorsThrough (λ x → r (P.coarse x)) L.antiFuture → ⊥
noRechart r = I.rechartingCannotRecoverErasedPhenomenon r intersectionalCollision

notPartitionComplete : F.PartitionComplete P.coarse A.anti → ⊥
notPartitionComplete complete = D.nonDescentWitnessBlocksSufficiency
  L.antiCollision (F.completeToKernel P.coarse A.anti complete)

notQueryFactor : Q.FactorsThrough (F.stepQuestions P.coarse A.anti) P.coarse tt → ⊥
notQueryFactor factor = notPartitionComplete (F.factorsToComplete P.coarse A.anti factor)

collision : R.ConsumerRelevantCollision P.coarse L.antiFuture
collision = R.consumer-relevant-collision
  (D.left L.antiCollision) (D.right L.antiCollision)
  (D.sameSurface L.antiCollision) (D.differentOutcome L.antiCollision)

-- Original positive identity factor, via the canonical crosswalk.
antipodalIdentityFactor : D.FactorsThrough
  (O.pairObserver P.coarse L.antiFuture) (λ x → x)
antipodalIdentityFactor = Spine.queryFactorsToFactorized A.identityFactorsThroughAntipodes

antiPairSeparating : O.Separating (O.pairObserver P.coarse L.antiFuture)
antiPairSeparating = D.factorsThroughImpliesFibreConstant
  antipodalIdentityFactor

antiPairRepair : R.ResidualRepair P.coarse L.antiFuture L.antiFuture
antiPairRepair = R.residual-repair
  (R.separatingObserverIsSufficientForEveryConsumer antiPairSeparating L.antiFuture)

strictAntiPair : O.StrictRefinement P.coarse (O.pairObserver P.coarse L.antiFuture)
strictAntiPair = R.consumerRelevantResidualGivesStrictRefinement collision antiPairRepair

-- Every observer sufficient for BOTH actual queries is separating.
-- This is a minimality theorem in the original information order.
module TwoQuery {X O₀ O₁ : Set} (c : X → O₀) (d : X → O₁)
    (separating : O.Separating (O.pairObserver c d)) where

  necessary : ∀ {S : Set} (p : X → S) →
    D.ConsumerSufficient p c → D.ConsumerSufficient p d →
    O.Separating p
  necessary p sc sd x y same =
    separating x y (R.pairEquality (sc x y same) (sd x y same))

  sufficient : ∀ {S : Set} (p : X → S) →
    O.Separating p → D.ConsumerSufficient p c × D.ConsumerSufficient p d
  sufficient p sep =
    R.separatingObserverIsSufficientForEveryConsumer sep c ,
    R.separatingObserverIsSufficientForEveryConsumer sep d

module AntipodalMinimum = TwoQuery P.coarse L.antiFuture antiPairSeparating

-- Context-profile equality collapses to original carrier equality when
-- the admitted operation family includes antipode. No funext needed.
module ContextMinimum {U B : Set} (un : U → E.Eisenstein → E.Eisenstein)
    (bin : B → E.Eisenstein → E.Eisenstein) (half : U)
    (halfLaw : ∀ x → un half x ≡ A.anti x) where
  module C = F.ContextQueries P.coarse un bin

  contextSeparating : ∀ x y → C.C.ContextEq x y → x ≡ y
  contextSeparating x y agree =
    antiPairSeparating x y
      (R.pairEquality (agree [])
        (trans (sym (cong P.coarse (halfLaw x)))
          (trans (agree (C.C.unary half ∷ []))
                 (cong P.coarse (halfLaw y)))))

  everyContextSufficientSeparates : ∀ {S : Set} (p : E.Eisenstein → S) →
    Q.StaticSufficient C.questions p → O.Separating p
  everyContextSufficientSeparates p suff x y same =
    contextSeparating x y (C.sufficientToContextEq p suff x y same)

-- A general future readout family. For actual Loewner, analytic proof of
-- pair separation on a neighbourhood and eventual entry is a separate
-- producer. A globally defined chart is not assumed.
module Future {X Time Obs : Set} (observe : X → Obs)
    (flow : Time → X → X) (combine : Time → Time → Time)
    (compose : ∀ s t x → flow s (flow t x) ≡ flow (combine s t) x) where

  readout : Time → X → Obs
  readout t x = observe (flow t x)

  SameFuture : X → X → Set
  SameFuture x y = ∀ t → readout t x ≡ readout t y

  futureStable : ∀ {x y} → SameFuture x y → ∀ t →
    SameFuture (flow t x) (flow t y)
  futureStable {x} {y} same t s =
    trans (cong observe (compose s t x))
      (trans (same (combine s t)) (sym (cong observe (compose s t y))))

  twoTimesComplete : (s t : Time) →
    O.Separating (O.pairObserver (readout s) (readout t)) →
    ∀ x y → SameFuture x y → x ≡ y
  twoTimesComplete s t sep x y same =
    sep x y (R.pairEquality (same s) (same t))

  -- Finite pair queries after a common entry time are enough on any
  -- domain where evolution is injective. Here good is a predicate,
  -- avoiding a fake global inverse on the whole physical plane.
  eventualTwoTimesComplete : (s t : Time) (good : X → Set) →
    (∀ x y → good x → good y →
      readout s x ≡ readout s y → readout t x ≡ readout t y → x ≡ y) →
    (∀ u x y → flow u x ≡ flow u y → x ≡ y) →
    ∀ x y u → good (flow u x) → good (flow u y) →
    SameFuture x y → x ≡ y
  eventualTwoTimesComplete s t good local inject x y u gx gy same =
    inject u x y (local (flow u x) (flow u y) gx gy
      (futureStable same u s) (futureStable same u t))

-- E8-compatible actor seam: commuting actions preserve the observation
-- kernel forever, so iterating these actors cannot recover discarded
-- phase information. This is intentionally general; the E8 sibling's
-- actorSquare is the concrete address-level producer.
module CommutingActor {X Y Action : Set} (project : X → Y)
    (fine : Action → X → X) (coarse : Action → Y → Y)
    (square : ∀ a x → project (fine a x) ≡ coarse a (project x)) where

  preservesCollision : ∀ a x y → project x ≡ project y →
    project (fine a x) ≡ project (fine a y)
  preservesCollision a x y same =
    trans (square a x) (trans (cong (coarse a) same) (sym (square a y)))


-- Consumer sufficiency is not the same thing as an operation descent law.
-- Retain the original positive antipodal factor and compose, rather than
-- rebuilding a separate decoder for each consumer.
everyConsumerFactorsThroughAntipodes :
  ∀ {Y : Set} (f : E.Eisenstein → Y) →
  D.FactorsThrough (O.pairObserver P.coarse L.antiFuture) f
everyConsumerFactorsThroughAntipodes f =
  Factor.factorizedRefinement
    (λ p → f (Factor.factor antipodalIdentityFactor p))
    (λ x → cong f (Factor.factorizes antipodalIdentityFactor x))

antiOperationCannotDescend : Top.OperationDescendsThrough P.coarse A.anti → ⊥
antiOperationCannotDescend op = D.nonDescentWitnessBlocksSufficiency
  L.antiCollision (Top.operationDescentPreservesOneStepObservationEquality op)

-- The actual existing Bishop analytic phase producer pays the positive
-- sine consumer, without treating phase as the full lifted angle.
actualSineFactorsThroughPhase :
  (ds : Elementary.BishopElementaryPowerSeriesData) →
  D.FactorsThrough (Pi.actualTrigPhaseObserver ds) (Elementary.bishopSin ds)
actualSineFactorsThroughPhase ds =
  Factor.factorizedRefinement Complex.im
    (λ x → sym (Pi.realSineReadoutIsActualBishopSin ds x))

actualPhaseSufficientForSine :
  (ds : Elementary.BishopElementaryPowerSeriesData) →
  D.ConsumerSufficient (Pi.actualTrigPhaseObserver ds) (Elementary.bishopSin ds)
actualPhaseSufficientForSine ds = Pi.actualPhaseEqualityDeterminesSine ds

-- Once two time probes reconstruct the admitted state, every selected
-- terminal query has a constructive factor map, not just fibre constancy.
module RecoveredPair {X A B : Set} (p : X → A) (q : X → B)
    (decode : A × B → X)
    (readback : ∀ x → decode (O.pairObserver p q x) ≡ x) where

  identityFactor : D.FactorsThrough (O.pairObserver p q) (λ x → x)
  identityFactor = Factor.factorizedRefinement decode (λ x → sym (readback x))

  allFactors : ∀ {Y : Set} (consumer : X → Y) →
    D.FactorsThrough (O.pairObserver p q) consumer
  allFactors consumer = Factor.factorizedRefinement
    (λ code → consumer (decode code))
    (λ x → cong consumer (sym (readback x)))
