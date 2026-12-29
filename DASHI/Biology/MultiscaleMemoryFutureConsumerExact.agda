module DASHI.Biology.MultiscaleMemoryFutureConsumerExact where

open import DASHI.Core.Prelude
import DASHI.Core.GenericFuturePartitionRefinementExact as Future
import DASHI.Core.ConsumerFamilyRefinementKernelExact as Family
import DASHI.Core.IntersectionalNonFactorability as NF

-- Reuse the existing future partition and consumer family. Stable depth
-- equivalence pays every finite continuation of the declared action
-- alphabet; it does not pay other actions, unmodeled stochastic laws or
-- an unbounded physical source.
module StableMemory
  {State Action Observation : Set}
  (observe : State → Observation)
  (step : Action → State → State)
  (depth : Nat)
  (stable : Future.StableAt depth observe step) where

  Related : State → State → Set
  Related = Future.RefinesToDepth depth observe step

  now : (d : Nat) {x y : State} →
    Future.RefinesToDepth d observe step x y → observe x ≡ observe y
  now zero r = r
  now (suc d) r = proj₁ r

  advance : {x y : State} → Related x y →
    (a : Action) → Related (step a x) (step a y)
  advance r a = proj₂ (Future.forwardStable stable r) a

  allFiniteConsumers : (word : List Action) {x y : State} →
    Related x y →
    observe (Future.run step word x) ≡ observe (Future.run step word y)
  allFiniteConsumers [] r = now depth r
  allFiniteConsumers (a ∷ rest) r = allFiniteConsumers rest (advance r a)

  continuationFamily : Family.ConsumerFamily State (List Action)
  continuationFamily = Family.consumer-family
    (λ _ → Observation)
    (λ word x → observe (Future.run step word x))

  -- The reverse test: a witnessed future collision obstructs every
  -- recharting of the erased observation; a repair must add information.
  fromFailedContinuation : {Code : Set} {encode : State → Code} →
    (word : List Action) →
    NF.NonFactorabilityWitness encode
      (λ x → observe (Future.run step word x)) →
    Family.FamilyCollision encode continuationFamily
  fromFailedContinuation word w = Family.family-collision word w

-- Conductance/current collision: two balanced synaptic channels can have
-- zero net rest current, but nonzero total shunt. For the held-conductance
-- implicit unit step (v+u)/(2+q), v=0,u=4, threshold=2:
-- q=0 -> 2 fires; q=2 -> 1 does not. This is an exact finite separating
-- specimen, not the continuous shadow integrator or actual fly physiology.
module ShuntCollision where
  data Balance : Set where
    silent balanced : Balance

  currentAtRest : Balance → Nat
  currentAtRest silent = zero
  currentAtRest balanced = zero

  shunt : Balance → Nat
  shunt silent = zero
  shunt balanced = 2

  leq : Nat → Nat → Bool
  leq zero n = true
  leq (suc m) zero = false
  leq (suc m) (suc n) = leq m n

  fires : Balance → Bool
  fires x = leq (2 * (2 + shunt x)) 4

  silentFires : fires silent ≡ true
  silentFires = refl

  balancedDoesNotFire : fires balanced ≡ false
  balancedDoesNotFire = refl

  different : fires silent ≡ fires balanced → ⊥
  different ()

  collision : NF.NonFactorabilityWitness currentAtRest fires
  collision = NF.nonFactorabilityWitness silent balanced refl different

  currentCannotRecover : NF.FactorsThrough currentAtRest fires → ⊥
  currentCannotRecover = NF.witnessRulesOutEveryFlatFactorisation collision

  family : Family.ConsumerFamily Balance Bool
  family = Family.consumer-family (λ _ → Bool) (λ _ → fires)

  failed : Family.FamilyCollision currentAtRest family
  failed = Family.family-collision true collision

  -- Retaining Balance pays the lost conductance distinction and retains
  -- the old zero-current observer. This is the actual finite repair.
  repair : Family.ConsumerFamilyRepair currentAtRest family failed
  repair = Family.consumer-family-repair
    Balance (λ x → x)
    (NF.factorsThrough currentAtRest (λ _ → refl))
    (NF.factorsThrough fires (λ _ → refl))


-- Actual existing finite owner witnesses, not new domain ontologies.
import DASHI.Biology.Physical.DevelopmentalHiddenStateFutureDefectExact as Development
import DASHI.Biology.Levin.WaveInterferenceRecruitmentExact as Wave
import DASHI.Cognition.PNF.FullLearningStateFutureQuotientExact as Learning
import DASHI.Cognition.PNF.OrientedZeroFutureQuotientExact as Zero
import DASHI.Cognition.PNF.OrientedZeroCanonicalPartitionPresentationExact as ZeroPartition

developmentCollision : NF.NonFactorabilityWitness
  Development.morphologyProjection
  (λ x → Development.morphologyProjection (Development.developmentalTransition x))
developmentCollision = NF.nonFactorabilityWitness
  Development.leftState Development.rightState
  Development.samePresentMorphology Development.futureMorphologiesDiffer

learningCollision : NF.NonFactorabilityWitness Learning.visibleModel
  (λ x → Learning.visibleModel (Learning.update Learning.commonBatch x))
learningCollision = NF.nonFactorabilityWitness
  Learning.leftLearner Learning.rightLearner Learning.sameWeightsNow
  Learning.sameBatchDifferentLearningFuture

-- Same individual amplitude is insufficient for the joint wave consumer.
waveMagnitudeOnly : Wave.RelativePhase → Nat
waveMagnitudeOnly _ = Wave.one

waveRecruitment : Wave.RelativePhase → Bool
waveRecruitment phase = Wave.nonzeroRecruit (Wave.combinedAmplitude Wave.one phase)

waveCollision : NF.NonFactorabilityWitness waveMagnitudeOnly waveRecruitment
waveCollision = NF.nonFactorabilityWitness Wave.inPhase Wave.antiPhase
  refl Wave.phaseDifferenceChangesRecruitment

orientedZeroCollision : NF.NonFactorabilityWitness Zero.scalar
  (λ x → Zero.scalar (Zero.waveStep x))
orientedZeroCollision = NF.nonFactorabilityWitness
  Zero.negativeZero Zero.positiveZero
  Zero.zeroFibreCollapsesOrientation Zero.zeroOrientationChangesNextScalar

-- The canonical abstract future realization is already compiled; no need
-- to rebuild its four-state quotient as a competing memory algebra.
module AbstractWave = StableMemory Zero.scalar ZeroPartition.step 1
  ZeroPartition.orientedZeroStableAtDepthOne


-- TOE residual action is safe to quotient only when it preserves the
-- actual fixed intervention operators as well as the present observer.
-- A reindexing that transports the intervention is a different statement.
import DASHI.Core.ResidualSymmetryCollisionFibreExact as Symmetry
import DASHI.Core.ConsumerRelativeReductionKernelExact as Reduction

module FixedInterventionOrbit
  {State Group Action Observation : Set}
  (action : Symmetry.InvertibleSymmetryAction State Group)
  (observe : State → Observation)
  (step : Action → State → State)
  (preserving : Symmetry.ObserverPreservingSymmetry action observe)
  (commuting : Symmetry.CommutingWithFamily action step) where

  orbitReduction : Group → Reduction.ConsumerRelativeReduction State Action Observation
  orbitReduction g = record
    { Reduced = State
    ; encode = Symmetry.act action g
    ; fineStep = step
    ; reducedStep = step
    ; fineObserve = observe
    ; reducedObserve = observe
    ; stepCommutes = λ a x → sym (commuting g a x)
    ; observationFactors = λ x → sym (Symmetry.observationInvariant preserving g x)
    }

  runCommutes : (g : Group) (word : List Action) (x : State) →
    Future.run step word (Symmetry.act action g x) ≡
    Symmetry.act action g (Future.run step word x)
  runCommutes g word x = sym (Reduction.runCommutes (orbitReduction g) word x)

  orbitPaysFuture : (g : Group) (word : List Action) (x : State) →
    observe (Future.run step word (Symmetry.act action g x)) ≡
    observe (Future.run step word x)
  orbitPaysFuture g word x =
    sym (Reduction.consumerFuturePreserved (orbitReduction g) word x)

-- Actual source rechart: the action word must be transported too.
-- No surjectivity of an arbitrary projection or equality of carriers is
-- inferred from this one direction.
module TransportedIntervention
  {X Y A B O : Set}
  (encode : X → Y) (port : A → B)
  (fx : A → X → X) (fy : B → Y → Y)
  (ox : X → O) (oy : Y → O)
  (stepSquare : ∀ a x → encode (fx a x) ≡ fy (port a) (encode x))
  (readSquare : ∀ x → ox x ≡ oy (encode x)) where

  wordMap : List A → List B
  wordMap [] = []
  wordMap (a ∷ rest) = port a ∷ wordMap rest

  portReduction : Reduction.ConsumerRelativeReduction X A O
  portReduction = record
    { Reduced = Y
    ; encode = encode
    ; fineStep = fx
    ; reducedStep = λ a → fy (port a)
    ; fineObserve = ox
    ; reducedObserve = oy
    ; stepCommutes = stepSquare
    ; observationFactors = readSquare
    }

  mappedRun : ∀ word y →
    Future.run (λ a → fy (port a)) word y ≡ Future.run fy (wordMap word) y
  mappedRun [] y = refl
  mappedRun (a ∷ rest) y = mappedRun rest (fy (port a) y)

  runSquare : ∀ word x →
    encode (Future.run fx word x) ≡
    Future.run fy (wordMap word) (encode x)
  runSquare word x =
    trans (Reduction.runCommutes portReduction word x) (mappedRun word (encode x))

  readFuture : ∀ word x →
    ox (Future.run fx word x) ≡
    oy (Future.run fy (wordMap word) (encode x))
  readFuture word x =
    trans (Reduction.consumerFuturePreserved portReduction word x)
      (cong oy (mappedRun word (encode x)))

-- Phase is a collision fibre, but a fixed readout can distinguish its
-- two points. Reuse the already inhabited wave witness above.
phaseSector : Symmetry.ResidualSectorWitness waveMagnitudeOnly waveRecruitment
phaseSector = Symmetry.residualSectorWitness Wave.inPhase Wave.antiPhase
  refl Wave.phaseDifferenceChangesRecruitment
