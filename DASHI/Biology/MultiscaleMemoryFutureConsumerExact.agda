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
  allFiniteConsumers (a ∷ as) r = allFiniteConsumers as (advance r a)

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
