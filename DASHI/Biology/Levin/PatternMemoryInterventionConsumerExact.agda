module DASHI.Biology.Levin.PatternMemoryInterventionConsumerExact where

-- Original PatternMemoryCore, with a consumer of the actual triggered
-- readout. A present-body observation is not automatically sufficient
-- for latent goal or post-intervention morphology.
open import Agda.Primitive using (lzero)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Biology.Levin.PatternMemoryCore as L
import DASHI.Core.ConsumerDescentMinimalObserverExact as C
import DASHI.Core.ObserverFactorizedRefinementExact as F

System : Set₁
System = L.PatternMemorySystem {lzero} {lzero} {lzero} {lzero} {lzero}

goal : (s : System) → L.State s → L.Goal s
goal s x = L.decodeGoal s (L.voltage s x)

goalFactorsVoltage : (s : System) → C.FactorsThrough (L.voltage s) (goal s)
goalFactorsVoltage s = F.factorizedRefinement (L.decodeGoal s) (λ x → refl)

response : (s : System) → L.Perturbation s → L.State s → L.Morphology s
response s p x = L.body s (L.repairStep s (L.perturb s p x))

-- A witness supplied by the original intervention owner directly
-- certifies the *original* goal at the actual repair response.
triggerRealisesGoal : (s : System) (w : L.TriggeredReadoutWitness s) →
  L.satisfies s
    (response s (L.TriggeredReadoutWitness.trigger w) (L.TriggeredReadoutWitness.state w))
    (goal s (L.TriggeredReadoutWitness.state w)) ≡ true
triggerRealisesGoal s w =
  trans
    (cong (λ x → L.satisfies s (L.body s x) (goal s (L.TriggeredReadoutWitness.state w)))
      (sym (L.TriggeredReadoutWitness.isRepairReadout w)))
    (L.TriggeredReadoutWitness.decodedGoalIsRealised w)

bodyCannotRecoverGoal : (s : System) (x y : L.State s) →
  L.body s x ≡ L.body s y → (goal s x ≡ goal s y → ⊥) →
  C.FactorsThrough (L.body s) (goal s) → ⊥
bodyCannotRecoverGoal s x y same different =
  C.nonDescentWitnessBlocksFactorization
    (C.consumerNonDescentWitness x y same different)

bodyCannotRecoverTriggeredResponse : (s : System) (p : L.Perturbation s)
  (x y : L.State s) →
  L.body s x ≡ L.body s y →
  (response s p x ≡ response s p y → ⊥) →
  C.FactorsThrough (L.body s) (response s p) → ⊥
bodyCannotRecoverTriggeredResponse s p x y same different =
  C.nonDescentWitnessBlocksFactorization
    (C.consumerNonDescentWitness x y same different)
