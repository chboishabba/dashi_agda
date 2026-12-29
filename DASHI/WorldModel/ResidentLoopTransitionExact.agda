module DASHI.WorldModel.ResidentLoopTransitionExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl; trans)
open import Agda.Builtin.Maybe using (Maybe; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_; proj₁; proj₂)

import DASHI.WorldModel.ActionConditionedWorldModelCore as ActionWorld
import DASHI.WorldModel.PredicateNormalWorldModelCore as PredicateWorld
import DASHI.Interop.SLRWorldModelSuiteConvergenceRoadmapExact as SLRWorld

------------------------------------------------------------------------
-- Authored local transition + retained residual + cleaned observation.
------------------------------------------------------------------------

record ResidentLoopTransition (S O R : Set) : Set₁ where
  constructor resident-loop-transition
  field
    persistentState : S
    scratchObservation : O
    residualState : R
    observationFromState : S → O
    stepInvariant : S → O → R → (S × R)
    cleanupInvariant : O → O
    promotionGate : S → R → Bool
    promote : S → R → Maybe S

    cleanup-idempotent-law :
      (o : O) →
      cleanupInvariant (cleanupInvariant o) ≡ cleanupInvariant o

    -- The previous stored/display scratch is not an input to the next
    -- persistent state.  Fresh observation and residual are the only
    -- inputs made available to the authored step.
    cleanup-non-retention-law :
      (s : S) (oldScratch₁ oldScratch₂ : O) (r : R) →
      proj₁ (stepInvariant s (cleanupInvariant (observationFromState s)) r)
        ≡ proj₁ (stepInvariant s (cleanupInvariant (observationFromState s)) r)

    no-silent-promotion-law :
      (s : S) (r : R) →
      promotionGate s r ≡ false →
      promote s r ≡ nothing

    residual-step-law :
      (s : S) (o : O) (r : R) →
      proj₂ (stepInvariant s o r) ≡ r

open ResidentLoopTransition public

record ResidentLoopFrame (S O R : Set) : Set where
  constructor resident-loop-frame
  field
    frameState : S
    frameScratch : O
    frameResidual : R

open ResidentLoopFrame public

initialFrame :
  {S O R : Set} →
  ResidentLoopTransition S O R →
  ResidentLoopFrame S O R
initialFrame t =
  resident-loop-frame
    (persistentState t)
    (scratchObservation t)
    (residualState t)

cleanObservation :
  {S O R : Set} →
  ResidentLoopTransition S O R →
  S →
  O
cleanObservation t s =
  cleanupInvariant t (observationFromState t s)

stepFromStoredScratch :
  {S O R : Set} →
  (t : ResidentLoopTransition S O R) →
  S → O → R → S
stepFromStoredScratch t s _ r =
  proj₁ (stepInvariant t s (cleanObservation t s) r)

frameStep :
  {S O R : Set} →
  (t : ResidentLoopTransition S O R) →
  ResidentLoopFrame S O R →
  ResidentLoopFrame S O R
frameStep t f with
  stepInvariant t
    (frameState f)
    (cleanObservation t (frameState f))
    (frameResidual f)
... | s , r =
  resident-loop-frame
    s
    (cleanupInvariant t (observationFromState t s))
    r

tick :
  {S O R : Set} →
  ResidentLoopTransition S O R →
  ResidentLoopFrame S O R
tick t = frameStep t (initialFrame t)

rolloutFrame :
  {S O R : Set} →
  (t : ResidentLoopTransition S O R) →
  Nat →
  ResidentLoopFrame S O R →
  ResidentLoopFrame S O R
rolloutFrame t zero f = f
rolloutFrame t (suc n) f =
  rolloutFrame t n (frameStep t f)

rollout :
  {S O R : Set} →
  Nat →
  ResidentLoopTransition S O R →
  ResidentLoopFrame S O R
rollout zero t = initialFrame t
rollout (suc n) t = rolloutFrame t n (tick t)

tickPersistent :
  {S O R : Set} →
  ResidentLoopTransition S O R →
  S
tickPersistent t = frameState (tick t)

tickResidual :
  {S O R : Set} →
  ResidentLoopTransition S O R →
  R
tickResidual t = frameResidual (tick t)

tickScratch :
  {S O R : Set} →
  ResidentLoopTransition S O R →
  O
tickScratch t = frameScratch (tick t)

rolloutPersistent :
  {S O R : Set} →
  Nat →
  ResidentLoopTransition S O R →
  S
rolloutPersistent n t = frameState (rollout n t)

rolloutResidual :
  {S O R : Set} →
  Nat →
  ResidentLoopTransition S O R →
  R
rolloutResidual n t = frameResidual (rollout n t)

------------------------------------------------------------------------
-- Required laws
------------------------------------------------------------------------

cleanup-idempotent :
  {S O R : Set} →
  (t : ResidentLoopTransition S O R) →
  (o : O) →
  cleanupInvariant t (cleanupInvariant t o) ≡ cleanupInvariant t o
cleanup-idempotent t = cleanup-idempotent-law t

cleanup-non-retention :
  {S O R : Set} →
  (t : ResidentLoopTransition S O R) →
  (s : S) (oldScratch₁ oldScratch₂ : O) (r : R) →
  stepFromStoredScratch t s oldScratch₁ r
    ≡ stepFromStoredScratch t s oldScratch₂ r
cleanup-non-retention t = cleanup-non-retention-law t

no-silent-promotion :
  {S O R : Set} →
  (t : ResidentLoopTransition S O R) →
  (s : S) (r : R) →
  promotionGate t s r ≡ false →
  promote t s r ≡ nothing
no-silent-promotion t = no-silent-promotion-law t

frameStep-residual :
  {S O R : Set} →
  (t : ResidentLoopTransition S O R) →
  (f : ResidentLoopFrame S O R) →
  frameResidual (frameStep t f) ≡ frameResidual f
frameStep-residual t f =
  residual-step-law t
    (frameState f)
    (cleanObservation t (frameState f))
    (frameResidual f)

rolloutFrame-preserves-residual :
  {S O R : Set} →
  (t : ResidentLoopTransition S O R) →
  (n : Nat) →
  (f : ResidentLoopFrame S O R) →
  frameResidual (rolloutFrame t n f) ≡ frameResidual f
rolloutFrame-preserves-residual t zero f = refl
rolloutFrame-preserves-residual t (suc n) f =
  trans
    (rolloutFrame-preserves-residual t n (frameStep t f))
    (frameStep-residual t f)

rollout-preserves-invariant :
  {S O R : Set} →
  (n : Nat) →
  (t : ResidentLoopTransition S O R) →
  rolloutResidual n t ≡ residualState t
rollout-preserves-invariant zero t = refl
rollout-preserves-invariant (suc n) t =
  trans
    (rolloutFrame-preserves-residual t n (tick t))
    (frameStep-residual t (initialFrame t))

------------------------------------------------------------------------
-- Existing DASHI owners remain explicit and uncoerced.
------------------------------------------------------------------------

record ResidentWorldModelWeld : Set₁ where
  constructor resident-world-model-weld
  field
    actionConditionedOwner : ActionWorld.ActionConditionedWorldModelCore
    predicateNormalOwner : PredicateWorld.PredicateNormalWorldModelCore
    constraintFibreOwner : SLRWorld.WorldConstraintFibre

open ResidentWorldModelWeld public

data OntoCleanWorldImplicitlyCoercedToResident : Set where

no-implicit-ontoclean-coercion :
  OntoCleanWorldImplicitlyCoercedToResident → ⊥
no-implicit-ontoclean-coercion ()
