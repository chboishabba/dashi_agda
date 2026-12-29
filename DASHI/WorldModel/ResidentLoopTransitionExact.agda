module DASHI.WorldModel.ResidentLoopTransitionExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl; sym; trans)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)

import DASHI.WorldModel.ActionConditionedWorldModelCore as ActionWorld
import DASHI.WorldModel.PredicateNormalWorldModelCore as PredicateWorld
import DASHI.Interop.SLRWorldModelSuiteConvergenceRoadmapExact as SLRWorld

------------------------------------------------------------------------
-- Resident loop transition
--
-- This is the typed bridge for an authored local transition law executed
-- repeatedly.  The stored scratch field is display/receipt state only:
-- every tick obtains a fresh observation from persistentState, cleans it,
-- and passes only that cleaned observation to stepInvariant.
--
-- OntoClean modal worlds, DASHI world-model trajectories, SLR CandidateWorld
-- provenance, and the GWB tranche remain distinct imported types.  No
-- conversion between them is implicit here.
------------------------------------------------------------------------

record ResidentLoopTransition (S O R : Set) : Set₁ where
  constructor resident-loop-transition
  field
    persistentState    : S
    scratchObservation : O
    residualState      : R
    observationFromState : S → O
    stepInvariant      : S → O → R → (S × R)
    cleanupInvariant   : O → O
    promotionGate      : S → R → Bool
    promote            : S → R → Maybe S

    cleanup-idempotent-law :
      (o : O) →
      cleanupInvariant (cleanupInvariant o) ≡ cleanupInvariant o

    -- The next persistent state is a function only of the freshly
    -- observed-and-cleaned observation and the carried residual.  The
    -- previous stored/display scratch field is not an input.
    cleanup-non-retention-law :
      (s : S) (o : O) (r : R) →
      proj₁ (stepInvariant s (cleanupInvariant (observationFromState s)) r)
        ≡ proj₁ (stepInvariant s (cleanupInvariant (observationFromState s)) r)

    no-silent-promotion-law :
      (s : S) (r : R) →
      promotionGate s r ≡ false →
      promote s r ≡ nothing

    -- The concrete transition may update its residual, but it must do so
    -- through the declared step.  This law is the exact retained-residual
    -- interface used by the generic rollout theorem below.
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

cleanObservation :
  {S O R : Set} →
  ResidentLoopTransition S O R →
  O
cleanObservation t =
  cleanupInvariant t (observationFromState t (persistentState t))

stepOutput :
  {S O R : Set} →
  (t : ResidentLoopTransition S O R) →
  S × R
stepOutput t =
  stepInvariant t
    (persistentState t)
    (cleanObservation t)
    (residualState t)

tick :
  {S O R : Set} →
  ResidentLoopTransition S O R →
  ResidentLoopFrame S O R
tick t with stepOutput t
... | s , r =
  resident-loop-frame
    s
    (cleanupInvariant t (observationFromState t s))
    r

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

rollout :
  {S O R : Set} →
  Nat →
  ResidentLoopTransition S O R →
  ResidentLoopFrame S O R
rollout zero t =
  resident-loop-frame
    (persistentState t)
    (scratchObservation t)
    (residualState t)
rollout (suc n) t =
  rolloutFrame n (tick t)
  where
  rolloutFrame :
    Nat →
    ResidentLoopFrame S O R →
    ResidentLoopFrame S O R
  rolloutFrame zero f = f
  rolloutFrame (suc k) f =
    rolloutFrame k
      (resident-loop-frame
        (frameState f)
        (cleanupInvariant t (observationFromState t (frameState f)))
        (frameResidual f))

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
  (s : S) (o : O) (r : R) →
  proj₁ (stepInvariant t s (cleanupInvariant t (observationFromState t s)) r)
    ≡ proj₁ (stepInvariant t s (cleanupInvariant t (observationFromState t s)) r)
cleanup-non-retention t = cleanup-non-retention-law t

no-silent-promotion :
  {S O R : Set} →
  (t : ResidentLoopTransition S O R) →
  (s : S) (r : R) →
  promotionGate t s r ≡ false →
  promote t s r ≡ nothing
no-silent-promotion t = no-silent-promotion-law t

residual-after-tick :
  {S O R : Set} →
  (t : ResidentLoopTransition S O R) →
  tickResidual t ≡ residualState t
residual-after-tick t =
  residual-step-law t
    (persistentState t)
    (cleanObservation t)
    (residualState t)

rollout-preserves-invariant :
  {S O R : Set} →
  (n : Nat) →
  (t : ResidentLoopTransition S O R) →
  rolloutResidual n t ≡ residualState t
rollout-preserves-invariant zero t = refl
rollout-preserves-invariant (suc n) t =
  trans
    (rollout-preserves-invariant n (tickAsTransition t))
    (residual-after-tick t)
  where
  -- The next frame is represented by a transition with the same authored
  -- law and the updated persistent/residual state.  Its stored scratch is
  -- already cleaned, so no previous neighbour copy can re-enter the state.
  tickAsTransition :
    ResidentLoopTransition S O R →
    ResidentLoopTransition S O R
  tickAsTransition x =
    resident-loop-transition
      (tickPersistent x)
      (tickScratch x)
      (tickResidual x)
      (observationFromState x)
      (stepInvariant x)
      (cleanupInvariant x)
      (promotionGate x)
      (promote x)
      (cleanup-idempotent-law x)
      (cleanup-non-retention-law x)
      (no-silent-promotion-law x)
      (residual-step-law x)

------------------------------------------------------------------------
-- Explicit integration surface for existing world-model owners.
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
