module DASHI.Cognition.PNF.X369EndpointAvailabilityPriorExact where

-- DASHI extension of existing OODA, world model and consumer descent.
-- Original Leech-LILA: Anatolii Kornienko (10.5281/zenodo.18784424).
-- No new semantics, action executor, empirical corpus or probability theorem.
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
import DASHI.Core.HistoryIndexedProofExperimentActionLoopExact as Loop
import DASHI.Core.SequentialRelationalExperimentPlannerExact as Plan
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.WorldModel.PredicateNormalWorldModelCore as World

-- A candidate probability/latent is not a new move kind, nor a proof.
-- Reuse the existing move and planner; the score can be discarded.
record AdvisoryMove (f : Loop.LiveResidualFibre) (Prior : Set) : Set₁ where
  field
    candidate : Loop.CandidateMove f
    advisory : Prior

forgetPrior : ∀ {f Prior} → AdvisoryMove f Prior → Loop.CandidateMove f
forgetPrior = AdvisoryMove.candidate

-- An actual certified plan closes the endpoint for every realizable
-- branch, independently of what the predictive prior thinks.
record AdvisoryPlan {H E O C : Set}
    (system : Plan.RelationalExperimentSystem H E O)
    (consume : H → C) (live : H → Set) (Prior : Set) : Set₂ where
  field
    certified : Plan.CertifiedSequentialRelationalPlan system consume live
    advisory : Prior

forgetPlan : ∀ {H E O C Prior : Set}
    {system : Plan.RelationalExperimentSystem H E O}
    {consume : H → C} {live : H → Set} →
    AdvisoryPlan system consume live Prior →
    Plan.CertifiedSequentialRelationalPlan system consume live
forgetPlan = AdvisoryPlan.certified

-- Same corpus prior can occur in two physical worlds with different
-- endpoint observations. The prior is therefore not a sufficient
-- observer for actual current sky colour, even if perfectly calibrated.
data SkyWorld : Set where
  blue grey : SkyWorld

publicPrior : SkyWorld → Bool
publicPrior blue = true
publicPrior grey = true

skyRead : SkyWorld → Bool
skyRead blue = true
skyRead grey = false

priorNotSufficient : D.FibreConstantFor publicPrior skyRead → ⊥
priorNotSufficient sufficient with sufficient blue grey refl
... | ()

-- A model-supplied proposal boundary stays independent of a new score.
-- No source, sensor or physical action is authorized by a green latent.
proposalBoundaryUnchanged :
  (model : World.PredicateNormalWorldModelCore)
  (observation : World.Observation model) →
  World.PredicateNormalProposalBoundary model observation →
  (Prior : Set) → Prior →
  World.PredicateNormalProposalBoundary model observation
proposalBoundaryUnchanged model observation boundary Prior score = boundary
