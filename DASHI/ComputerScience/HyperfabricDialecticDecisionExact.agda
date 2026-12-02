module DASHI.ComputerScience.HyperfabricDialecticDecisionExact where

-- Johl Brown discussion direction, 2026-12-01: whole-history network
-- decision with sophontic/geometric argument opposition and trialectics.
-- Reuse DASHI's existing response, backpropagation, semantic-intervention,
-- XY/Z and attached-face owners. Sophontic / Julian D. Michels retains
-- attribution for its paired perturbation/flip-rate methodology; no vendor
-- benchmark or trained action is claimed. Classical logic and invariance
-- are prior art. JMD source attribution remains with the source atlas.
-- This is an agent-assisted DASHI application weld, not a new general
-- opposition theorem or a total halting decider.

open import DASHI.Core.Prelude
import DASHI.Algebra.Trit as T
import DASHI.Core.ArgumentResponseNonGeometricOppositeBidiExact as A
import DASHI.Core.ExperimentalOutcomeOrientationBackpropagationBidiExact as B
import DASHI.Reasoning.SemanticInterventionEquivarianceExact as SI
import DASHI.Reasoning.DialecticXYInteractionZTransportExact as XY
import DASHI.Reasoning.TrialecticBoundaryFaceNonfactorabilityExact as Face
import DASHI.Reasoning.TrialecticAttachedTwoCellExact as Cell
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Core.GovernedIndexedResidualCubeExact as Cube
import DASHI.ComputerScience.HyperfabricNetworkDecidabilityExact as D

attributionRule : String
attributionRule = D.sourceAttributionRule

module Decision (S : Set) (step : S → S) (P : S → Set) (seed : S) where
  module N = D.Network S step

  Observation : Set
  Observation = N.Observation P seed

  readout : Observation → T.Trit
  readout (N.reached _) = T.pos
  readout (N.excluded _) = T.neg
  readout (N.unresolved _ _) = T.zer

  -- A challenge is a request to reopen a typed coordinate. It is not
  -- an operation that changes the actual network verdict.
  record Challenge : Set where
    constructor challenge
    field
      response : A.StructuredResponse
      horizon : Nat

  reopenCoordinate : Challenge → B.ReopenCoordinate
  reopenCoordinate c = A.reopenTarget (Challenge.response c)

  record ChallengedObservation : Set where
    constructor challenged
    field
      original : Observation
      pending : Challenge

  attachChallenge : Observation → Challenge → ChallengedObservation
  attachChallenge = challenged

  challengeRetainsObservation : (o : Observation) (c : Challenge) →
    ChallengedObservation.original (attachChallenge o c) ≡ o
  challengeRetainsObservation o c = refl

  challengeDoesNotFlip : (o : Observation) (c : Challenge) →
    readout (ChallengedObservation.original (attachChallenge o c)) ≡ readout o
  challengeDoesNotFlip o c = refl

  -- A refutation of an alleged witness is not a refutation of existence.
  -- Actual incompatible sound certificates on the same network/target/seed
  -- are contradictory, independently of all geometric orientations.
  soundConflict : N.Reaches P seed → N.Avoids P seed → ⊥
  soundConflict hit avoid = N.avoidsExcludesReach avoid hit

  -- The two independently acquired arguments are not a pair of truth
  -- values. Each may carry finite residual or an actual certificate.
  -- A mediator can accept only a proof-bearing verdict.
  mediate : Observation → Observation → Observation
  mediate (N.reached hit) b = N.reached hit
  mediate (N.excluded avoid) b = N.excluded avoid
  mediate (N.unresolved h miss) (N.reached hit) = N.reached hit
  mediate (N.unresolved h miss) (N.excluded avoid) = N.excluded avoid
  mediate (N.unresolved h miss) (N.unresolved k rest) =
    N.unresolved h miss

  -- Retain both arguments, even when the chosen consumer is closed.
  -- When both are unresolved the readout chooses the first receipt only;
  -- the complete encounter retains the second and does not claim maximal
  -- horizon, automatic synthesis, or sufficiency for future consumers.
  -- The original roles and the interaction position are independent
  -- coordinates supplied by the existing 27-chart, not derived from signs.
  record Encounter : Set where
    constructor encounter
    field
      index : Cube.Index S Nat Nat Nat Nat
      historyMatchesSeed : Cube.Index.history index ≡ seed
      chart : XY.DialecticEncounter27
      first second : Observation
      responsePath : List Challenge
      interaction : Cell.TrialecticAttachedTwoCell

  verdict : Encounter → Observation
  verdict e = mediate (Encounter.first e) (Encounter.second e)

  bothUnresolvedStayUnresolved :
    (h k : Nat) (miss : N.NoHitThrough P seed h)
    (rest : N.NoHitThrough P seed k) →
    readout (mediate (N.unresolved h miss) (N.unresolved k rest)) ≡ T.zer
  bothUnresolvedStayUnresolved h k miss rest = refl

  provedReachSurvivesChallenge : (hit : N.Reaches P seed) (c : Challenge) →
    readout (ChallengedObservation.original
      (attachChallenge (N.reached hit) c)) ≡ T.pos
  provedReachSurvivesChallenge hit c = refl

  provedExclusionSurvivesChallenge : (avoid : N.Avoids P seed) (c : Challenge) →
    readout (ChallengedObservation.original
      (attachChallenge (N.excluded avoid) c)) ≡ T.neg
  provedExclusionSurvivesChallenge avoid c = refl

-- Opposite argument is not antipodal transport. A genuine semantic
-- intervention must pay the existing equivariance and decoder law.
semanticActionFromRepresentation :
  ∀ {X Y Z : Set} {model : X → Y}
    {intervention : SI.SemanticIntervention X Y} →
  SI.RepresentationEquivariance {X} {Y} {Z} model intervention →
  SI.ModelEquivariance model intervention
semanticActionFromRepresentation = SI.representationEquivarianceImpliesModelEquivariance

-- Existing irreducible interaction-face obstruction, used as a consumer
-- contraction veto, not a new trialectic theorem.
boundaryOnlyFailsFaceConsumer :
  Descent.FactorsThrough Cell.attachedBoundaryObserver Cell.attachedFaceConsumer → ⊥
boundaryOnlyFailsFaceConsumer = Cell.attachedFaceDoesNotFactorThroughBoundary

xyOnlyFailsInteraction :
  (choose : XY.DialecticPosition × XY.DialecticPosition → XY.DialecticPosition) →
  ((cell : XY.DialecticEncounter27) →
    choose (XY.xyEncounter cell) ≡ XY.zInteractionPosition cell) → ⊥
xyOnlyFailsInteraction = XY.zCannotBeDerivedFromXYAlone

------------------------------------------------------------------------
-- Concrete counterfactual: two same-length live prefixes can lead to
-- different certified conclusions. A response at the prefix is not a
-- sign inversion, nor does the absence of the target prove exclusion.
------------------------------------------------------------------------

data State : Set where
  initial pending hit blocked : State

advance : State → State
advance initial = pending
advance pending = hit
advance hit = hit
advance blocked = blocked

Target : State → Set
Target s = s ≡ hit

module N = D.Network State advance
module E = Decision State advance Target initial

initialMiss : Target initial → ⊥
initialMiss ()

pendingMiss : Target pending → ⊥
pendingMiss ()

firstPrefix : E.Observation
firstPrefix = N.unresolved 1 (initialMiss , pendingMiss)

laterHit : E.Observation
laterHit = N.reached (2 , refl)

evidenceChallenge : E.Challenge
evidenceChallenge = E.challenge A.challengeEvidenceResponse 1

challengeOfUnknownRemainsUnknown :
  E.readout (E.ChallengedObservation.original
    (E.attachChallenge firstPrefix evidenceChallenge)) ≡ T.zer
challengeOfUnknownRemainsUnknown = refl

mediatedLaterHit : E.readout (E.mediate firstPrefix laterHit) ≡ T.pos
mediatedLaterHit = refl

-- A truly distinct branch/model can exclude the target, but that does
-- not contradict the original hit: the seed is a different index.
blockedRegion : N.ClosedRegion Target blocked
blockedRegion = record
  { region = λ s → s ≡ blocked
  ; initial = refl
  ; closed = λ { .blocked refl → refl }
  ; excludes = λ { .blocked refl () } }

blockedAvoids : N.Avoids Target blocked
blockedAvoids = N.regionExcludesTarget blockedRegion

-- Reaching the pointwise complement is not the complement of eventual
-- reachability. Both can be witnessed on the very same original orbit.
complementAlsoReached : N.Reaches (λ s → Target s → ⊥) initial
complementAlsoReached = zero , initialMiss

bothTargetsReached :
  N.Reaches Target initial × N.Reaches (λ s → Target s → ⊥) initial
bothTargetsReached = (2 , refl) , complementAlsoReached

------------------------------------------------------------------------
-- Sophontic-style paired control: an exact label-changing pair does not
-- establish a global geometric action. Here both labels have proof
-- witnesses on their original histories, not guessed training labels.
------------------------------------------------------------------------

certifiedInitial : N.Reaches Target initial
certifiedInitial = 2 , refl

certifiedPending : N.Reaches Target pending
certifiedPending = 1 , refl

certifiedHit : N.Reaches Target hit
certifiedHit = zero , refl

model : State → T.Trit
model initial = T.pos
model pending = T.pos
model hit = T.pos
model blocked = T.neg

changeSeed : State → State
changeSeed initial = blocked
changeSeed pending = pending
changeSeed hit = hit
changeSeed blocked = initial

pairedIntervention : SI.SemanticIntervention State T.Trit
pairedIntervention = SI.semantic-intervention changeSeed T.inv SI.labelChanging
  "synthetic source-seed perturbation, not Sophontic model data"

pairedInitialCorrect : SI.PairCorrect model pairedIntervention initial
pairedInitialCorrect = SI.pair-correct refl

posNotNeg : T.pos ≡ T.neg → ⊥
posNotNeg ()

heldOutPendingRefutesGlobalFit :
  SI.ModelEquivariance model pairedIntervention → ⊥
heldOutPendingRefutesGlobalFit law = posNotNeg (SI.commutes law pending)
