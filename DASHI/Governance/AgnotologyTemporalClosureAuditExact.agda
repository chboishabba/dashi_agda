module DASHI.Governance.AgnotologyTemporalClosureAuditExact where

open import DASHI.Core.Prelude
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.Core.ReopenableHypothesisForestExact as Forest
import DASHI.Governance.AgnotologyConsumerRelativeCoarseGrainingBidiExact as A
import DASHI.Governance.EpistemicPowerHistoryAndNonSubstitutionExact as H
import DASHI.Governance.EpistemicPowerCapacityDynamicsExact as Capacity
import DASHI.Education.DigitalESDSituatedAuditObserverExact as ESD
import DASHI.Reasoning.TrialecticBoundaryFaceNonfactorabilityExact as Face

-- Original DASHI audit mathematics, 2026-12-08. Source motivation:
-- Anderau 2023 (epistemic flooding), Satta 2024 (fatigue and power),
-- Cotta 2026 (withdrawal from evaluation). Not an empirical mechanism
-- estimator, attack model, diagnosis, or attribution of intent.

-- Two commuting temporal squares paste. Reuses the canonical
-- FactorizedRefinement record; the middle observer is the SAME observer.
pasteTemporalSquares :
  ∀ {W₀ W₁ W₂ S₀ S₁ S₂ : Set}
    {o₀ : W₀ → S₀} {o₁ : W₁ → S₁} {o₂ : W₂ → S₂}
    {t : W₀ → W₁} {u : W₁ → W₂} →
  A.TemporalSquare o₀ t o₁ →
  A.TemporalSquare o₁ u o₂ →
  A.TemporalSquare o₀ (λ w → u (t w)) o₂
pasteTemporalSquares {t = t} first second =
  F.factorizedRefinement
    (λ s → F.factor second (F.factor first s))
    (λ w → trans (F.factorizes second (t w))
      (cong (F.factor second) (F.factorizes first w)))

-- Positive closure is evidence indexed by the SAME obligation. It is not
-- a claim that a receipt is automatically trustworthy; Receipt is supplied
-- and independently validated by the application.
data ReviewState {Obligation : Set}
    (Receipt : Obligation → Set) (q : Obligation) : Set where
  pending : ReviewState Receipt q
  deferred : Forest.DormancyReason → ReviewState Receipt q
  reviewed : Receipt q → ReviewState Receipt q

record ReviewClosure {Obligation : Set}
    (Receipt : Obligation → Set) (q : Obligation) : Set where
  constructor closure
  field
    receipt : Receipt q

ClosureFor :
  ∀ {Obligation : Set} {Receipt : Obligation → Set} {q : Obligation} →
  ReviewState Receipt q → Set
ClosureFor pending = ⊥
ClosureFor (deferred _) = ⊥
ClosureFor (reviewed _) = ⊤

closureReceipt :
  ∀ {Obligation : Set} {Receipt : Obligation → Set} {q : Obligation}
    (s : ReviewState Receipt q) →
  ClosureFor s → ReviewClosure Receipt q
closureReceipt pending ()
closureReceipt (deferred _) ()
closureReceipt (reviewed r) _ = closure r

-- Budget deferral never promotes a hypothesis to refutation.
deferredNotRefuted :
  ∀ {Hypothesis : Set} {semantics : Forest.HypothesisSemantics Hypothesis}
    {h : Hypothesis} {reason : Forest.DormancyReason} →
  Forest.HypothesisTransition semantics h (Forest.reopenable reason)
    Forest.refuted → ⊥
deferredNotRefuted = Forest.noDirectDormantRefutation

-- Finite audit: identical processed-work count does not identify closure.
-- Receipt is intentionally a synthetic token, not empirical validation.
data Item : Set where
  sampleItem : Item

data FixtureReceipt : Item → Set where
  fixtureReceipt : FixtureReceipt sampleItem

World : Set
World = ReviewState FixtureReceipt sampleItem × Bool

processed : World → Nat
processed (pending , _) = 0
processed (deferred _ , _) = 1
processed (reviewed _ , _) = 1

closed : World → Bool
closed (pending , _) = false
closed (deferred _ , _) = false
closed (reviewed _ , _) = true

participantAccess : World → Bool
participantAccess = proj₂

processedNotClosure :
  D.ConsumerNonDescentWitness processed closed
processedNotClosure = D.consumerNonDescentWitness
  (deferred Forest.budgetDeferred , true)
  (reviewed fixtureReceipt , true)
  refl (λ ())

processedCannotDetermineClosure : D.FactorsThrough processed closed → ⊥
processedCannotDetermineClosure =
  D.nonDescentWitnessBlocksFactorization processedNotClosure

-- Retain the review status (not a fabricated truth label) as the residual.
data AuditStatus : Set where
  awaiting deferredStatus reviewedStatus : AuditStatus

reviewStatus : World → AuditStatus
reviewStatus (pending , _) = awaiting
reviewStatus (deferred _ , _) = deferredStatus
reviewStatus (reviewed _ , _) = reviewedStatus

isReviewed : AuditStatus → Bool
isReviewed awaiting = false
isReviewed deferredStatus = false
isReviewed reviewedStatus = true

statusRepairsClosure :
  D.FactorsThrough (O.pairObserver processed reviewStatus) closed
statusRepairsClosure = F.factorizedRefinement
  (λ s → isReviewed (proj₂ s)) proof
  where
    proof : (w : World) → closed w ≡ isReviewed (reviewStatus w)
    proof (pending , _) = refl
    proof (deferred _ , _) = refl
    proof (reviewed _ , _) = refl

-- Even correct closure is not the participant's access outcome.
closureRepairNotParticipantAccess :
  D.FactorsThrough (O.pairObserver processed reviewStatus) participantAccess → ⊥
closureRepairNotParticipantAccess =
  D.nonDescentWitnessBlocksFactorization
    (D.consumerNonDescentWitness
      (reviewed fixtureReceipt , false)
      (reviewed fixtureReceipt , true) refl (λ ()))

-- Existing triadic face obstruction is still required independently of
-- all pairwise synthesis or completed audit receipts.
pairwiseAgreementNotJointFace :
  D.FactorsThrough Face.boundaryObserver Face.faceConsumer → ⊥
pairwiseAgreementNotJointFace =
  Face.triadicFaceCannotFactorThroughThreeEdges

-- Workload, independently observed fatigue, verification closure, and
-- willingness to participate remain separate consumers. No model of
-- fatigue or willingness is derived from counts or a receipt.
