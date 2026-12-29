module DASHI.Education.IntersectionalReflexiveInquiryPrecisionExact where

-- Johl Brown / DASHI, 2026-12-13: application of existing OODA,
-- prediction envelopes, consumer descent and demand-driven RTX precision.
-- Native dashiRTX #6 at a397085986777994c8373b568f8028d4f6a525a9:
-- RTX_P0_ROADMAP.md, D2/D3/D6c selective precision; native/src/transport.rs,
-- refine_to_error, present_bounded, Known/Unknown. Structural transfer only;
-- not a claim that educational evidence is optical radiation or that native
-- renderer correctness has been established.
-- Source calibration: Getenet, S.; Burke, K.; Fanshawe, M.; Brown, A.
-- (2026), Supporting online learning in teacher education:
-- student-identified strategies and social constructivist implications,
-- Distance Education, DOI 10.1080/01587919.2026.2669288, Table 2 p9.
-- Counts are source-reported; candidate threshold responses are synthetic.
-- Attribution lineage retained in the existing supportive scepticism roadmap
-- (Peirce, Popper, Lakatos, Mayo), hypothesis forest (Reid), and
-- consumer descent (Blackwell, Cousot & Cousot). No external proof imported.

open import DASHI.Core.Prelude
open import Relation.Nullary using (yes; no)
import Data.Nat.Properties as NatP
import DASHI.Core.PredictionEnvelopeExact as Envelope
import DASHI.Core.BidiResidualApproximationExact as Bidi
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.SequentialRelationalExperimentPlannerExact as Experiment
import DASHI.Core.HistoryIndexedProofExperimentActionLoopExact as Loop
import DASHI.Biology.OODAConsumerLearningWeldExact as OODA
import DASHI.Core.ResidualSalienceSchedulerBidiExact as Salience
import DASHI.Core.ReopenableHypothesisForestExact as Forest
import DASHI.Ontology.EpistemicTrit as Trit
import DASHI.Core.SnowballPluralLensDiscoveryAdmissionExact as Discovery
import DASHI.Core.AssumptionIndexedReopeningExact as Lineage
import DASHI.Core.ObserverFactorizedRefinementExact as FR
import DASHI.Programmes.RTXQuantitativeRefinementExact as RTX
import DASHI.Programmes.RTXLightTransportRefinementExact as ExactRTX
import DASHI.Education.IntersectionalPublishedAggregateObstructionExact as Aggregate
import DASHI.Education.DigitalESDGetenetExperimentalProofSearchExact as Acquisition
import DASHI.Education.DigitalESDGetenetArtifactRelevanceExact as Source

-- One current fibre may serve multiple consumers. A positive stopping
-- certificate must name a surviving hypothesis, not just vacuous constancy.
record InhabitedClosure {H C : Set} (live : H → Set)
    (consumer : H → C) : Set where
  constructor inhabitedClosure
  field
    witness : Σ H live
    identifies : Bidi.PointIdentifies live consumer
open InhabitedClosure public

closedValue : ∀ {H C : Set} {live : H → Set} {c : H → C} →
  InhabitedClosure live c → C
closedValue {c = c} receipt = c (proj₁ (witness receipt))

closedValueAgrees : ∀ {H C : Set} {live : H → Set} {c : H → C}
  (receipt : InhabitedClosure live c) (h : H) → live h →
  c h ≡ closedValue receipt
closedValueAgrees receipt h hl =
  identifies receipt h (proj₁ (witness receipt)) hl (proj₂ (witness receipt))

emptyCannotClose : ∀ {H C : Set} {live : H → Set} {c : H → C} →
  (∀ h → live h → ⊥) → InhabitedClosure live c → ⊥
emptyCannotClose empty receipt =
  empty (proj₁ (witness receipt)) (proj₂ (witness receipt))

-- Exact closure remains valid under genuine inhabited refinement of the
-- same compatibility model and consumer; changing either is another seam.
reuseClosed : ∀ {H C : Set} {prior posterior : H → Set} {c : H → C} →
  Bidi.FibreRefines posterior prior → Σ H posterior →
  InhabitedClosure prior c → InhabitedClosure posterior c
reuseClosed refines surviving old = inhabitedClosure surviving
  (λ x y hx hy → identifies old x y (refines x hx) (refines y hy))

reuseValue : ∀ {H C : Set} {prior posterior : H → Set} {c : H → C}
  (refines : Bidi.FibreRefines posterior prior) (surviving : Σ H posterior)
  (old : InhabitedClosure prior c) →
  closedValue (reuseClosed refines surviving old) ≡ closedValue old
reuseValue refines surviving old =
  closedValueAgrees old (proj₁ surviving) (refines _ (proj₂ surviving))

-- Use the OODA relational experiment rather than treating every reported
-- digit as an exact sensor. If the model admits every report for every
-- state, the report alone cannot distinguish any old live alternatives.
unrestrictedReportRetains : ∀ {H E O : Set}
  (system : Experiment.RelationalExperimentSystem H E O)
  (live : H → Set) (probe : E) (reported : O) →
  (∀ h → live h → Experiment.predicts system h probe reported) →
  Bidi.FibreRefines live (Experiment.RefineByOutcome system live probe reported)
unrestrictedReportRetains system live probe reported allows h hl =
  hl , allows h hl

unrestrictedReportCannotCloseNewConsumer : ∀ {H E O C : Set}
  (system : Experiment.RelationalExperimentSystem H E O)
  (live : H → Set) (probe : E) (reported : O) (c : H → C) →
  (∀ h → live h → Experiment.predicts system h probe reported) →
  Bidi.PointIdentifies (Experiment.RefineByOutcome system live probe reported) c →
  Bidi.PointIdentifies live c
unrestrictedReportCannotCloseNewConsumer system live probe reported c allows done x y hx hy =
  done x y (hx , allows x hx) (hy , allows y hy)

-- Exact finite-threshold consumer. A certified enclosing interval can be
-- sufficient without point identification of the count. No metric on
-- arbitrary social categories or source credibility is assumed.
threshold : Nat → Nat → Bool
threshold k n with NatP._≤?_ k n
... | yes _ = true
... | no _ = false

thresholdYes : (k n : Nat) → k ≤ n → threshold k n ≡ true
thresholdYes k n h with NatP._≤?_ k n
... | yes _ = refl
... | no ne = ⊥-elim (ne h)

thresholdNo : (k n : Nat) → (k ≤ n → ⊥) → threshold k n ≡ false
thresholdNo k n h with NatP._≤?_ k n
... | yes le = ⊥-elim (h le)
... | no _ = refl

module Interval {H : Set} (count : H → Nat) (live : H → Set)
  (lo hi : Nat) (encloses : ∀ h → live h → (lo ≤ count h) × (count h ≤ hi)) where

  above : (k : Nat) → k ≤ lo →
    Bidi.PointIdentifies live (λ h → threshold k (count h))
  above k le x y hx hy =
    trans (thresholdYes k (count x) (≤-trans le (proj₁ (encloses x hx))))
          (sym (thresholdYes k (count y) (≤-trans le (proj₁ (encloses y hy)))))

  below : (k : Nat) → (k ≤ hi → ⊥) →
    Bidi.PointIdentifies live (λ h → threshold k (count h))
  below k noHi x y hx hy =
    trans (thresholdNo k (count x) (λ le → noHi (≤-trans le (proj₂ (encloses x hx)))))
          (sym (thresholdNo k (count y) (λ le → noHi (≤-trans le (proj₂ (encloses y hy))))))

-- Same published table, different questions. No new source observation
-- needed for the trivial threshold; the joint count remains unresolved.
allCompletions : Aggregate.Completion → Set
allCompletions h = Aggregate.observe h ≡ Aggregate.publishedTable

trivialThreshold : Aggregate.Completion → Bool
trivialThreshold h = threshold 0 (Aggregate.jointResourceCommunityCount h)

trivialClosed : InhabitedClosure allCompletions trivialThreshold
trivialClosed = inhabitedClosure (Aggregate.disjoint , Aggregate.leftMatches)
  (λ { Aggregate.disjoint Aggregate.disjoint _ _ → refl
     ; Aggregate.disjoint Aggregate.overlap _ _ → refl
     ; Aggregate.overlap Aggregate.disjoint _ _ → refl
     ; Aggregate.overlap Aggregate.overlap _ _ → refl })

nonzeroThreshold : Aggregate.Completion → Bool
nonzeroThreshold h = threshold 1 (Aggregate.jointResourceCommunityCount h)

newQuestionReopens : InhabitedClosure allCompletions nonzeroThreshold → ⊥
newQuestionReopens receipt =
  different (identifies receipt Aggregate.disjoint Aggregate.overlap
      Aggregate.leftMatches Aggregate.rightMatches)
  where
  different : false ≡ true → ⊥
  different ()

-- Preference-neutral adjudication for fixed evidence, warrants, question
-- and model. It is not a demand that all evidence receives equal weight.
-- Acquisition may be hypothesis-dependent; the adjudicator must not use
-- bare preference as a warrant. The exact factorization is the condition.
module Preference {Evidence PreferenceType Decision : Set}
  (adjudicate : Evidence × PreferenceType → Decision) where

  fixedEvidence : Evidence × PreferenceType → Evidence
  fixedEvidence = proj₁

  invariant : D.FactorsThrough fixedEvidence adjudicate →
    ∀ e p q → adjudicate (e , p) ≡ adjudicate (e , q)
  invariant factor e p q =
    D.factorsThroughImpliesFibreConstant factor (e , p) (e , q) refl

-- Synthetic bad policy: a report is retained iff it agrees with the
-- researcher's preferred answer; warrants and scope are held fixed.
retainMatching : Bool × Bool → Bool
retainMatching (true , true) = true
retainMatching (false , false) = true
retainMatching (true , false) = false
retainMatching (false , true) = false

preferenceCollision : D.ConsumerNonDescentWitness proj₁ retainMatching
preferenceCollision = D.consumerNonDescentWitness
  (true , true) (true , false) refl (λ ())

preferencePolicyNotNeutral : D.FactorsThrough proj₁ retainMatching → ⊥
preferencePolicyNotNeutral = D.nonDescentWitnessBlocksFactorization preferenceCollision

-- Exploration and later adjudication may reuse the SAME source object,
-- but a shared root blocks the claim that it is independent evidence.
sameRootNotIndependent : ∀ {Root Evidence : Set}
  {lineage : Lineage.EvidenceLineage Root Evidence} {left right : Evidence} →
  Lineage.SharedEvidenceRoot lineage left right →
  Lineage.IndependentEvidence lineage left right → ⊥
sameRootNotIndependent = Lineage.sharedRootRefutesIndependence

-- Actual OODA donors retained rather than a second control loop.
-- Forward: source/voice/residual routes may propose new axes.
-- Backward: the existing discriminator and plan find the next pull.
-- Orient/revise: a changed frame needs a new compatibility witness;
-- no monotonic refinement claim across incompatible frames.
-- Decide/act: closure is not authority. Actual evidence admission,
-- institutional authorization and provenance remain independently required.

forwardDiscoveryPolicy = Discovery.canonicalDiscoveryAdmissionPolicy
precisionBoundary = RTX.canonicalRTXQuantitativeRefinementBoundary
exactReuseBoundary = ExactRTX.canonicalRTXRefinementBoundary


-- Use the existing OODA witness-producing relational transition, and
-- preserve the prior exact consumer only when the pull truly refines it.
pullRetainsClosed : ∀ {H E O C : Set}
  (system : Experiment.RelationalExperimentSystem H E O)
  (live : H → Set) (probe : E) (observed : O) (c : H → C) →
  (h : H) → live h → Experiment.predicts system h probe observed →
  InhabitedClosure live c →
  InhabitedClosure (Experiment.RefineByOutcome system live probe observed) c
pullRetainsClosed system live probe observed c h hl matches old =
  reuseClosed (λ x → OODA.retainPrior system live probe observed x)
    (OODA.retainWitness system live probe observed h hl matches) old

-- Forward reading of a declared query: the witness determines which
-- trit is justified. There is no preferred answer argument. Empty
-- compatibility is a separate model/evidence diagnosis, not falsity.
data ForwardReading {H : Set} (live : H → Set) (q : H → Bool) : Set where
  decided : InhabitedClosure live q → ForwardReading live q
  ambiguous : (x y : H) → live x → live y →
    q x ≡ false → q y ≡ true → ForwardReading live q
  emptyDiagnostic : (∀ h → live h → ⊥) → ForwardReading live q

readingTrit : ∀ {H : Set} {live : H → Set} {q : H → Bool} →
  ForwardReading live q → Trit.EpistemicTrit
readingTrit (decided receipt) with closedValue receipt
... | false = Trit.contradicted
... | true = Trit.supported
readingTrit (ambiguous x y hx hy isFalse isTrue) = Trit.unresolved
readingTrit (emptyDiagnostic empty) = Trit.unresolved

-- A coarse interval can decide a whole family of queries simultaneously,
-- even while exact identity of the hidden state is unpaid. A change of
-- question does not require re-reading the evidence already retained.
forwardAggregateReading : ForwardReading allCompletions nonzeroThreshold
forwardAggregateReading = ambiguous Aggregate.disjoint Aggregate.overlap
  Aggregate.leftMatches Aggregate.rightMatches refl refl

aggregateForwardUnresolved : readingTrit forwardAggregateReading ≡ Trit.unresolved
aggregateForwardUnresolved = refl

-- A new compatibility model can add previously excluded possibilities.
-- Any newly admitted state with a different consumer value defeats a
-- stale closure, even when its original source bytes remain unchanged.
revisedFrameDefeatsClosure : ∀ {H C : Set} {newLive : H → Set} {c : H → C}
  (x y : H) → newLive x → newLive y → (c x ≡ c y → ⊥) →
  InhabitedClosure newLive c → ⊥
revisedFrameDefeatsClosure x y hx hy different old =
  different (identifies old x y hx hy)
