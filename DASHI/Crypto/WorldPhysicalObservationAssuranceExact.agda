module DASHI.Crypto.WorldPhysicalObservationAssuranceExact where

-- Classical observer sufficiency (Blackwell); iris recognition (Daugman);
-- presentation attack detection (ISO/IEC 30107, NIST); World documents
-- its own sensing/credential architecture. DASHI owns the imported
-- deterministic consumer-fidelity and observer-descent constructors.
-- Defensive, abstract observation-assurance model only. No device model,
-- spoof construction, biometric data or claim of deployed vulnerability.
open import DASHI.Core.Prelude
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.FiniteObservationClosureBidiExact as O
import DASHI.Core.AdaptiveFidelityConsumerMarginExact as F

-- If the observation fibre has different semantic outcomes, every
-- downstream deterministic computation on that observation inherits
-- the same counterexample. Correct cryptography cannot add evidence.
downstreamNonDescent :
  ∀ {State Observation Transcript Outcome : Set}
  {observe : State → Observation} {truth : State → Outcome}
  (compute : Observation → Transcript) →
  D.ConsumerNonDescentWitness observe truth →
  D.ConsumerNonDescentWitness (λ s → compute (observe s)) truth
downstreamNonDescent compute w =
  D.consumerNonDescentWitness
    (D.left w) (D.right w)
    (cong compute (D.sameSurface w)) (D.differentOutcome w)

closureNonDescent :
  (c : O.ObservationClosure) →
  (truth : O.Latent c → Bool) →
  D.ConsumerNonDescentWitness (O.observe c) truth →
  D.ConsumerNonDescentWitness
    (λ s → O.decide c (O.infer c (O.observe c s))) truth
closureNonDescent c truth =
  downstreamNonDescent (λ x → O.decide c (O.infer c x))

-- A conservative certificate authorizes only when every state
-- compatible with the evidence satisfies the declared policy.
-- Lack of a certificate means unresolved, not fraudulent.
AllCompatible :
  ∀ {State Observation : Set} →
  (State → Observation) → (State → Set) → Observation → Set
AllCompatible observe policy y =
  ∀ s → observe s ≡ y → policy s

certificateSound :
  ∀ {State Observation : Set}
  {observe : State → Observation} {policy : State → Set}
  (s : State) → AllCompatible observe policy (observe s) → policy s
certificateSound s certificate = certificate s refl

-- Refinement permits additional evidence, but only if it is genuinely
-- tied to the same state. It cannot be inferred from a model score.
refineCertificate :
  ∀ {State Observation Extra : Set}
  {observe : State → Observation} {extra : State → Extra}
  {policy : State → Set} {y : Observation} {z : Extra} →
  AllCompatible observe policy y →
  AllCompatible (λ s → observe s , extra s) policy (y , z)
refineCertificate certificate s eq = certificate s (cong proj₁ eq)

-- Reuse the existing decision-relative discrepancy theorem directly.
-- Its premises require calibrated, scoped evidence, not a claimed
-- small average error or a high-confidence classifier output.
certifiedDecisionAgreement :
  ∀ {Input Summary Decision : Set}
  {pair : F.FidelityPair Input Summary}
  (bound : F.BoundedDiscrepancy pair)
  {decide : Summary → Decision}
  (margin : F.ConsumerDecisionMargin decide) →
  F.FidelityInsideConsumerMargin bound margin →
  (x : Input) →
  decide (F.low pair x) ≡ decide (F.high pair x)
certifiedDecisionAgreement = F.lowFidelityDecisionIsSafe
