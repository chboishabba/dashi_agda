module DASHI.Governance.AgnotologyCyberneticSubsidiarityFeedbackExact where

open import DASHI.Core.Prelude
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.Core.IntersectionalNonFactorability as NF
import DASHI.Core.OperationalSystemBehaviourSemanticsExact as POSIWID
import DASHI.Governance.CybersynVSMSourceAtlasExact as VSM
import DASHI.Governance.CybersynGlobalViabilityMaxCutExact as Cyber
import DASHI.Governance.CybersynAuthorityFeedbackExact as Feedback
import DASHI.Governance.BoloBoloPrimarySourceAtlasExact as Bolo
import DASHI.Governance.BoloBoloSubsidiarityIncidenceBridgeExact as Incidence
import DASHI.Governance.BoloBoloIncidenceCompressionExact as Compression
import DASHI.Governance.BoloBoloCapacityConsumerSufficiencyExact as Capacity
import DASHI.Governance.BoloBoloNonDominationObserverSufficiencyExact as Control
import DASHI.Governance.DeliberativeViableNonDominationLoopExact as Deliberation
import DASHI.Governance.AgnotologyConsumerRelativeCoarseGrainingBidiExact as A
import DASHI.Governance.AgnotologyTemporalClosureAuditExact as Audit
import DASHI.Governance.AgnotologyDistributedEpistemicAuditExact as Distributed

-- Original DASHI integration, 2026-12-08, ChatGPT assistance.
-- Beer/Chilean collaborators, Medina and p.m. retain their source roles
-- in VSM and Bolo atlases. All the following mathematical claims concern
-- existing synthetic carriers, not historical governance outcomes.
-- No policy intervention, authority, or empirical non-domination inferred.

cyberneticSources : List VSM.CyberneticSource
cyberneticSources = VSM.canonicalCyberneticSources

boloSource : Bolo.BoloBoloPrimarySourceAtlas
boloSource = Bolo.canonicalBoloBoloPrimarySourceAtlas

-- A signal may be sufficient for a declared decision RULE, but insufficient
-- for the realised-effect consumer. Use the existing Cybersyn toy world.
communitySignal : Nat → Feedback.LocalState → Feedback.ActorObservation
communitySignal t = Feedback.observes Cyber.affectedCommunity t

communityDecision : Nat → Feedback.LocalState → Feedback.LocalAction
communityDecision t s = Feedback.choose Cyber.affectedCommunity t (communitySignal t s)

communitySignalDeterminesRule :
  (t : Nat) → D.FactorsThrough (communitySignal t) (communityDecision t)
communitySignalDeterminesRule t =
  F.factorizedRefinement (Feedback.choose Cyber.affectedCommunity t) (λ s → refl)

-- Both delayed and imposed projects generate a harm report, but actual
-- realised effects differ. Even the affected observer is query-relative.
communitySignalNotEffect :
  (t : Nat) → D.FactorsThrough (communitySignal t) (Feedback.outcome t) → ⊥
communitySignalNotEffect t =
  D.nonDescentWitnessBlocksFactorization
    (D.consumerNonDescentWitness Feedback.accessObstructed Feedback.imposedBuild
      refl (λ ()))

-- Action-indexed temporal adequacy: the same coarse input observation is
-- not sufficient to predict the realised effect after EVERY action.
-- Investor's existing rule postpones; the fine state remains unchanged.
investorSignal : Nat → Feedback.LocalState → Feedback.ActorObservation
investorSignal t = Feedback.observes Cyber.investor t

investorFeedbackSquareFails :
  (t : Nat) → A.TemporalSquare (investorSignal t)
    (Feedback.act Cyber.investor t) (Feedback.outcome t) → ⊥
investorFeedbackSquareFails t =
  D.nonDescentWitnessBlocksFactorization
    (D.consumerNonDescentWitness Feedback.imposedBuild Feedback.negotiatedRepair
      refl (λ ()))

-- Positive comparison: in this toy model only, the declared community
-- rule produces negotiatedRepair from each of the three states. This
-- is not an empirical promise or an authority proof.
communityToyEffectSquare :
  (t : Nat) → A.TemporalSquare (communitySignal t)
    (Feedback.act Cyber.affectedCommunity t) (Feedback.outcome t)
communityToyEffectSquare t = F.factorizedRefinement
  (λ _ → Feedback.projectProceedsWithRepair) proof
  where
    proof : (s : Feedback.LocalState) →
      Feedback.outcome t (Feedback.act Cyber.affectedCommunity t s)
        ≡ Feedback.projectProceedsWithRepair
    proof Feedback.accessObstructed = refl
    proof Feedback.imposedBuild = refl
    proof Feedback.negotiatedRepair = refl

-- POSIWID includes the actual correction response; public purpose is
-- insufficient even if there is no disagreement over the stated mission.
missionNotCorrection :
  NF.FactorsThrough POSIWID.demoDeclared POSIWID.demoCorrection → ⊥
missionNotCorrection = POSIWID.declaredPurposeCannotRecoverCorrectionResponse

-- The bolo'bolo performance/control donor already provides a stronger
-- obstruction than incidence or duration alone. Preserve its exact witness.
performanceNotControl :
  D.ConsumerSufficient Control.efficiencyCapacityObserver
    Control.realizedControlConsumer → ⊥
performanceNotControl = Control.efficiencyCapacityCannotCertifyRealizedControl

-- A distinct correction observer is needed even once the declared
-- performance AND control coordinates are retained. Here the independent
-- POSIWID correction-response coordinate is a logical possibility fixture.
-- The product does not identify the source populations or claim independence
-- in empirical distributions.
JointWorld : Set
JointWorld = Control.GovernanceWorld × POSIWID.DemoState

performanceAndControl : JointWorld →
  Control.PerformanceCapacityOutcome × Control.RealizedControlOutcome
performanceAndControl (g , _) =
  Control.efficiencyCapacityObserver g , Control.realizedControlConsumer g

correctionConsumer : JointWorld → POSIWID.DemoCorrection
correctionConsumer (_, s) = POSIWID.demoCorrection s

performanceControlNotCorrection :
  D.FactorsThrough performanceAndControl correctionConsumer → ⊥
performanceControlNotCorrection =
  D.nonDescentWitnessBlocksFactorization
    (D.consumerNonDescentWitness
      (Control.leftSyntheticWorld , POSIWID.declaredSameRealizedOpen)
      (Control.leftSyntheticWorld , POSIWID.declaredSameRealizedClosed)
      refl (λ ()))

-- Retain the actual correction response, not merely a statement that
-- feedback was received. This recovers the narrowly declared consumer.
correctionResidualRepairs :
  D.FactorsThrough (O.pairObserver performanceAndControl correctionConsumer)
    correctionConsumer
correctionResidualRepairs =
  F.pairObserverFactorsToRight performanceAndControl correctionConsumer

-- The existing action gate is authoritative; observation or deliberation
-- does not authorise a physical intervention.
deliberativeBoundary : Deliberation.DeliberativeViableNonDominationBoundary
deliberativeBoundary = Deliberation.canonicalDeliberativeViableNonDominationBoundary

-- No automatic equivalence of local incidence, measured cost, causal
-- advantage, legitimacy, and non-domination is introduced.
