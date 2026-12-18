module DASHI.Governance.AgnotologyDistributedEpistemicAuditExact where

open import DASHI.Core.Prelude
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.Core.IntersectionalNonFactorability as NF
import DASHI.Core.AttributedSourceCore as Attr
import DASHI.Governance.AgnotologySourceAtlasExact as Sources
import DASHI.Governance.AgnotologyTemporalClosureAuditExact as Audit
import DASHI.Governance.AgnotologySituatedContestabilityBidiExact as Brown
import DASHI.Culture.CohnInstitutionalResidualDiagnosisExact as Cohn
import DASHI.Culture.CohnInstitutionalHistorySensitiveProbe369Exact as CohnHistory
import DASHI.Governance.EpistemicPowerCrossDomainCapstoneExact as Power
import DASHI.Governance.EpistemicPowerEmpiricalGateExact as Empirical
import DASHI.Governance.KnowledgeProcessingSovereignCaptureExact as Capture
import DASHI.Interop.DistributedEpistemicPlaneSeparationExact as Planes
import DASHI.Education.DigitalESDSourceAuditHyperfabricExact as ESD
import DASHI.Cognition.EpsteinSciencePatronageMicrocosmExact as Patronage
import DASHI.Cognition.EpsteinNaturePublishingBoundaryExact as Publishing
import DASHI.Cognition.EpsteinMasterPlanAttributionBoundaryExact as Attribution
import DASHI.Cognition.BannonCambridgeAnalyticaInfluenceInfrastructureExact as CA
import DASHI.Cognition.CCDCOEP3SourcePowerEvidenceWeldExact as Climate
import DASHI.Cognition.CCDCOEP3SameOperationIndexedAdmissionExact as Operation
import DASHI.Governance.ConsentDistrustDualityExact as Consent

-- Original DASHI cross-owner integration, 2026-12-08, ChatGPT assistance.
-- The independent source atlas (Tuana, Pohlhaus, Proctor/Schiebinger,
-- Fazio et al., Pennycook et al., Paul/Matthews, Satta, Sweet,
-- Herman/Chomsky, Anderau, Cotta) is not subordinated to any application.
-- Brown is a distinct situated-autonomy lane; Epstein/Maxwell/CA are
-- historical provenance lanes, not evidence of a common causal operation.

-- Separate question-specific decoders can be joined on the SAME carrier.
-- This proves only the named pair of consumers, not world completeness.
joinedConsumerDecoder :
  ∀ {W A B Q R : Set}
    {a : W → A} {b : W → B} {q : W → Q} {r : W → R} →
  D.FactorsThrough a q → D.FactorsThrough b r →
  D.FactorsThrough (O.pairObserver a b) (O.pairObserver q r)
joinedConsumerDecoder left right =
  F.factorizedRefinement
    (λ v → F.factor left (proj₁ v) , F.factor right (proj₂ v))
    (λ w → cong₂ _,_ (F.factorizes left w) (F.factorizes right w))

-- Conversely, a sufficient joint decoder necessarily pays each consumer.
jointDecoderPaysLeft :
  ∀ {W S Q R : Set}
    {o : W → S} {q : W → Q} {r : W → R} →
  D.FactorsThrough o (O.pairObserver q r) → D.FactorsThrough o q
jointDecoderPaysLeft {q = q} {r = r} joint =
  F.composeFactorizedRefinement (F.pairObserverFactorsToLeft q r) joint

jointDecoderPaysRight :
  ∀ {W S Q R : Set}
    {o : W → S} {q : W → Q} {r : W → R} →
  D.FactorsThrough o (O.pairObserver q r) → D.FactorsThrough o r
jointDecoderPaysRight {q = q} {r = r} joint =
  F.composeFactorizedRefinement (F.pairObserverFactorsToRight q r) joint

-- Defensive access audit: all declared feasible routes share a unilateral
-- block capability. Existing actor-independent contract cannot be paid.
-- Route feasibility and actual control are caller-supplied predicates.
commonControlBlocksActorIndependence :
  ∀ {User Capability Route Actor : Set}
    {system : Capture.KnowledgeAccess User Capability Route Actor}
    {user : User} {capability : Capability} →
  (actor : Actor) →
  ((route : Route) → Capture.Feasible system user capability route →
    Capture.MayUnilaterallyBlock system actor route) →
  Capture.ActorIndependentKnowledge system user capability → ⊥
commonControlBlocksActorIndependence actor allControlled independent =
  Capture.routeOutsideActorControl independent actor
    (allControlled (Capture.routeForActor independent actor)
      (Capture.routeFeasible independent actor))

-- Separate synthetic audit coordinates: source lineage, route-control
-- diversity, evidence admission and participant access. No statistical
-- independence is implied by a Cartesian fixture.
record AuditWorld : Set where
  constructor auditWorld
  field
    distinctRoots distinctControllers admitted accessible : Bool

open AuditWorld public

lineageAndAdmission : AuditWorld → Bool × Bool
lineageAndAdmission = O.pairObserver distinctRoots admitted

routeAndAccess : AuditWorld → Bool × Bool
routeAndAccess = O.pairObserver distinctControllers accessible

-- A validated source does not establish effective access or independent
-- access routes. A functioning route does not establish source validity.
lineageCannotRecoverRoute :
  D.FactorsThrough lineageAndAdmission distinctControllers → ⊥
lineageCannotRecoverRoute =
  D.nonDescentWitnessBlocksFactorization
    (D.consumerNonDescentWitness
      (auditWorld true false true true)
      (auditWorld true true true true) refl (λ ()))

routeCannotRecoverAdmission :
  D.FactorsThrough routeAndAccess admitted → ⊥
routeCannotRecoverAdmission =
  D.nonDescentWitnessBlocksFactorization
    (D.consumerNonDescentWitness
      (auditWorld true true false true)
      (auditWorld true true true true) refl (λ ()))

sourceAndAccessObserver : AuditWorld → (Bool × Bool) × (Bool × Bool)
sourceAndAccessObserver = O.pairObserver lineageAndAdmission routeAndAccess

admissionAndAccess : AuditWorld → Bool × Bool
admissionAndAccess = O.pairObserver admitted accessible

jointAuditRecoversAdmissionAndAccess :
  D.FactorsThrough sourceAndAccessObserver admissionAndAccess
jointAuditRecoversAdmissionAndAccess =
  joinedConsumerDecoder
    (F.pairObserverFactorsToRight distinctRoots admitted)
    (F.pairObserverFactorsToRight distinctControllers accessible)

-- Actual donor boundaries, not recreated empirical mechanisms.
sameStatementConsumerNotNextProbe :
  NF.FactorsThrough CohnHistory.statementAndConsumer CohnHistory.nextInstitutionalProbe → ⊥
sameStatementConsumerNotNextProbe =
  CohnHistory.statementAndConsumerDoNotDetermineNextProbe

esdVisibilityNotFullState :
  NF.FactorsThrough ESD.coarseVisibilityProfile ESD.fullAuditState → ⊥
esdVisibilityNotFullState = Empirical.esdScoreCannotReplaceSituatedCase

powerCapstone : Power.EpistemicPowerCrossDomainCut
powerCapstone = Power.epistemicPowerCrossDomainCapstone

eightPlanePath : List Planes.EpistemicPlane
eightPlanePath = Planes.canonicalPlanePath

sourceAtlas : Attr.AttributedSourceAtlas
sourceAtlas = Sources.agnotologySources

sourceAtlasDoesNotGrantAuthority : Attr.atlasCreatesAuthority sourceAtlas ≡ false
sourceAtlasDoesNotGrantAuthority = refl

-- Existing historical scopes are retained: network access != scientific
-- authority; scientific contact != publisher control; no unified plan.
patronageNotAuthority :
  Patronage.NetworkAccessImpliesScientificAuthority → ⊥
patronageNotAuthority = Patronage.networkAccessDoesNotImplyScientificAuthority

contactNotPublisherControl :
  Publishing.ScientificContactCreatesPublisherControl → ⊥
contactNotPublisherControl = Publishing.scientificContactDoesNotCreatePublisherControl

familyNotCorporateControl :
  Publishing.FamilyRelationCreatesCorporateControl → ⊥
familyNotCorporateControl = Publishing.familyRelationDoesNotCreateCorporateControl

attributionNotTruth : Attribution.AttributionImpliesTruth → ⊥
attributionNotTruth = Attribution.attributionDoesNotCreateTruth

-- Imported CA regulatory receipts, climate genealogy, same-operation gates
-- and consent/distrust routes retain their own sources. No new cross-case
-- direction, electoral causation, or transfer is derived by this module.
