module DASHI.Governance.AgnotologyConsumerRelativeCoarseGrainingBidiExact where

open import DASHI.Core.Prelude
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.Core.ConsumerFibreRepairExact as Repair
import DASHI.Core.ConsumerRelativeCoarseGrainingBidiExact as Coarse
import DASHI.Core.ConsumerReductionDependencyReopeningExact as Reopen
import DASHI.Core.DiscriminatorSynthesisExact as Synthesis
import DASHI.Core.IntersectionalNonFactorability as NF
import DASHI.Culture.CohnInstitutionalResidualDiagnosisExact as Cohn
import DASHI.Governance.AgnotologySourceAtlasExact as Sources
import DASHI.Governance.ConsentDistrustDualityExact as Consent
import DASHI.Governance.EpistemicPowerCapacityDynamicsExact as Capacity
import DASHI.Cognition.CognitiveWarfareAdmissibleDetectionExact as Detection
import DASHI.Cognition.CCDCOEP3SameOperationIndexedAdmissionExact as Admission
import DASHI.Cognition.CCDCOEP3SourcePowerEvidenceWeldExact as Climate
import DASHI.Reasoning.TrialecticEdgeSynthesisCompatibilityExact as Edges
import DASHI.Reasoning.TrialecticBoundaryFaceNonfactorabilityExact as Face
import DASHI.Education.DigitalESDSituatedAuditObserverExact as ESD
import DASHI.Education.DigitalESDSourceAuditAdmissibilityExact as ESDAudit

-- Original DASHI integration, 2026-12-08, with ChatGPT assistance.
-- All donor theorem ownership remains at the imported modules.
-- This is a finite/constructive observation calculus, not a model of
-- persuasion magnitude, cognitive pathology, hostile purpose or actor identity.

-- The same consumer can descend through two observations: two triangles
-- with a common consumer form the commuting refinement square.
-- This is exactly the existing factorisation composition, not a new record.
commutingConsumerSquare :
  ∀ {W Fine Surface Outcome : Set}
    {fine : W → Fine} {coarse : W → Surface} {query : W → Outcome} →
  D.FactorsThrough coarse query →
  F.FactorizedRefinement coarse fine →
  D.FactorsThrough fine query
commutingConsumerSquare = F.composeFactorizedRefinement

-- Converse fails: retain a fine sufficient observation and an actual
-- coarse collision with differing consumer outcomes.
lostFineDistinction :
  ∀ {W Fine Surface Outcome : Set}
    {fine : W → Fine} {coarse : W → Surface} {query : W → Outcome} →
  D.ConsumerSufficient fine query →
  (w : D.ConsumerNonDescentWitness coarse query) →
  fine (D.left w) ≡ fine (D.right w) → ⊥
lostFineDistinction sufficient w same =
  D.differentOutcome w (sufficient (D.left w) (D.right w) same)

brokenConsumerSquare :
  ∀ {W Surface Outcome : Set}
    {coarse : W → Surface} {query : W → Outcome} →
  D.ConsumerNonDescentWitness coarse query →
  D.FactorsThrough coarse query → ⊥
brokenConsumerSquare = D.nonDescentWitnessBlocksFactorization

-- A postprocessing/relabeling of an already-collapsed surface cannot repair
-- the missing consumer, even if its presentation becomes more elaborate.
postprocessingCannotRepair :
  ∀ {W Surface New Outcome : Set}
    {coarse : W → Surface} {query : W → Outcome} →
  (chart : Surface → New) →
  D.ConsumerNonDescentWitness coarse query →
  D.FactorsThrough (λ w → chart (coarse w)) query → ⊥
postprocessingCannotRepair chart w =
  D.nonDescentWitnessBlocksFactorization
    (D.consumerNonDescentWitness (D.left w) (D.right w)
      (cong chart (D.sameSurface w)) (D.differentOutcome w))

-- Reuse the necessary repair theorem; separating one pair is not global
-- sufficiency. An actual sufficient paired observer is still required.
repairMustReopenDistinction :
  ∀ {W Surface Residual Outcome : Set}
    {coarse : W → Surface} {residual : W → Residual} {query : W → Outcome} →
  (w : D.ConsumerNonDescentWitness coarse query) →
  D.ConsumerSufficient (O.pairObserver coarse residual) query →
  residual (D.left w) ≡ residual (D.right w) → ⊥
repairMustReopenDistinction = Repair.refinementRepairSeparatesWitness

-- One synthetic repetition collision. Counts of appearances do not
-- determine distinct source roots, and perceived truth does not
-- determine truth. The numbers are fixture values, not study estimates.
data ExposureWorld : Set where
  repeatedOneRoot independentTwoRoots : ExposureWorld
  repeatedFalse repeatedTrue : ExposureWorld

appearanceCount : ExposureWorld → Nat
appearanceCount _ = 2

rootCount : ExposureWorld → Nat
rootCount repeatedOneRoot = 1
rootCount independentTwoRoots = 2
rootCount repeatedFalse = 1
rootCount repeatedTrue = 1

perceivedAccurate : ExposureWorld → Bool
perceivedAccurate _ = true

actualTruth : ExposureWorld → Bool
actualTruth repeatedOneRoot = true
actualTruth independentTwoRoots = true
actualTruth repeatedFalse = false
actualTruth repeatedTrue = true

appearanceRootCollision : D.ConsumerNonDescentWitness appearanceCount rootCount
appearanceRootCollision = D.consumerNonDescentWitness
  repeatedOneRoot independentTwoRoots refl (λ ())

appearanceNotIndependentSupport :
  D.FactorsThrough appearanceCount rootCount → ⊥
appearanceNotIndependentSupport =
  brokenConsumerSquare appearanceRootCollision

perceptionTruthCollision : D.ConsumerNonDescentWitness perceivedAccurate actualTruth
perceptionTruthCollision = D.consumerNonDescentWitness
  repeatedFalse repeatedTrue refl (λ ())

perceivedAccuracyNotTruth : D.FactorsThrough perceivedAccurate actualTruth → ⊥
perceivedAccuracyNotTruth = brokenConsumerSquare perceptionTruthCollision

-- Positive closure: a genuine source-root coordinate repairs the ROOT COUNT
-- consumer, not the truth or intent consumer. Distinct roots do not alone
-- establish statistical independence or evidential quality. It is a synthetic witness,
-- not permission to obtain private or otherwise inadmissible provenance.
rootCoordinateRepairs :
  D.FactorsThrough (O.pairObserver appearanceCount rootCount) rootCount
rootCoordinateRepairs = F.pairObserverFactorsToRight appearanceCount rootCount

rootRepairDoesNotRecoverTruth :
  D.FactorsThrough (O.pairObserver appearanceCount rootCount) actualTruth → ⊥
rootRepairDoesNotRecoverTruth =
  brokenConsumerSquare
    (D.consumerNonDescentWitness repeatedFalse repeatedTrue refl (λ ()))

-- Bounded acquisition: same observer and question, different feasible
-- refinement sets. Inclusion only gives a one-way transport of witnesses;
-- it does not assert a numerical minimum exists or equate burden with fatigue.
record AffordableRepair
    {W Surface Outcome Route : Set}
    (observe : W → Surface) (query : W → Outcome)
    (Refined : Route → Set)
    (residual : (r : Route) → W → Refined r)
    (Admitted : Route → Set) (BudgetOK : Route → Set) : Set₁ where
  constructor affordableRepair
  field
    route : Route
    allowed : Admitted route
    affordable : BudgetOK route
    sufficient : D.ConsumerSufficient (O.pairObserver observe (residual route)) query

weakerConstraintsRetainRepair :
  ∀ {W Surface Outcome Route : Set}
    {observe : W → Surface} {query : W → Outcome}
    {Refined : Route → Set} {residual : (r : Route) → W → Refined r}
    {A B C E : Route → Set} →
  (∀ r → A r → B r) → (∀ r → C r → E r) →
  AffordableRepair observe query Refined residual A C →
  AffordableRepair observe query Refined residual B E
weakerConstraintsRetainRepair allow afford
    (affordableRepair r a b sufficient) =
  affordableRepair r (allow r a) (afford r b) sufficient

-- A route is tied to its actual observation, not an arbitrary residual.
-- Equal public observations can coexist with unequal affordable access.
data RootRoute : Set where
  inspectRoot : RootRoute

data Granted : Set where
  granted : Granted

data Denied : Set where

rootRouteValue : RootRoute → Set
rootRouteValue inspectRoot = Nat

rootRouteResidual : (r : RootRoute) → ExposureWorld → rootRouteValue r
rootRouteResidual inspectRoot = rootCount

permitted : RootRoute → Set
permitted _ = Granted

excluded : RootRoute → Set
excluded _ = Denied

withinBudget : RootRoute → Set
withinBudget _ = Granted

outsideBudget : RootRoute → Set
outsideBudget _ = Denied

accessibleRootRepair :
  AffordableRepair appearanceCount rootCount rootRouteValue rootRouteResidual
    permitted withinBudget
accessibleRootRepair = affordableRepair inspectRoot granted granted
  (D.factorsThroughImpliesFibreConstant rootCoordinateRepairs)

excludedRootRepairImpossible :
  AffordableRepair appearanceCount rootCount rootRouteValue rootRouteResidual
    excluded withinBudget → ⊥
excludedRootRepairImpossible (affordableRepair inspectRoot () b s)

unaffordableRootRepairImpossible :
  AffordableRepair appearanceCount rootCount rootRouteValue rootRouteResidual
    permitted outsideBudget → ⊥
unaffordableRootRepairImpossible (affordableRepair inspectRoot a () s)

-- A temporal commuting square asks whether the next observation can be
-- computed from the present one, not whether a world transition exists.
-- This is the existing FactorsThrough owner with a composed consumer.
TemporalSquare :
  ∀ {W W′ Surface Surface′ : Set} →
  (W → Surface) → (W → W′) → (W′ → Surface′) → Set₁
TemporalSquare before step after =
  D.FactorsThrough before (λ w → after (step w))

-- A new observation of roots is not a deterministic update of counts.
rootReopeningNeedsFineState :
  TemporalSquare appearanceCount (λ w → w) rootCount → ⊥
rootReopeningNeedsFineState = appearanceNotIndependentSupport

-- Application crosswalks: point to actual donor proofs, not new proxies.
-- ESD: available does not imply accessible; a source audit or standard is
-- not a participant outcome. A different observer may reopen this residual.
esdAvailabilityNotAccessibility :
  NF.FactorsThrough ESD.institutionalSurface ESD.situatedParticipantState → ⊥
esdAvailabilityNotAccessibility =
  ESD.institutionalSurfaceCannotDetermineSituatedParticipantState

esdAccessProvisionNotEffectiveAccessibility :
  ESDAudit.AccessProvidedCreatesEffectiveAccessibility → ⊥
esdAccessProvisionNotEffectiveAccessibility =
  ESDAudit.accessProvidedDoesNotCreateEffectiveAccessibility

workloadNotFatigue :
  NF.FactorsThrough Capacity.reportedTaskTrace Capacity.observedFatigue → ⊥
workloadNotFatigue = Capacity.workloadCannotDiagnoseFatigue

triadicAgreementNotFace :
  D.FactorsThrough Face.boundaryObserver Face.faceConsumer → ⊥
triadicAgreementNotFace = Face.triadicFaceCannotFactorThroughThreeEdges

-- Cohn's original finite fixture picks refusal, not ignorance production.
-- Detection's future provenance, the same-operation six-stage admission,
-- the climate social-cause collision, the consent/distrust duality and
-- the compatible edge-synthesis owner are imported without redefinition.
-- They are distinct consumers; no common empirical cause is inferred.
