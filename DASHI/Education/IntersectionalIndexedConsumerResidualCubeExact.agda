module DASHI.Education.IntersectionalIndexedConsumerResidualCubeExact where

-- Johl Brown / DASHI. Source-indexed methodological cube; action histories
-- are synthetic negative controls, not participant records or instructions.
-- Source donors: Leslie/Brown/Larsen 2025 DOI 10.1177/07319487241251730;
-- Getenet/Burke/Fanshawe/Brown 2026 DOI 10.1080/01587919.2026.2669288;
-- John Anthony Brown's proposal and retrospective provenance owner.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (cong; trans)
open import Agda.Builtin.List using (List; []; _∷_)
open import DASHI.Core.Prelude using (_×_; _,_)
import DASHI.Core.IntersectionalNonFactorability as F
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R
import DASHI.Core.ObserverFactorizedRefinementExact as FR
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.Core.QueryFactorisationSufficiency as Q
import DASHI.Core.TopDownObservationCalculusExact as T
import DASHI.Core.FactorsThroughCompletenessExact as Complete
import DASHI.Core.ConsumerFibreRepairExact as Repair
import DASHI.Core.GovernedDiagramCore as G
import DASHI.Core.GovernedIndexedResidualCubeExact as C
import DASHI.Education.IntersectionalGovernedGenerativeOperationsExact as A
import DASHI.Education.DigitalESDGetenetSourcePartCandidateExact as E
import DASHI.Education.DigitalESDOpenAxisStudyPartWorldExact as W
import DASHI.Culture.JohnAnthonyBrownRetrospectiveExposureProvenanceExact as B
import DASHI.Biology.ParentalFearConsumerSufficiencyBridgeExact as Fear

-- Same witness, two existing sufficiency interfaces; no new generic owner.
parentDescent : D.ConsumerNonDescentWitness A.parentalObserve A.primaryQuestion
parentDescent = D.consumerNonDescentWitness
  (F.left A.parentalViewCollision) (F.right A.parentalViewCollision)
  (F.sameFlatProjection A.parentalViewCollision)
  (F.situatedOutcomesDiffer A.parentalViewCollision)

parentNotSufficient : D.ConsumerSufficient A.parentalObserve A.primaryQuestion → ⊥
parentNotSufficient = D.nonDescentWitnessBlocksSufficiency parentDescent

parentNoDescent : D.FactorsThrough A.parentalObserve A.primaryQuestion → ⊥
parentNoDescent = D.nonDescentWitnessBlocksFactorization parentDescent

parentCollision : R.ConsumerRelevantCollision A.parentalObserve A.primaryQuestion
parentCollision = R.consumer-relevant-collision
  (D.left parentDescent) (D.right parentDescent)
  (D.sameSurface parentDescent) (D.differentOutcome parentDescent)

everyPrimaryRepairSeparates :
  ∀ {Surface : Set} {observe : A.ThreeChannelSituation → Surface} →
  D.ConsumerSufficient observe A.primaryQuestion →
  observe A.hiddenPrimaryYes ≡ observe A.hiddenPrimaryNo → ⊥
everyPrimaryRepairSeparates =
  R.everySufficientObserverSeparatesRelevantCollision parentCollision

primaryResidualRepair : R.ResidualRepair A.parentalObserve A.primaryQuestion A.primaryQuestion
primaryResidualRepair = R.residual-repair
  (O.pairRefinesRight A.parentalObserve A.primaryQuestion)

primaryStrictRepair :
  O.StrictRefinement A.parentalObserve (O.pairObserver A.parentalObserve A.primaryQuestion)
primaryStrictRepair = R.consumerRelevantResidualGivesStrictRefinement parentCollision primaryResidualRepair

primaryLeast : D.LeastSufficientConsumerObserver A.primaryQuestion
primaryLeast = D.canonicalConsumerObserverIsLeast A.primaryQuestion

fearPrior = Fear.fearOnlyNotConsumerSufficient

-- Actual source addresses are separate, never a fabricated matched cohort.
data Site : Set where
  education : E.StudyPart E.getenetStudy → E.CandidateAxis → Site
  formation : B.ExposureObservation → Site

data AccountStatus : Set where
  reviewed reported inferred contested notAssessed unmeasured inaccessible inapplicable : AccountStatus

accountStatus : ∀ {scope : W.StudyWorldScope} {s : W.Study scope}
  {p : W.Part scope s} {a : W.Axis scope} →
  W.PartAxisAccounting scope s p a → AccountStatus
accountStatus (W.directReviewed _) = reviewed
accountStatus (W.sourceReportedPendingReview _ _ _) = reported
accountStatus (W.inferredUnderConditions _ _ _) = inferred
accountStatus (W.contestedBySources _ _ _) = contested
accountStatus (W.notYetAssessed _) = notAssessed
accountStatus (W.unmeasuredForQuestion _ _) = unmeasured
accountStatus (W.sourceInaccessible _ _) = inaccessible
accountStatus (W.justifiedInapplicability _ _) = inapplicable

data SourceMetadata : Set where
  studyStatus : AccountStatus → SourceMetadata
  exposureStatus : B.ObservationTime → B.ProvenanceClass → B.EpistemicStatus → SourceMetadata

siteMetadata : Site → SourceMetadata
siteMetadata (education p a) = studyStatus (accountStatus (W.accounting E.studyWorld E.getenetStudy p a))
siteMetadata (formation o) = exposureStatus (B.observedAt o) (B.provenance o) (B.status o)

forumAuthorityReported :
  siteMetadata (education E.communityAndInteraction E.consequentialDecisionAuthority) ≡ studyStatus reported
forumAuthorityReported = refl

disabilityStrataUnmeasured :
  siteMetadata (education E.eligiblePopulationAndSampling E.effectiveDisabilityAccess) ≡ studyStatus unmeasured
disabilityStrataUnmeasured = refl

forumTemporalNotAssessed :
  siteMetadata (education E.communityAndInteraction E.temporalInstitutionalDurability) ≡ studyStatus notAssessed
forumTemporalNotAssessed = refl

recallRetained :
  siteMetadata (formation B.adultRecallOfChildhoodThreat) ≡
  exposureStatus B.adultBaselineRecall B.retrospectiveFirstPersonReport B.participantRecalled
recallRetained = refl

diaryRetained :
  siteMetadata (formation B.contemporaneousChildDiaryExample) ≡
  exposureStatus B.childhoodContemporaneous B.contemporaneousRecord B.directlyObserved
diaryRetained = refl

-- A readout of the existing source account is not a permission to act.
-- Site remains indexed; hypothetical operations do not mutate source metadata.
record Run (k : Site) : Set where
  constructor run
  field
    stageValue : A.Stage
    returnedHistory : A.History
open Run public

refresh act snapshot : ∀ {k} → Run k → Run k
refresh (run s h) = run (A.refresh s) h
act (run s h) = run (A.perform s) h
snapshot (run s h) = run s (A.history s)

cube : (k : Site) → C.Cube
cube k = record
  { A = Run k ; B = Run k ; C = Run k ; D = Run k
  ; E = Run k ; F = Run k ; H = Run k ; I = Run k
  ; x00 = refresh ; x10 = refresh ; x01 = refresh ; x11 = refresh
  ; y00 = act ; y10 = act ; y01 = act ; y11 = act
  ; z00 = snapshot ; z10 = snapshot ; z01 = snapshot ; z11 = snapshot
  }

-- Residual keeps both endpoint states (not an equality or a correction).
pairOfRoutes : ∀ {k} → (Run k → Run k) → (Run k → Run k) → Run k → Run k × Run k
pairOfRoutes f g s = f (g s) , g (f s)

faces : (k : Site) → C.Faces (cube k)
faces k = record
  { Rxy0 = λ _ → Run k × Run k ; Rxz0 = λ _ → Run k × Run k
  ; Ryz0 = λ _ → Run k × Run k ; Rxy1 = λ _ → Run k × Run k
  ; Rxz1 = λ _ → Run k × Run k ; Ryz1 = λ _ → Run k × Run k
  }

residuals : (k : Site) → C.ResidualFaces (cube k) (faces k)
residuals k = record
  { rxy0 = G.residualSquareWitness (pairOfRoutes act refresh)
  ; rxz0 = G.residualSquareWitness (pairOfRoutes snapshot refresh)
  ; ryz0 = G.residualSquareWitness (pairOfRoutes snapshot act)
  ; rxy1 = G.residualSquareWitness (pairOfRoutes act refresh)
  ; rxz1 = G.residualSquareWitness (pairOfRoutes snapshot refresh)
  ; ryz1 = G.residualSquareWitness (pairOfRoutes snapshot act)
  }

indexed : C.IndexedCube Site
indexed = record { cubeAt = cube ; facesAt = faces ; residualAt = residuals }

-- Refresh and snapshot commute exactly; action faces can be obstructed.
refreshSnapshotCommutes : ∀ {k} (s : Run k) → snapshot (refresh s) ≡ refresh (snapshot s)
refreshSnapshotCommutes (run (A.stage a r h) old) = refl

xzFlat : (k : Site) → G.CommutingSquareWitness (C.xz0 (cube k) (faces k))
xzFlat k = G.commutingSquareWitness refreshSnapshotCommutes

xzOtherFlat : (k : Site) → G.CommutingSquareWitness (C.xz1 (cube k) (faces k))
xzOtherFlat k = G.commutingSquareWitness refreshSnapshotCommutes

data Order : Set where
  xyz xzy yxz yzx zxy zyx : Order

route : ∀ {k} → Order → Run k → Run k
route {k} xyz = C.xyz (cube k)
route {k} xzy = C.xzy (cube k)
route {k} yxz = C.yxz (cube k)
route {k} yzx = C.yzx (cube k)
route {k} zxy = C.zxy (cube k)
route {k} zyx = C.zyx (cube k)

record Endpoint : Set where
  constructor endpoint
  field
    current : A.Choice
    actionHistory returned : A.History
open Endpoint public

readout : ∀ {k} → Run k → Endpoint
readout (run s h) = endpoint (A.recordedChoice s) (A.history s) h

readPath : ∀ {k} → Order → Run k → Endpoint
readPath o s = readout (route o s)

readAt : (k : Site) → Order → Run k → SourceMetadata × Endpoint
readAt k o s = siteMetadata k , readPath o s

-- The six hypothetical path answers have a compact exact consumer.
record Profile : Set where
  constructor profile
  field
    pxyz pxzy pyxz pyzx pzxy pzyx : Endpoint
open Profile public

allPaths : ∀ {k} → Run k → Profile
allPaths s = profile (readPath xyz s) (readPath xzy s)
  (readPath yxz s) (readPath yzx s) (readPath zxy s) (readPath zyx s)

freshHistory : A.Choice → A.History → A.History
freshHistory A.permits _ = A.acted
freshHistory A.refuses h = h

-- ZYX preserves (initial history, stale-action history, refreshed choice).
-- It is an audit readout of a hypothetical path, not an admissible schedule.
decode : Endpoint → Profile
decode (endpoint c stale initial) =
  profile (endpoint c fresh fresh) (endpoint c fresh initial)
    (endpoint c stale stale) (endpoint c stale stale)
    (endpoint c fresh initial) (endpoint c stale initial)
  where
  fresh = freshHistory c initial

zyxDecodesAll : ∀ {k} (s : Run k) → allPaths s ≡ decode (readPath zyx s)
zyxDecodesAll (run (A.stage A.permits A.permits A.acted) old) = refl
zyxDecodesAll (run (A.stage A.permits A.permits A.notActed) old) = refl
zyxDecodesAll (run (A.stage A.permits A.refuses A.acted) old) = refl
zyxDecodesAll (run (A.stage A.permits A.refuses A.notActed) old) = refl
zyxDecodesAll (run (A.stage A.refuses A.permits A.acted) old) = refl
zyxDecodesAll (run (A.stage A.refuses A.permits A.notActed) old) = refl
zyxDecodesAll (run (A.stage A.refuses A.refuses A.acted) old) = refl
zyxDecodesAll (run (A.stage A.refuses A.refuses A.notActed) old) = refl

zyxFactor : (k : Site) → D.FactorsThrough (readPath {k} zyx) allPaths
zyxFactor k = FR.factorizedRefinement decode zyxDecodesAll

zyxSufficient : (k : Site) → D.ConsumerSufficient (readPath {k} zyx) allPaths
zyxSufficient k = D.fibreConstantIsConsumerSufficient (D.factorsThroughImpliesFibreConstant (zyxFactor k))

allPathsFactorsBack : (k : Site) → D.FactorsThrough (allPaths {k}) (readPath zyx)
allPathsFactorsBack k = FR.factorizedRefinement pzyx (λ _ → refl)

profileLeast : (k : Site) → D.LeastSufficientConsumerObserver (allPaths {k})
profileLeast k = D.canonicalConsumerObserverIsLeast allPaths

profileQuery : Order → Profile → Endpoint
profileQuery xyz = pxyz
profileQuery xzy = pxzy
profileQuery yxz = pyxz
profileQuery yzx = pyzx
profileQuery zxy = pzxy
profileQuery zyx = pzyx

profileReadsPath : ∀ {k} (o : Order) (s : Run k) → readPath o s ≡ profileQuery o (allPaths s)
profileReadsPath xyz s = refl
profileReadsPath xzy s = refl
profileReadsPath yxz s = refl
profileReadsPath yzx s = refl
profileReadsPath zxy s = refl
profileReadsPath zyx s = refl

questions : (k : Site) → Q.InquiryQuestionFamily (Run k) Order
questions k = Q.inquiryQuestionFamily (λ _ → Endpoint) readPath


zyxStaticSufficient : (k : Site) → Q.StaticSufficient (questions k) (readPath zyx)
zyxStaticSufficient k = Q.staticSufficient
  (λ o → Q.factorsThrough (λ e → profileQuery o (decode e))
    (λ s → trans (profileReadsPath o s) (cong (profileQuery o) (zyxDecodesAll s))))

-- Current administrative choice loses consequential history and return.
auditCollisionLeft auditCollisionRight : (k : Site) → Run k
auditCollisionLeft k = run (A.stage A.refuses A.refuses A.notActed) A.notActed
auditCollisionRight k = run (A.stage A.refuses A.permits A.notActed) A.notActed

currentView : ∀ {k} → Run k → A.Choice
currentView s = current (readPath xyz s)

profileDiffers : (k : Site) → allPaths (auditCollisionLeft k) ≡ allPaths (auditCollisionRight k) → ⊥
profileDiffers k ()

currentCollision : (k : Site) → D.ConsumerNonDescentWitness (currentView {k}) allPaths
currentCollision k = D.consumerNonDescentWitness
  (auditCollisionLeft k) (auditCollisionRight k) refl (profileDiffers k)

currentNotSufficient : (k : Site) → D.ConsumerSufficient (currentView {k}) allPaths → ⊥
currentNotSufficient k = D.nonDescentWitnessBlocksSufficiency (currentCollision k)

-- Source-indexed application: the same conditional audit law applies to
-- forum authority and to the proposal's retrospective channel, WITHOUT
-- asserting the toy state actually occurred in either source.
forumAudit = zyxStaticSufficient (education E.communityAndInteraction E.consequentialDecisionAuthority)
recallAudit = zyxStaticSufficient (formation B.adultRecallOfChildhoodThreat)


-- Exact single-path minimality in the fixed family. All other single
-- path projections have an explicit non-descent witness.
initiallyActed : (k : Site) → Run k
initiallyActed k = run (A.stage A.refuses A.refuses A.acted) A.notActed

historyProfileDiffers : (k : Site) → allPaths (initiallyActed k) ≡ allPaths (auditCollisionRight k) → ⊥
historyProfileDiffers k ()

xyzCollision : (k : Site) →
  D.ConsumerNonDescentWitness (readPath {k} xyz) allPaths
xyzCollision k = D.consumerNonDescentWitness (auditCollisionLeft k)
  (auditCollisionRight k) refl (profileDiffers k)

xzyNonDescent : (k : Site) → D.ConsumerNonDescentWitness (readPath {k} xzy) allPaths
xzyNonDescent k = D.consumerNonDescentWitness (auditCollisionLeft k)
  (auditCollisionRight k) refl (profileDiffers k)

zxyNonDescent : (k : Site) → D.ConsumerNonDescentWitness (readPath {k} zxy) allPaths
zxyNonDescent k = D.consumerNonDescentWitness (auditCollisionLeft k)
  (auditCollisionRight k) refl (profileDiffers k)

yxzNonDescent : (k : Site) → D.ConsumerNonDescentWitness (readPath {k} yxz) allPaths
yxzNonDescent k = D.consumerNonDescentWitness (initiallyActed k)
  (auditCollisionRight k) refl (historyProfileDiffers k)

yzxNonDescent : (k : Site) → D.ConsumerNonDescentWitness (readPath {k} yzx) allPaths
yzxNonDescent k = D.consumerNonDescentWitness (initiallyActed k)
  (auditCollisionRight k) refl (historyProfileDiffers k)

-- A sufficient repair of the administrative summary must distinguish
-- the witnessed history, but mere separation is not globally sufficient.
auditRepairNecessary :
  (k : Site) → ∀ {Residual : Set} {extra : Run k → Residual} →
  Repair.RefinementRepairs currentView extra allPaths →
  extra (auditCollisionLeft k) ≡ extra (auditCollisionRight k) → ⊥
auditRepairNecessary k = Repair.refinementRepairSeparatesWitness (currentCollision k)

-- Stronger than a one-use path decoder: the quotient is closed under the
-- same three hypothetical operations, with explicit descended operators.
data Axis : Set where X Y Z : Axis

step : ∀ {k} → Axis → Run k → Run k
step X = refresh
step Y = act
step Z = snapshot

surfaceStep : Axis → Endpoint → Endpoint
surfaceStep X (endpoint c stale initial) = endpoint c (freshHistory c initial) initial
surfaceStep Y (endpoint c stale initial) = endpoint c stale stale
surfaceStep Z e = e

stepLaw : ∀ {k} (axis : Axis) (s : Run k) →
  readPath zyx (step axis s) ≡ surfaceStep axis (readPath zyx s)
stepLaw X (run (A.stage A.permits A.permits A.acted) old) = refl
stepLaw X (run (A.stage A.permits A.permits A.notActed) old) = refl
stepLaw X (run (A.stage A.permits A.refuses A.acted) old) = refl
stepLaw X (run (A.stage A.permits A.refuses A.notActed) old) = refl
stepLaw X (run (A.stage A.refuses A.permits A.acted) old) = refl
stepLaw X (run (A.stage A.refuses A.permits A.notActed) old) = refl
stepLaw X (run (A.stage A.refuses A.refuses A.acted) old) = refl
stepLaw X (run (A.stage A.refuses A.refuses A.notActed) old) = refl
stepLaw Y (run (A.stage A.permits A.permits A.acted) old) = refl
stepLaw Y (run (A.stage A.permits A.permits A.notActed) old) = refl
stepLaw Y (run (A.stage A.permits A.refuses A.acted) old) = refl
stepLaw Y (run (A.stage A.permits A.refuses A.notActed) old) = refl
stepLaw Y (run (A.stage A.refuses A.permits A.acted) old) = refl
stepLaw Y (run (A.stage A.refuses A.permits A.notActed) old) = refl
stepLaw Y (run (A.stage A.refuses A.refuses A.acted) old) = refl
stepLaw Y (run (A.stage A.refuses A.refuses A.notActed) old) = refl
stepLaw Z (run (A.stage A.permits A.permits A.acted) old) = refl
stepLaw Z (run (A.stage A.permits A.permits A.notActed) old) = refl
stepLaw Z (run (A.stage A.permits A.refuses A.acted) old) = refl
stepLaw Z (run (A.stage A.permits A.refuses A.notActed) old) = refl
stepLaw Z (run (A.stage A.refuses A.permits A.acted) old) = refl
stepLaw Z (run (A.stage A.refuses A.permits A.notActed) old) = refl
stepLaw Z (run (A.stage A.refuses A.refuses A.acted) old) = refl
stepLaw Z (run (A.stage A.refuses A.refuses A.notActed) old) = refl

stepDescends : (k : Site) (axis : Axis) → T.OperationDescendsThrough (readPath {k} zyx) (step axis)
stepDescends k axis = T.operationDescendsThrough (surfaceStep axis) (stepLaw axis)

stepComplete : (k : Site) (axis : Axis) → Complete.PartitionComplete (readPath {k} zyx) (step axis)
stepComplete k axis = Complete.kernelToComplete (readPath zyx) (step axis)
  (T.operationDescentPreservesOneStepObservationEquality (stepDescends k axis))

replay : ∀ {k} → List Axis → Run k → Run k
replay [] s = s
replay (axis ∷ rest) s = replay rest (step axis s)

surfaceReplay : List Axis → Endpoint → Endpoint
surfaceReplay [] e = e
surfaceReplay (axis ∷ rest) e = surfaceReplay rest (surfaceStep axis e)

replayLaw : ∀ {k} (axes : List Axis) (s : Run k) →
  readPath zyx (replay axes s) ≡ surfaceReplay axes (readPath zyx s)
replayLaw [] s = refl
replayLaw (axis ∷ rest) s = trans (replayLaw rest (step axis s))
  (cong (surfaceReplay rest) (stepLaw axis s))

futureProfileLaw : ∀ {k} (axes : List Axis) (s : Run k) →
  allPaths (replay axes s) ≡ decode (surfaceReplay axes (readPath zyx s))
futureProfileLaw axes s = trans (zyxDecodesAll (replay axes s)) (cong decode (replayLaw axes s))

futureProfileSufficient : (k : Site) (axes : List Axis) →
  D.ConsumerSufficient (readPath {k} zyx) (λ s → allPaths (replay axes s))
futureProfileSufficient k axes = D.fibreConstantIsConsumerSufficient
  (D.factorsThroughImpliesFibreConstant
    (FR.factorizedRefinement (λ e → decode (surfaceReplay axes e)) (futureProfileLaw axes)))

-- Not a world reconstruction, nor sufficient for ALL questions.
-- Once historical action is true, the stale recorded choice is erased
-- by the audit quotient, although it differs before the hypothetical run.
data CurrentRecordExample : Set where leftRecord rightRecord : CurrentRecordExample

recordExample : (k : Site) → CurrentRecordExample → Run k
recordExample k leftRecord = run (A.stage A.refuses A.refuses A.acted) A.notActed
recordExample k rightRecord = run (A.stage A.refuses A.permits A.acted) A.notActed

presentRecord : ∀ {k} → Run k → A.Choice
presentRecord s = A.recordedChoice (stageValue s)

presentRecordDiffers : (k : Site) →
  presentRecord (recordExample k leftRecord) ≡ presentRecord (recordExample k rightRecord) → ⊥
presentRecordDiffers k ()

auditNotPresentRecord : (k : Site) →
  D.ConsumerNonDescentWitness (readPath {k} zyx) presentRecord
auditNotPresentRecord k = D.consumerNonDescentWitness
  (recordExample k leftRecord) (recordExample k rightRecord) refl (presentRecordDiffers k)
