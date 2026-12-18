module DASHI.Education.IntersectionalPrincipleFutureLanguageExact where

-- Johl Brown / DASHI. Actual authored seven-principle constraint matrix,
-- interpreted as an explicitly candidate review-planning policy.
-- A planning request clears a pending REQUEST, not an evidence debt:
-- no source admission, participant permission, action, compliance or effect.
-- Source scholarship remains attributed in the original Alice/ESD owners;
-- Brown's formation/provenance and open-axis worlds remain separate.
open import DASHI.Core.Prelude using
  (_≡_; refl; sym; trans; subst; cong; Σ; _×_; _,_; ⊤; tt; ⊥; ⊥-elim)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String; primStringEquality)
import DASHI.Core.TypedDependencyCore as Dep
import DASHI.Core.AdmissibleReachability as Reach
import DASHI.Core.FutureObservationLanguageQuotientExact as Future
import DASHI.Core.FutureLanguageProjectionDefectExact as Defect
import DASHI.Core.FutureObservationalRefinement as Common
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as FR
import DASHI.Education.DigitalESDTransferablePedagogicalPrinciplesExact as P
import DASHI.Education.DigitalESDTransformativePrincipleMatrixExact as M
import DASHI.Education.DigitalESDPrincipleProjectionAuditExact as Audit
import DASHI.Education.DigitalESDWorldSourceCoverageCensusExact as L
import DASHI.Education.IntersectionalGovernedGenerativeOperationsExact as Ops
import DASHI.Education.DigitalESDPrincipleSurvivalAuditExact as Survival
import DASHI.Education.DigitalESDGetenetSourcePartCandidateExact as E
import DASHI.Education.DigitalESDOpenAxisStudyPartWorldExact as W
import DASHI.Education.DigitalESDSLRSourceReviewBridgeExact as SLR
import DASHI.Education.IntersectionalIndexedConsumerResidualCubeExact as Cube

-- Compare two named actions under ALL admissible suffixes, with both
-- directions of trace-language inclusion. Unlike common-trace comparison,
-- this includes a one-sided loss of admissibility.
OperationFutureEquivalent :
  {State Action Observation : Set} →
  (system : Dep.DependentActionSystem State Action) →
  (project : State → Observation) → Action → Action → Set
OperationFutureEquivalent system project u v =
  ∀ state suffix observation →
  Future.LogicalIff
    (Future.FutureObservation system project state (u ∷ suffix) observation)
    (Future.FutureObservation system project state (v ∷ suffix) observation)

prefixBlocked :
  {State Action Observation : Set}
  {system : Dep.DependentActionSystem State Action}
  {project : State → Observation} {s : State} {a : Action}
  {suffix : List Action} {o : Observation} →
  (Dep.Precondition system s a → ⊥) →
  Future.FutureObservation system project s (a ∷ suffix) o → ⊥
prefixBlocked no (Future.futureObservation end (Reach.executesCons w rest) eq) =
  no (Dep.precondition w)

domainObstruction :
  {State Action Observation : Set}
  {system : Dep.DependentActionSystem State Action}
  {project : State → Observation} {s : State} {u v : Action} →
  (w : Dep.AdmissibleAction system s u) →
  (Dep.Precondition system s v → ⊥) →
  OperationFutureEquivalent system project u v → ⊥
domainObstruction {project = project} {s = s} w no eq =
  prefixBlocked no
    (Future.forward (eq s [] (project (Dep.after w)))
      (Future.futureObservation (Dep.after w)
        (Reach.executesCons w Reach.executesNil) refl))

Constraint : Set
Constraint = M.SustainabilityConstraint

Mask : Set
Mask = Constraint → Bool

allConstraints : List Constraint
allConstraints =
  M.socialEquityAndInclusion ∷ M.epistemicAgencyAndPublicGovernance ∷
  M.environmentalLifecycleAndCircularity ∷ M.economicTCOAndProcurement ∷
  M.infrastructureOpennessAndInteroperability ∷ M.institutionalDurabilityAndMonitoring ∷
  M.intergenerationalOptionPreservation ∷ []

record Plan : Set where
  constructor plan
  field
    sourcePrinciple : P.TransferablePedagogicalPrinciple
    pending : Mask
open Plan public

initial : P.TransferablePedagogicalPrinciple → Plan
initial p = plan p (λ c → Audit.constraintConsumer c p)

sameKey : Constraint → Constraint → Bool
sameKey c d = primStringEquality (M.constraintName c) (M.constraintName d)

clearMask : Constraint → Mask → Mask
clearMask c m d with sameKey c d
... | true = false
... | false = m d

request : Constraint → Plan → Plan
request c (plan p m) = plan p (clearMask c m)

-- This is a public question-registration abstraction, not data acquisition.
-- Source identity and original obligation row remain retained by Plan.
system : Dep.DependentActionSystem Plan Constraint
system = record
  { Precondition = λ s c → pending s c ≡ true
  ; Postcondition = λ s c t → t ≡ request c s
  ; actionLabel = M.constraintName
  }

register : (s : Plan) (c : Constraint) → pending s c ≡ true →
  Dep.AdmissibleAction system s c
register s c proof = record
  { precondition = proof
  ; after = request c s
  ; postcondition = refl
  ; dependencyReceipt = "candidate question registration; review and permission not paid"
  }

-- Deliberately coarse present readout: a planning state exists.
present : Plan → ⊤
present _ = tt

-- Common admissible trace outcomes trivially agree; this loses options.
commonTraceAlwaysAgrees : (x y : Plan) → Common.FutureEquivalent system present x y
commonTraceAlwaysAgrees x y left right = refl

SamePending : Plan → Plan → Set
SamePending x y = ∀ c → pending x c ≡ pending y c

sameSym : ∀ {x y} → SamePending x y → SamePending y x
sameSym h c = sym (h c)

requestPreservesSame : ∀ {x y} (c : Constraint) →
  SamePending x y → SamePending (request c x) (request c y)
requestPreservesSame {x = plan p m} {y = plan q n} c h d with sameKey c d
... | true = refl
... | false = h d

-- Construct matching executions recursively on proof-bearing trace.
-- Only the requested obligation bit is removed; no empirical status changes.
matchExecution :
  ∀ {x y end actions} → SamePending x y →
  Reach.Executes system actions x end →
  Σ Plan (λ endY → Reach.Executes system actions y endY × SamePending end endY)
matchExecution {y = y} h Reach.executesNil =
  y , (Reach.executesNil , h)
matchExecution {y = y} h (Reach.executesCons {action = c} w rest)
  with matchExecution
    (subst (λ z → SamePending z (request c y))
      (sym (Dep.postcondition w)) (requestPreservesSame c h)) rest
... | endY , (runY , hY) =
  endY , (Reach.executesCons (register y c (trans (sym (h c)) (Dep.precondition w))) runY , hY)

matchFuture : ∀ {x y actions o} → SamePending x y →
  Future.FutureObservation system present x actions o →
  Future.FutureObservation system present y actions o
matchFuture h (Future.futureObservation end run eq) with matchExecution h run
... | endY , (runY , same) = Future.futureObservation endY runY eq

pendingImpliesFuture : ∀ {x y} → SamePending x y →
  Future.FutureObservationEquivalent system present x y
pendingImpliesFuture h = Future.futureObservationEquivalent
  (λ actions o → Future.logicalIff (matchFuture h) (matchFuture (sameSym h)))

oneRequest : (s : Plan) (c : Constraint) → pending s c ≡ true →
  Future.FutureObservation system present s (c ∷ []) tt
oneRequest s c proof = Future.futureObservation (request c s)
  (Reach.executesCons (register s c proof) Reach.executesNil) refl

oneRequestEnabled : ∀ {s c} →
  Future.FutureObservation system present s (c ∷ []) tt → pending s c ≡ true
oneRequestEnabled (Future.futureObservation end (Reach.executesCons w rest) eq) =
  Dep.precondition w

falseNotTrue : false ≡ true → ⊥
falseNotTrue ()

boolEqFromTrue : (a b : Bool) →
  (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
boolEqFromTrue true true f g = refl
boolEqFromTrue false false f g = refl
boolEqFromTrue false true f g with g refl
... | ()
boolEqFromTrue true false f g with f refl
... | ()

futureImpliesPending : ∀ {x y} →
  Future.FutureObservationEquivalent system present x y → SamePending x y
futureImpliesPending {x} {y} eq c =
  boolEqFromTrue (pending x c) (pending y c)
    (λ h → oneRequestEnabled
      (Future.forward (Future.sameFutureLanguage eq (c ∷ []) tt) (oneRequest x c h)))
    (λ h → oneRequestEnabled
      (Future.backward (Future.sameFutureLanguage eq (c ∷ []) tt) (oneRequest y c h)))

-- Exact characterization, all finite admissible words, not just tested depth.
pendingFutureIff : (x y : Plan) →
  (SamePending x y → Future.FutureObservationEquivalent system present x y)
  × (Future.FutureObservationEquivalent system present x y → SamePending x y)
pendingFutureIff x y = pendingImpliesFuture , futureImpliesPending

-- Concrete P4/P7 schedule collision on the ACTUAL matrix.
recipeView : Plan → List Ops.Operation
recipeView s = Ops.recipe (sourcePrinciple s)

supportPlan revisionPlan : Plan
supportPlan = initial P.adaptiveSupportWithLocalChoice
revisionPlan = initial P.iterativeEvidenceReturnAndRecharting

futureAxis : Constraint
futureAxis = M.intergenerationalOptionPreservation

supportFutureAbsent : pending supportPlan futureAxis ≡ true → ⊥
supportFutureAbsent ()

revisionFuturePresent : pending revisionPlan futureAxis ≡ true
revisionFuturePresent = refl

supportRevisionDefect : Defect.FutureLanguageProjectionDefect system present recipeView
supportRevisionDefect = Defect.futureLanguageProjectionDefect
  supportPlan revisionPlan Ops.sameSchedule47 (futureAxis ∷ []) tt
  (oneRequest revisionPlan futureAxis revisionFuturePresent)
  (λ w → supportFutureAbsent (oneRequestEnabled w))

sameScheduleNotFutureSafe : Future.FutureLanguageSafeProjection system present recipeView → ⊥
sameScheduleNotFutureSafe safe =
  Defect.futureLanguageDefectContradictsSafety safe supportRevisionDefect

-- Independent counter-direction: procurement cost is in P4, not P7.
costAxis : Constraint
costAxis = M.economicTCOAndProcurement

supportCostPresent : pending supportPlan costAxis ≡ true
supportCostPresent = refl

revisionCostAbsent : pending revisionPlan costAxis ≡ true → ⊥
revisionCostAbsent ()

reverseDefect : Defect.FutureLanguageProjectionDefect system present recipeView
reverseDefect = Defect.futureLanguageProjectionDefect
  revisionPlan supportPlan refl (costAxis ∷ []) tt
  (oneRequest supportPlan costAxis supportCostPresent)
  (λ w → revisionCostAbsent (oneRequestEnabled w))

-- The earlier shared schedule is not sufficient for the initial constraint
-- consumer, independently of the future-language interpretation.
initialConstraint : P.TransferablePedagogicalPrinciple → Bool
initialConstraint p = pending (initial p) futureAxis

scheduleCollision : D.ConsumerNonDescentWitness Ops.recipe initialConstraint
scheduleCollision = D.consumerNonDescentWitness
  P.adaptiveSupportWithLocalChoice P.iterativeEvidenceReturnAndRecharting
  Ops.sameSchedule47 (λ ())

scheduleNotSufficient : D.ConsumerSufficient Ops.recipe initialConstraint → ⊥
scheduleNotSufficient = D.nonDescentWitnessBlocksSufficiency scheduleCollision

-- Exact incidence union algebra, never an equality of pedagogical mechanisms.
or : Bool → Bool → Bool
or true _ = true
or false b = b

empty : Mask
empty _ = false

join : Mask → Mask → Mask
join f g c = or (f c) (g c)

unionRows : List P.TransferablePedagogicalPrinciple → Mask
unionRows [] = empty
unionRows (p ∷ ps) = join (pending (initial p)) (unionRows ps)

bits : Mask → List Bool
bits m = L.map m allConstraints

p6p7 : Mask
p6p7 = unionRows (P.contextualCustodianship ∷ P.iterativeEvidenceReturnAndRecharting ∷ [])

p6p7CoverAll : (c : Constraint) → p6p7 c ≡ true
p6p7CoverAll M.socialEquityAndInclusion = refl
p6p7CoverAll M.epistemicAgencyAndPublicGovernance = refl
p6p7CoverAll M.environmentalLifecycleAndCircularity = refl
p6p7CoverAll M.economicTCOAndProcurement = refl
p6p7CoverAll M.infrastructureOpennessAndInteroperability = refl
p6p7CoverAll M.institutionalDurabilityAndMonitoring = refl
p6p7CoverAll M.intergenerationalOptionPreservation = refl

others : P.TransferablePedagogicalPrinciple →
  List P.TransferablePedagogicalPrinciple → List P.TransferablePedagogicalPrinciple
others p [] = []
others p (q ∷ qs) with primStringEquality (P.principleName p) (P.principleName q)
... | true = others p qs
... | false = q ∷ others p qs

unionBits : List P.TransferablePedagogicalPrinciple → List (List Bool)
unionBits ps = L.map (λ qs → bits (unionRows qs)) (Audit.subsets ps)

dedup : List (List Bool) → List (List Bool)
dedup [] = []
dedup (b ∷ bs) with Audit.hasBits b bs
... | true = dedup bs
... | false = b ∷ dedup bs

unionClassCount : L.length (dedup (unionBits P.canonicalTransferablePrinciples)) ≡ 24
unionClassCount = refl

generatedByOthers : P.TransferablePedagogicalPrinciple → Bool
generatedByOthers p =
  Audit.hasBits (bits (pending (initial p)))
    (unionBits (others p P.canonicalTransferablePrinciples))

-- None of the seven existing rows can be synthesized by union of others.
sevenJoinIrreducible : L.map generatedByOthers P.canonicalTransferablePrinciples ≡
  (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ [])
sevenJoinIrreducible = refl

-- Explicit reference to independent challenge ledger, no promotion.
survivalLedger = Survival.canonicalSurvivalReceipts


-- A concrete finite code for the canonical future-language quotient.
-- No function extensionality or choice axiom needed.
record ObligationCode : Set where
  constructor obligationCode
  field equity governance lifecycle cost openness durability future : Bool

readCode : ObligationCode → Mask
readCode x M.socialEquityAndInclusion = ObligationCode.equity x
readCode x M.epistemicAgencyAndPublicGovernance = ObligationCode.governance x
readCode x M.environmentalLifecycleAndCircularity = ObligationCode.lifecycle x
readCode x M.economicTCOAndProcurement = ObligationCode.cost x
readCode x M.infrastructureOpennessAndInteroperability = ObligationCode.openness x
readCode x M.institutionalDurabilityAndMonitoring = ObligationCode.durability x
readCode x M.intergenerationalOptionPreservation = ObligationCode.future x

code : Plan → ObligationCode
code s = obligationCode
  (pending s M.socialEquityAndInclusion)
  (pending s M.epistemicAgencyAndPublicGovernance)
  (pending s M.environmentalLifecycleAndCircularity)
  (pending s M.economicTCOAndProcurement)
  (pending s M.infrastructureOpennessAndInteroperability)
  (pending s M.institutionalDurabilityAndMonitoring)
  (pending s M.intergenerationalOptionPreservation)

codeReads : (s : Plan) (c : Constraint) → readCode (code s) c ≡ pending s c
codeReads s M.socialEquityAndInclusion = refl
codeReads s M.epistemicAgencyAndPublicGovernance = refl
codeReads s M.environmentalLifecycleAndCircularity = refl
codeReads s M.economicTCOAndProcurement = refl
codeReads s M.infrastructureOpennessAndInteroperability = refl
codeReads s M.institutionalDurabilityAndMonitoring = refl
codeReads s M.intergenerationalOptionPreservation = refl

codeImpliesPending : ∀ {x y} → code x ≡ code y → SamePending x y
codeImpliesPending {x} {y} h c =
  trans (sym (codeReads x c)) (trans (cong (λ k → readCode k c) h) (codeReads y c))

pendingImpliesCode : ∀ {x y} → SamePending x y → code x ≡ code y
pendingImpliesCode h
  rewrite h M.socialEquityAndInclusion
        | h M.epistemicAgencyAndPublicGovernance
        | h M.environmentalLifecycleAndCircularity
        | h M.economicTCOAndProcurement
        | h M.infrastructureOpennessAndInteroperability
        | h M.institutionalDurabilityAndMonitoring
        | h M.intergenerationalOptionPreservation = refl

presentation : Future.FutureEquivalencePresentation system present
presentation = record
  { QuotientCode = ObligationCode
  ; classOf = code
  ; classEqualitySound = λ h → pendingImpliesFuture (codeImpliesPending h)
  ; classEqualityComplete = λ h → pendingImpliesCode (futureImpliesPending h)
  }

planningCodeSafe : Future.FutureLanguageSafeProjection system present code
planningCodeSafe = Future.futureLanguageSafeProjection
  (Future.classEqualitySound presentation)

-- A finished request queue is not a finished evidence review. Distinct
-- original principle obligations can have the same empty pending queue.
supportQueueEmpty revisionQueueEmpty : Plan
supportQueueEmpty = plan P.adaptiveSupportWithLocalChoice empty
revisionQueueEmpty = plan P.iterativeEvidenceReturnAndRecharting empty

sameEmptyQueue : code supportQueueEmpty ≡ code revisionQueueEmpty
sameEmptyQueue = refl

originalCost : Plan → Bool
originalCost s = Audit.constraintConsumer costAxis (sourcePrinciple s)

originalCostCollision : D.ConsumerNonDescentWitness code originalCost
originalCostCollision = D.consumerNonDescentWitness
  supportQueueEmpty revisionQueueEmpty refl (λ ())

queueDoesNotRecoverOriginalDebt : D.ConsumerSufficient code originalCost → ⊥
queueDoesNotRecoverOriginalDebt = D.nonDescentWitnessBlocksSufficiency originalCostCollision

-- ACTUAL Getenet source addresses, explicitly candidate discriminators.
-- A proposed mapping is a review question, not measured applicability.
-- For costs and future options the current seven local axes do not supply
-- the necessary specific outcome question; ask for open-axis refinement.
data CandidateTarget : Set where
  existingAddress : Cube.EducationAddress → CandidateTarget
  additionalQuestion : String → CandidateTarget

target : Constraint → CandidateTarget
target M.socialEquityAndInclusion =
  existingAddress (Cube.address E.eligiblePopulationAndSampling E.effectiveDisabilityAccess)
target M.epistemicAgencyAndPublicGovernance =
  existingAddress Cube.forumAuthority
target M.environmentalLifecycleAndCircularity =
  existingAddress (Cube.address E.accessibleResources E.materialEcologicalBurden)
target M.economicTCOAndProcurement =
  additionalQuestion "Same-object total cost, procurement and distribution of cost over time"
target M.infrastructureOpennessAndInteroperability =
  additionalQuestion "Actual portability, accessibility of alternatives, migration and practical exit"
target M.institutionalDurabilityAndMonitoring =
  existingAddress (Cube.address E.communityAndInteraction E.temporalInstitutionalDurability)
target M.intergenerationalOptionPreservation =
  additionalQuestion "Future options retained or lost across affected cohorts and ecological horizons"

data Work : Set where
  sourceWork : Cube.RouteKind → Work
  refineQuestions : Work

work : CandidateTarget → Work
work (existingAddress a) = sourceWork (Cube.triage a)
work (additionalQuestion _) = refineQuestions

equityWork : work (target M.socialEquityAndInclusion) ≡ sourceWork Cube.acquireMissingEvidence
equityWork = refl

governanceWork : work (target M.epistemicAgencyAndPublicGovernance) ≡ sourceWork Cube.reviewExactSource
governanceWork = refl

lifecycleWork : work (target M.environmentalLifecycleAndCircularity) ≡ sourceWork Cube.assessQuestion
lifecycleWork = refl

durabilityWork : work (target M.institutionalDurabilityAndMonitoring) ≡ sourceWork Cube.assessQuestion
durabilityWork = refl

-- Do not create a broad world axis automatically; the additional question
-- must be paid by a source/context-specific admissible scope extension.
costWork : work (target costAxis) ≡ refineQuestions
costWork = refl

futureWork : work (target futureAxis) ≡ refineQuestions
futureWork = refl

record ScopedCandidateRequest (p : P.TransferablePedagogicalPrinciple) (c : Constraint) : Set where
  constructor scopedCandidateRequest
  field
    obligationInOriginalRow : pending (initial p) c ≡ true
    proposedTarget : CandidateTarget
    targetIsExactProposal : proposedTarget ≡ target c

supportCostRequest : ScopedCandidateRequest P.adaptiveSupportWithLocalChoice costAxis
supportCostRequest = scopedCandidateRequest supportCostPresent (target costAxis) refl

revisionFutureRequest : ScopedCandidateRequest P.iterativeEvidenceReturnAndRecharting futureAxis
revisionFutureRequest = scopedCandidateRequest revisionFuturePresent (target futureAxis) refl

record ScopedPlan : Set₂ where
  constructor scopedPlan
  field
    queue : Plan
    studyWorld : W.AccountedStudyWorld E.studyScope
open ScopedPlan public

registerScoped : (s : ScopedPlan) (c : Constraint) → pending (queue s) c ≡ true → ScopedPlan
registerScoped s c proof = scopedPlan (request c (queue s)) (studyWorld s)

requestLeavesEvidenceUnchanged : (s : ScopedPlan) (c : Constraint) (proof : pending (queue s) c ≡ true) →
  studyWorld (registerScoped s c proof) ≡ studyWorld s
requestLeavesEvidenceUnchanged s c proof = refl

-- Important actual scope blocker: Getenet.studyScope currently sets
-- EvidenceBearsOn = (λ _ _ _ _ → ⊥). Thus review cannot be admitted in
-- this *candidate* scope even with external source artifacts. Upgrade the
-- relevance relation by a genuine source-specific predicate, not true.
candidateScopeCannotAdmit :
  (p : E.StudyPart E.getenetStudy) (a : E.CandidateAxis) →
  W.ReviewedPartAxisEvidence E.studyScope E.getenetStudy p a → ⊥
candidateScopeCannotAdmit p a receipt = W.relevantToThisStudyPartAndAxis receipt


-- Upgrade seam, not an invented reviewed witness. All existing study,
-- part, axis, source and enumeration fields survive verbatim. The caller
-- owns the actual source-specific, question-relative relevance predicate.
module EvidenceScopeUpgrade
  (relevance : (s : E.OriginalStudy) → E.StudyPart s → E.CandidateAxis →
    SLR.ReviewedSLRAuditObservation (W.studySource E.studyScope s) → Set) where

  upgradedScope : W.StudyWorldScope
  upgradedScope = record E.studyScope { EvidenceBearsOn = relevance }

  migrateAccount :
    (p : E.StudyPart E.getenetStudy) (a : E.CandidateAxis) →
    W.PartAxisAccounting E.studyScope E.getenetStudy p a →
    W.PartAxisAccounting upgradedScope E.getenetStudy p a
  migrateAccount p a (W.directReviewed receipt) =
    ⊥-elim (candidateScopeCannotAdmit p a receipt)
  migrateAccount p a (W.sourceReportedPendingReview s o debt) =
    W.sourceReportedPendingReview s o debt
  migrateAccount p a (W.inferredUnderConditions s c limit) =
    W.inferredUnderConditions s c limit
  migrateAccount p a (W.contestedBySources x y d) =
    W.contestedBySources x y d
  migrateAccount p a (W.notYetAssessed workRef) =
    W.notYetAssessed workRef
  migrateAccount p a (W.unmeasuredForQuestion q e) =
    W.unmeasuredForQuestion q e
  migrateAccount p a (W.sourceInaccessible s c) =
    W.sourceInaccessible s c
  migrateAccount p a (W.justifiedInapplicability q j) =
    W.justifiedInapplicability q j

  migratePreservesStatus :
    (p : E.StudyPart E.getenetStudy) (a : E.CandidateAxis)
    (old : W.PartAxisAccounting E.studyScope E.getenetStudy p a) →
    Cube.accountStatus (migrateAccount p a old) ≡ Cube.accountStatus old
  migratePreservesStatus p a (W.directReviewed receipt) =
    ⊥-elim (candidateScopeCannotAdmit p a receipt)
  migratePreservesStatus p a (W.sourceReportedPendingReview _ _ _) = refl
  migratePreservesStatus p a (W.inferredUnderConditions _ _ _) = refl
  migratePreservesStatus p a (W.contestedBySources _ _ _) = refl
  migratePreservesStatus p a (W.notYetAssessed _) = refl
  migratePreservesStatus p a (W.unmeasuredForQuestion _ _) = refl
  migratePreservesStatus p a (W.sourceInaccessible _ _) = refl
  migratePreservesStatus p a (W.justifiedInapplicability _ _) = refl

  migratedWorld : W.AccountedStudyWorld upgradedScope
  migratedWorld = W.accounted-study-world
    (λ { E.getenetStudy p a →
      migrateAccount p a (W.accounting E.studyWorld E.getenetStudy p a) })

  everyAddressStatusRetained :
    (p : E.StudyPart E.getenetStudy) (a : E.CandidateAxis) →
    Cube.accountStatus (W.accounting migratedWorld E.getenetStudy p a) ≡
    Cube.accountStatus (W.accounting E.studyWorld E.getenetStudy p a)
  everyAddressStatusRetained p a =
    migratePreservesStatus p a (W.accounting E.studyWorld E.getenetStudy p a)

  -- Admission is now expressible at the exact address, but still demands
  -- all canonical SLR, source/revision/span/membership and relevance evidence.
  admitAt : (p : E.StudyPart E.getenetStudy) (a : E.CandidateAxis) →
    W.ReviewedPartAxisEvidence upgradedScope E.getenetStudy p a →
    W.PartAxisAccounting upgradedScope E.getenetStudy p a
  admitAt p a receipt = W.directReviewed receipt

  admittedStatus : (p : E.StudyPart E.getenetStudy) (a : E.CandidateAxis)
    (receipt : W.ReviewedPartAxisEvidence upgradedScope E.getenetStudy p a) →
    Cube.accountStatus (admitAt p a receipt) ≡ Cube.reviewed
  admittedStatus p a receipt = refl
