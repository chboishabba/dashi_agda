module DASHI.Governance.RelationalFederationRealizedResidualExact where

-- Reality/observation/plan separation, downstream of the original LES and
-- ITIR owners. No inference of cause or authority from a discrepancy.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-identityʳ)
open import Relation.Binary.PropositionalEquality using (sym)
open import Relation.Binary.PropositionalEquality using (cong)
open import Data.Empty using (⊥)
open import Data.Vec using (Vec; []; _∷_)
import DASHI.Environment.QuantitiesConservation as Q
import DASHI.Environment.SpatialTransport as S
import DASHI.Governance.RelationalFederationLESTemporalExact as T
import DASHI.Core.IntersectionalNonFactorability as NF
import DASHI.Interop.ITIRFederatedTypedWorldProjectionExact as ITIR
import DASHI.Core.EvidenceHyperfabricExact as Evidence
import DASHI.Core.RobustInterventionAcrossHypothesesExact as Robust
import DASHI.Core.EvidenceAcquisitionSelectiveReopeningExact as Acquire
import DASHI.Governance.RelationalFederationOODALoopExact as OODA
import DASHI.Governance.RelationalFederationSystemVOptionConeExact as Option
import DASHI.Governance.FederatedSubsidiarityGovernanceExact as Base
import DASHI.Governance.RelationalFederationScopedViabilityExact as Scope

-- An exact signed discrepancy has a unique zero, and nonzero signs have
-- strictly positive magnitude. It is not a physical flow or a causal label.
data Difference : Set where
  balanced : Difference
  deficit surplus : ℕ → Difference

-- deficit k / surplus k means a magnitude of suc k.
difference : ℕ → ℕ → Difference
difference zero zero = balanced
difference (suc p) zero = deficit p
difference zero (suc q) = surplus q
difference (suc p) (suc q) = difference p q

missingGain missingLoss : Difference → ℕ
missingGain balanced = zero
missingGain (deficit _) = zero
missingGain (surplus k) = suc k
missingLoss balanced = zero
missingLoss (deficit k) = suc k
missingLoss (surplus _) = zero

-- Arithmetic reconciliation only: expected + unexplained gain equals
-- reported + unexplained loss. Neither term establishes an actual cause.
reconcile : (expected reported : ℕ) →
  expected + missingGain (difference expected reported) ≡
  reported + missingLoss (difference expected reported)
reconcile zero zero = refl
reconcile (suc p) zero = +-identityʳ (suc p)
reconcile zero (suc q) = sym (+-identityʳ (suc q))
reconcile (suc p) (suc q) = cong suc (reconcile p q)

-- Avoid any assumption that a rejected transition cannot occur.
-- This relation is supplied by the world-model producer, independent of
-- Base.Reachable and the scoped admission system.
data WorldTrace {State : Set} (Occurs : State → State → Set) :
  State → State → Set where
  done : ∀ {s} → WorldTrace Occurs s s
  next : ∀ {s m t} → Occurs s m → WorldTrace Occurs m t → WorldTrace Occurs s t

appendWorld : ∀ {State : Set} {Occurs : State → State → Set} {s m t} →
  WorldTrace Occurs s m → WorldTrace Occurs m t → WorldTrace Occurs s t
appendWorld done q = q
appendWorld (next e p) q = next e (appendWorld p q)

-- A source-addressable report is not automatically an occurrence.
-- Unknown is NOT a zero reading; absent record is NOT absent resource.
data Reading (u : Q.Unit) : Set where
  notMeasured : Reading u
  reported : Q.Quantity u → ITIR.SourceAddressableSemanticNode → Reading u

data ReadingResidual : Set where
  unresolved : ReadingResidual
  discrepancy : Difference → ReadingResidual

compareReading : ∀ {u} → Q.Quantity u → Reading u → ReadingResidual
compareReading expected notMeasured = unresolved
compareReading expected (reported q _) =
  discrepancy (difference (Q.magnitude expected) (Q.magnitude q))

missingStaysOpen : ∀ {u} (expected : Q.Quantity u) →
  compareReading expected notMeasured ≡ unresolved
missingStaysOpen _ = refl

-- Per-site residuals preserve opposite signs even if totals cancel.
siteResiduals : ∀ {u n} → Vec ℕ n → Vec (Reading u) n → Vec ReadingResidual n
siteResiduals [] [] = []
siteResiduals (x ∷ xs) (r ∷ rs) =
  compareReading (Q.qty x) r ∷ siteResiduals xs rs

-- A frame report need not satisfy a ledger, floor or admission proof.
-- The original observed data remain inspectable even if reconciliation fails.
record ReportFrame {u n} (nodes : Vec S.SpatialNode n) : Set where
  field
    reportedTime : ℕ
    readings : Vec (Reading u) n

-- Comparing a predicted frame to a report requires independent time and
-- census alignment. That alignment is not truth or proof of occurrence.
record FrameComparison {u n} {nodes : Vec S.SpatialNode n}
  (expected : T.Frame u nodes) (actual : ReportFrame {u} nodes) : Set where
  field
    timeAligned : T.time expected ≡ ReportFrame.reportedTime actual

frameResiduals : ∀ {u n} {nodes : Vec S.SpatialNode n}
  {expected : T.Frame u nodes} {actual : ReportFrame {u} nodes} →
  FrameComparison expected actual → Vec ReadingResidual n
frameResiduals {expected = expected} {actual = actual} _ =
  siteResiduals (T.stock expected) (ReportFrame.readings actual)

-- Existing acquisition owner: missing evidence opens an acquisition branch.
-- This does not itself grant access or refute a hypothesis.
missingEvidenceObligation : (target : Acquire.AcquisitionTarget) →
  Acquire.AcquisitionObligation target
missingEvidenceObligation = Acquire.obligationFromNotLocated

-- A realized world trace can be retained with no matching admitted path.
-- Comparison remains indexed to the exact candidate and actual endpoint.
record ActualFeedback {State ScopeID : Set}
  {ts : Base.TransitionSystem State} {e : Scope.ScopedExtension State ScopeID}
  {c : Scope.ScopedStepContract ts e} {s : State}
  (candidate : Option.CandidatePath c s)
  (Occurs : State → State → Set) (Observed : State → Set) : Set where
  field
    actualTarget : State
    actualHistory : WorldTrace Occurs s actualTarget
    observation : Observed actualTarget

-- Synthetic: an aggregate stock observer loses local redistribution.
data LocalFixture : Set where
  preserved relocated : LocalFixture

aggregate : LocalFixture → ℕ
aggregate _ = 4

localStock : LocalFixture → ℕ
localStock preserved = 3
localStock relocated = 0

aggregateCannotRecoverLocalStock :
  NF.FactorsThrough aggregate localStock → ⊥
aggregateCannotRecoverLocalStock =
  NF.witnessRulesOutEveryFlatFactorisation
    (NF.nonFactorabilityWitness preserved relocated refl (λ ()))

-- Existing ITIR source and authority boundaries are retained verbatim.
reportCannotCreateOccurrence : ITIR.ReportCreatesOccurrence → ⊥
reportCannotCreateOccurrence = ITIR.reportIsNotOccurrence

-- Existing dependency graph owns selective reopening. No inferred graph
-- edge from a numerical mismatch or shared timestamp.
reopenDependent :
  ∀ {Artifact : Set} {graph : Acquire.AcquisitionDependencyGraph Artifact}
    {changed target : Artifact} →
  Acquire.Depends graph changed target →
  Acquire.SelectiveAcquisitionReopening graph changed target
reopenDependent = Acquire.oneEdgeAcquisitionReopening

-- Robust comparison uses the original intervention system. Its baseline
-- is an intervention in the model, NOT required to be an admitted path:
-- ongoing ecological loss or default may make continuation nonviable.
-- Universal comparison must not pass vacuously on an empty live fibre.
record LiveRobustComparison {H A O : Set}
  (system : Robust.HypothesisInterventionSystem H A O)
  (live : H → Set) (action : A) : Set₁ where
  field
    liveWitness : H
    witnessLive : live liveWitness
    robust : Robust.RobustlyNoWorseThanBaseline system live action

restrictRobust :
  ∀ {H A O : Set} {system : Robust.HypothesisInterventionSystem H A O}
    {stronger weaker : H → Set} {action : A} →
  Robust.DeclaredRefines stronger weaker →
  (h : H) → stronger h →
  LiveRobustComparison system weaker action →
  LiveRobustComparison system stronger action
restrictRobust refines h live receipt = record
  { liveWitness = h
  ; witnessLive = live
  ; robust = Robust.robustnessSurvivesHypothesisRefinement refines
      (LiveRobustComparison.robust receipt) }

-- These witnesses describe a synthetic world where a storm interrupts
-- delivery and destroys stock. There is no authorised action requirement.
data ShockState : Set where
  waiting delivered lostInStorm : ShockState

data ShockOccurs : ShockState → ShockState → Set where
  storm : ShockOccurs waiting lostInStorm
  arrival : ShockOccurs waiting delivered

data PlannedOnly : ShockState → ShockState → Set where
  plannedArrival : PlannedOnly waiting delivered

stormNotPlanned : PlannedOnly waiting lostInStorm → ⊥
stormNotPlanned ()

stormTrace : WorldTrace ShockOccurs waiting lostInStorm
stormTrace = next storm done

shortDeliveryResidual : difference 3 0 ≡ deficit 2
shortDeliveryResidual = refl

surpriseGainResidual : difference 0 3 ≡ surplus 2
surpriseGainResidual = refl
