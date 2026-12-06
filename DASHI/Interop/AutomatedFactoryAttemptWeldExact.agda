module DASHI.Interop.AutomatedFactoryAttemptWeldExact where

-- Local DASHI weld, motivated by ITIR-suite PR #75 and SeaMeInIt's
-- artifact/observation distinction. Reuses the existing scoped verifier
-- and history-indexed OODA contracts; no new scheduler or truth oracle.
-- Source: https://github.com/chboishabba/ITIR-suite/pull/75
-- https://github.com/chboishabba/SeaMeInIt/blob/main/docs/seam_pipeline_intended_vs_observed.md

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.Empty using (⊥)
import DASHI.Cognition.Teleodynamics.ScopedVerifierArchitectureExact as V
import DASHI.Cognition.Teleodynamics.VerifiedArtifactTransitionExact as Artifact
import DASHI.Core.HistoryIndexedProofExperimentActionLoopExact as OODA

record AttemptKey : Set where
  constructor attemptKey
  field
    objective frontier context action policy attempt : String

-- These are indexed *evidence inputs*. Authentication, durable CAS and
-- real tool execution must be paid at the native boundary.
record Prepared (k : AttemptKey) : Set where
  constructor prepared
  field durableAttemptRef : String
        admissionRef : String

record Observation (k : AttemptKey) : Set where
  constructor observation
  field artifactRef observationRef : String

data Phase (k : AttemptKey) : Set where
  ready : Phase k
  pending : Prepared k → Phase k
  held : Prepared k → Phase k
  observed : Observation k → Phase k
  rejected : Observation k → Phase k
  accepted : Observation k → Phase k

record ExactCheck {k : AttemptKey}
    (validator : V.ScopedValidator (Observation k))
    (o : Observation k) : Set where
  constructor exactCheck
  field receipt : V.ValidationReceipt validator o

-- Only preparation carries a dispatch licence. An unknown/held attempt
-- can acquire observation by reconciliation, not by issuing a new action.
data Submit {k : AttemptKey} : Phase k → Set where
  submitPrepared : (p : Prepared k) → Submit (pending p)

heldCannotSubmit : ∀ {k} {p : Prepared k} → Submit (held p) → ⊥
heldCannotSubmit ()

observedCannotSubmit : ∀ {k} {o : Observation k} → Submit (observed o) → ⊥
observedCannotSubmit ()

-- The native driver may use the pending licence only on the fresh CAS
-- edge, never by replaying a persisted pending state after restart.
data FreshEdge {k : AttemptKey} : Phase k → Phase k → Set where
  prepareEdge : (p : Prepared k) → FreshEdge ready (pending p)

freshEdgeStartsReady : ∀ {k} {a b : Phase k} → FreshEdge a b → a ≡ ready
freshEdgeStartsReady (prepareEdge _) = refl

noFreshEdgeFromPending : ∀ {k} {p : Prepared k} {b} →
  FreshEdge (pending p) b → ⊥
noFreshEdgeFromPending ()

noFreshEdgeFromHeld : ∀ {k} {p : Prepared k} {b} →
  FreshEdge (held p) b → ⊥
noFreshEdgeFromHeld ()

data Transition {k : AttemptKey}
    (validator : V.ScopedValidator (Observation k)) :
    Phase k → Phase k → Set where
  prepare : (p : Prepared k) → Transition validator ready (pending p)
  uncertain : (p : Prepared k) → Transition validator (pending p) (held p)
  completion : (p : Prepared k) (o : Observation k) →
    Transition validator (pending p) (observed o)
  reconcile : (p : Prepared k) (o : Observation k) →
    Transition validator (held p) (observed o)
  reject : (o : Observation k) →
    Transition validator (observed o) (rejected o)
  accept : (o : Observation k) → ExactCheck validator o →
    Transition validator (observed o) (accepted o)

acceptanceRequiresExactCheck :
  ∀ {k} {v : V.ScopedValidator (Observation k)} {a o} →
  Transition v a (accepted o) → V.ValidationReceipt v o
acceptanceRequiresExactCheck (accept _ c) = ExactCheck.receipt c

acceptedClaimPaid :
  ∀ {k} {v : V.ScopedValidator (Observation k)} {a o} →
  Transition v a (accepted o) → V.Claim v o
acceptedClaimPaid t = V.claimPaid (acceptanceRequiresExactCheck t)

heldCannotAcceptDirectly :
  ∀ {k} {v : V.ScopedValidator (Observation k)} {p o} →
  Transition v (held p) (accepted o) → ⊥
heldCannotAcceptDirectly ()

-- A different source/attempt coordinate needs equality, not a receipt
-- reused by display title or a matching textual outcome.
transportCheck :
  ∀ {k} {v : V.ScopedValidator (Observation k)} {a b} →
  a ≡ b → ExactCheck v a → ExactCheck v b
transportCheck refl c = c

differentArtifactCannotTransfer :
  ∀ {k} {v : V.ScopedValidator (Observation k)} {a b} →
  (a ≡ b → ⊥) → a ≡ b → ExactCheck v a → ⊥
differentArtifactCannotTransfer unequal eq _ = unequal eq


-- One lead's published contract and the asynchronous worker operation are
-- source-bound coordinates, not new scheduling authority. A launch is only
-- an acknowledgement; the existing scoped validator must still see the
-- actual observation. Native journal persistence and host identity remain
-- explicit external obligations.
record LeadContract (k : AttemptKey) : Set where
  constructor leadContract
  field planRevision taskRef baseRevision acceptanceRef : String

record StartedOperation (k : AttemptKey) : Set where
  constructor startedOperation
  field contract : LeadContract k
        externalThread externalRun : String

record BoundObservation {k : AttemptKey}
    (op : StartedOperation k) : Set where
  constructor boundObservation
  field result : Observation k

data LaunchCreatesAcceptance {k : AttemptKey}
    (op : StartedOperation k) : Set where

launchAloneDoesNotAccept : ∀ {k} {op : StartedOperation k} →
  LaunchCreatesAcceptance op → ⊥
launchAloneDoesNotAccept ()

transportBoundObservation : ∀ {k} {a b : StartedOperation k} →
  a ≡ b → BoundObservation a → BoundObservation b
transportBoundObservation refl o = o

foreignOperationCannotTransfer : ∀ {k} {a b : StartedOperation k} →
  (a ≡ b → ⊥) → a ≡ b → BoundObservation a → ⊥
foreignOperationCannotTransfer unequal eq _ = unequal eq


-- A native operator workbench reads its context and residual frontier in
-- one transaction. The factory must retain the same source scope and exact
-- capsule coordinate rather than join independent "latest" projections.
record ContextCoordinate : Set where
  constructor contextCoordinate
  field familyRef queryRef consumerRef capsuleDigest : String

record ContextReadback (c : ContextCoordinate) : Set where
  constructor contextReadback
  field workbenchDigest : String

record NativeFrontier (c : ContextCoordinate) : Set where
  constructor nativeFrontier
  field frontierRef : String

record FactoryContextInput (c : ContextCoordinate) : Set where
  constructor factoryContextInput
  field
    context : ContextReadback c
    frontier : NativeFrontier c

transportNativeFrontier : ∀ {a b : ContextCoordinate} →
  a ≡ b → NativeFrontier a → NativeFrontier b
transportNativeFrontier refl f = f

foreignCapsuleCannotJoin : ∀ {a b : ContextCoordinate} →
  (a ≡ b → ⊥) → a ≡ b → NativeFrontier a → ⊥
foreignCapsuleCannotJoin unequal eq _ = unequal eq

-- This is scope correspondence, not a proof of source completeness or
-- of truth. Actual transaction provenance, replay and independent
-- verification are external obligations at the native boundary.


-- SMII operator-tree replay is a scoped digital parent-surgery check.
-- Existing materialization and backend evaluation owners supply the
-- witness; no numerical or physical validity is inferred here.
record PanelReplayCoordinate : Set where
  constructor panelReplayCoordinate
  field panelReceiptDigest meshDigest seamDigest panelRef treeRef : String

record MeasuredPanelReplay (c : PanelReplayCoordinate) : Set where
  constructor measuredPanelReplay
  field actualReceiptDigest : String

transportPanelReplay : ∀ {a b : PanelReplayCoordinate} →
  a ≡ b → MeasuredPanelReplay a → MeasuredPanelReplay b
transportPanelReplay refl r = r

foreignPanelReplayCannotTransfer : ∀ {a b : PanelReplayCoordinate} →
  (a ≡ b → ⊥) → a ≡ b → MeasuredPanelReplay a → ⊥
foreignPanelReplayCannotTransfer unequal eq _ = unequal eq

-- A replay receipt alone supplies neither manufactured assembly nor
-- physical wear/ROM/deployment evidence.


-- Remote provider completion is bound to both operation and conversation.
-- The adapter can transport a returned answer only at that coordinate;
-- it may not recover a missing answer from an arbitrary later message.
record RemoteTurnCoordinate : Set where
  constructor remoteTurnCoordinate
  field conversationRef operationRef : String

record CompletedRemoteTurn (c : RemoteTurnCoordinate) : Set where
  constructor completedRemoteTurn
  field attributableAnswer : String

transportRemoteTurn : ∀ {a b : RemoteTurnCoordinate} →
  a ≡ b → CompletedRemoteTurn a → CompletedRemoteTurn b
transportRemoteTurn refl r = r

foreignRemoteTurnCannotTransfer : ∀ {a b : RemoteTurnCoordinate} →
  (a ≡ b → ⊥) → a ≡ b → CompletedRemoteTurn a → ⊥
foreignRemoteTurnCannotTransfer unequal eq _ = unequal eq
