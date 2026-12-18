module DASHI.Governance.AgnotologyAdmissibleFaceSuccessorExact where

open import DASHI.Core.Prelude
import DASHI.Core.TypedDependencyCore as T
import DASHI.Core.AdmissibleReachability as Reach
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.Foundations.RelationalStageTwelveSiteExact as Site
import DASHI.Reasoning.TrialecticThreeCellHyperformSynthesisExact as Cell
import DASHI.Reasoning.TrialecticGrothendieckThreeCellDescentExact as G
import DASHI.Reasoning.TrialecticGrothendieckAttachedTwoCellDescentExact as A
import DASHI.Reasoning.TrialecticSetEffectiveDescentExact as Effective
import DASHI.Reasoning.TrialecticBoundaryFaceNonfactorabilityExact as Face
import DASHI.Reasoning.TrialecticPolicyIndexedAllDepthIterationExact as Policy
import DASHI.Reasoning.TrialecticBraidedTwoEyedCoordinationExact as Braided

-- Original DASHI application, 2026-12-08, ChatGPT assistance.
-- Reuse existing structured face join and effective descent. New obligation:
-- same-action local receipts, actual successor compatibility, and a
-- separately supplied joint face/authority gate on the exact transition.
-- No empirical permission or new face algebra is asserted.

State : Set
State = A.AttachedTrialecticTwoCell

Edge : Set
Edge = Cell.CellDialectic

ab bc ca : State → Edge
ab s = Site.localAB (A.locals (A.descended s))
bc s = Site.localBC (A.locals (A.descended s))
ca s = Site.localCA (A.locals (A.descended s))

record LocalSystems (Action : Set) : Set₁ where
  field
    abSystem bcSystem caSystem : T.DependentActionSystem Edge Action
open LocalSystems public

-- An already-existing local admissible action for each of the three actual
-- source restrictions, all indexed by the same action.
record LocalMoves {Action : Set} (systems : LocalSystems Action)
    (source : State) (action : Action) : Set where
  constructor localMoves
  field
    moveAB : T.AdmissibleAction (abSystem systems) (ab source) action
    moveBC : T.AdmissibleAction (bcSystem systems) (bc source) action
    moveCA : T.AdmissibleAction (caSystem systems) (ca source) action
open LocalMoves public

successorLocals :
  ∀ {Action : Set} {systems : LocalSystems Action}
    {source : State} {action : Action} →
  LocalMoves systems source action → Site.TriadicLocals Edge
successorLocals moves = Site.triadic-locals
  (T.after (moveAB moves)) (T.after (moveBC moves)) (T.after (moveCA moves))

SuccessorCompatible :
  ∀ {Action : Set} {systems : LocalSystems Action}
    {source : State} {action : Action} →
  LocalMoves systems source action → Set
SuccessorCompatible moves =
  Site.CompatibleOnTriadicCover G.cellOverlapSystem (successorLocals moves)

gluedSuccessor :
  ∀ {Action : Set} {systems : LocalSystems Action}
    {source : State} {action : Action} →
  (moves : LocalMoves systems source action) →
  SuccessorCompatible moves → Face.TriadicFaceRelation → State
gluedSuccessor moves compatible face =
  A.attachFace (A.descend (successorLocals moves) compatible) face

-- Joint successor evidence is a caller-supplied, same-object relation,
-- not Top by default; it can include scope, permission and face mediation.
record SuccessorEvidence {Action : Set} (systems : LocalSystems Action)
    (Joint : State → Action → State → Set)
    (source : State) (action : Action) (target : State) : Set where
  constructor successorEvidence
  field
    moves : LocalMoves systems source action
    compatible : SuccessorCompatible moves
    nextFace : Face.TriadicFaceRelation
    targetExact : target ≡ gluedSuccessor moves compatible nextFace
    jointReceipt : Joint source action target
open SuccessorEvidence public

-- Same local transitions can be embedded in an actual global action
-- only with both the global precondition and same-successor joint receipt.
globalSystem :
  ∀ {Action : Set} →
  (systems : LocalSystems Action) →
  (Allowed : State → Action → Set) →
  (Joint : State → Action → State → Set) →
  (Action → String) → T.DependentActionSystem State Action
globalSystem systems Allowed Joint label = record
  { Precondition = Allowed
  ; Postcondition = SuccessorEvidence systems Joint
  ; actionLabel = label
  }

admitGluedSuccessor :
  ∀ {Action : Set} {systems : LocalSystems Action}
    {Allowed : State → Action → Set} {Joint : State → Action → State → Set}
    {label : Action → String} {source : State} {action : Action} →
  (moves : LocalMoves systems source action) →
  (compatible : SuccessorCompatible moves) →
  (face : Face.TriadicFaceRelation) →
  Allowed source action →
  Joint source action (gluedSuccessor moves compatible face) →
  T.AdmissibleAction (globalSystem systems Allowed Joint label) source action
admitGluedSuccessor moves compatible face allowed joint = record
  { precondition = allowed
  ; after = gluedSuccessor moves compatible face
  ; postcondition = successorEvidence moves compatible face refl joint
  ; dependencyReceipt = "same-action local receipts, successor overlap and joint gate"
  }

-- Project the global successor back to each exact local after-state.
successorRecoversAB :
  ∀ {Action : Set} {systems : LocalSystems Action}
    {Joint : State → Action → State → Set} {source target : State} {action : Action} →
  (evidence : SuccessorEvidence systems Joint source action target) →
  ab target ≡ T.after (moveAB (moves evidence))
successorRecoversAB evidence = cong ab (targetExact evidence)

successorRecoversBC :
  ∀ {Action : Set} {systems : LocalSystems Action}
    {Joint : State → Action → State → Set} {source target : State} {action : Action} →
  (evidence : SuccessorEvidence systems Joint source action target) →
  bc target ≡ T.after (moveBC (moves evidence))
successorRecoversBC evidence = cong bc (targetExact evidence)

successorRecoversCA :
  ∀ {Action : Set} {systems : LocalSystems Action}
    {Joint : State → Action → State → Set} {source target : State} {action : Action} →
  (evidence : SuccessorEvidence systems Joint source action target) →
  ca target ≡ T.after (moveCA (moves evidence))
successorRecoversCA evidence = cong ca (targetExact evidence)

-- Local moves are not a global permission. A refuted joint gate blocks
-- every target for this action even when some local transitions exist.
noJointReceiptBlocksGlobalAction :
  ∀ {Action : Set} {systems : LocalSystems Action}
    {Allowed : State → Action → Set} {Joint : State → Action → State → Set}
    {label : Action → String} {source : State} {action : Action} →
  ((target : State) → Joint source action target → ⊥) →
  T.AdmissibleAction (globalSystem systems Allowed Joint label) source action → ⊥
noJointReceiptBlocksGlobalAction noJoint receipt =
  noJoint (T.after receipt) (jointReceipt (T.postcondition receipt))

-- Existing face witness is reused directly, not a new parity fixture.
ordinaryDescentNotFace :
  D.FactorsThrough A.ordinaryDescentObserver A.twoCellConsumer → ⊥
ordinaryDescentNotFace = A.attachedTwoCellDoesNotDescendFromOrdinaryBoundary

-- A synthetic admissibility question on the existing attached states:
-- the gate accepts reciprocal face only. This is a declared audit rule,
-- not a diagnosis of real relations or a sufficient test for legitimacy.
faceGate : State → Bool
faceGate s with A.face s
... | Face.reciprocalFace = true
... | Face.coerciveFace = false
... | Face.underdeterminedFace = false

boundaryNotFaceGate : D.FactorsThrough A.ordinaryDescentObserver faceGate → ⊥
boundaryNotFaceGate =
  D.nonDescentWitnessBlocksFactorization
    (D.consumerNonDescentWitness A.reciprocalAttachedTwoCell
      A.underdeterminedAttachedTwoCell refl (λ ()))

faceGateDecoder : Face.TriadicFaceRelation → Bool
faceGateDecoder Face.reciprocalFace = true
faceGateDecoder Face.coerciveFace = false
faceGateDecoder Face.underdeterminedFace = false

faceRepairsGate :
  D.FactorsThrough (O.pairObserver A.ordinaryDescentObserver A.twoCellConsumer) faceGate
faceRepairsGate = F.factorizedRefinement
  (λ v → faceGateDecoder (proj₂ v)) proof
  where
    proof : (s : State) → faceGate s ≡ faceGateDecoder (A.twoCellConsumer s)
    proof s with A.face s
    ... | Face.reciprocalFace = refl
    ... | Face.coerciveFace = refl
    ... | Face.underdeterminedFace = refl

-- No strict equality of proof-bearing global realizations, no automatic
-- policy selection, no transfer of authority from one strand to another.
