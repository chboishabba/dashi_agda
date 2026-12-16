module DASHI.Cognition.PNF.SophonticSelectiveAuthorityExact where

-- Selective authority over the existing nine observer positions.
-- The gate is a policy coordinate, not a truth, diagnosis or neural sign.
-- No identification of the independent face with observer-cell geometry.
open import DASHI.Core.Prelude
import DASHI.Cognition.PNF.MemoryFibre as Memory
import DASHI.Reasoning.TrialecticObserverMatrix369Exact as Matrix
import DASHI.Reasoning.TrialecticBoundaryFaceNonfactorabilityExact as Face
import DASHI.Core.GenericFuturePartitionRefinementExact as Future
import DASHI.Reasoning.AttractorAlignedBranchSelectionExact as Branch
import DASHI.Reasoning.TraumaAttractorBranchRegulationExact as Regulation

open Matrix using (ObserverCell; cellAA; cellAB; cellAC; cellBA; cellBB;
  cellBC; cellCA; cellCB; cellCC)

sameCell : ObserverCell → ObserverCell → Bool
sameCell cellAA cellAA = true
sameCell cellAB cellAB = true
sameCell cellAC cellAC = true
sameCell cellBA cellBA = true
sameCell cellBB cellBB = true
sameCell cellBC cellBC = true
sameCell cellCA cellCA = true
sameCell cellCB cellCB = true
sameCell cellCC cellCC = true
sameCell _ _ = false

sameCellSelf : (c : ObserverCell) → sameCell c c ≡ true
sameCellSelf cellAA = refl
sameCellSelf cellAB = refl
sameCellSelf cellAC = refl
sameCellSelf cellBA = refl
sameCellSelf cellBB = refl
sameCellSelf cellBC = refl
sameCellSelf cellCA = refl
sameCellSelf cellCB = refl
sameCellSelf cellCC = refl

Gate : Set
Gate = ObserverCell → Bool

override : Gate → ObserverCell → Bool → Gate
override g i b j with sameCell i j
... | true = b
... | false = g j

overrideHere : (g : Gate) (i : ObserverCell) (b : Bool) →
  override g i b i ≡ b
overrideHere g i b rewrite sameCellSelf i = refl

overrideElsewhere : (g : Gate) (i j : ObserverCell) (b : Bool) →
  sameCell i j ≡ false → override g i b j ≡ g j
overrideElsewhere g i j b eq rewrite eq = refl

overrideCong : {g h : Gate} →
  ((j : ObserverCell) → g j ≡ h j) →
  (i : ObserverCell) (b : Bool) (j : ObserverCell) →
  override g i b j ≡ override h i b j
overrideCong eq i b j with sameCell i j
... | true = refl
... | false = eq j

record AuthorityState : Set where
  constructor authorityState
  field
    memory : Memory.VersionedMemory
    gate : Gate
    trialectic : Face.TrialecticState
    priorGateEdits : List (ObserverCell × Bool)

open AuthorityState public

weight : AuthorityState → Nat
weight s = Memory.actionWeight (Memory.current (memory s))

emit : Nat → Bool → Nat
emit n true = n
emit n false = zero

readAt : AuthorityState → ObserverCell → Nat
readAt s i = emit (weight s) (gate s i)

-- The old gate is retained. Releasing authority does not edit the source
-- memory or evidence, and does not automatically revise the collective face.
writeGate : AuthorityState → ObserverCell → Bool → AuthorityState
writeGate s i b = authorityState (memory s) (override (gate s) i b)
  (trialectic s) ((i , gate s i) ∷ priorGateEdits s)

release : AuthorityState → ObserverCell → AuthorityState
release s i = writeGate s i false

releaseHere : (s : AuthorityState) (i : ObserverCell) →
  readAt (release s i) i ≡ zero
releaseHere s i rewrite overrideHere (gate s) i false = refl

releaseElsewhere : (s : AuthorityState) (i j : ObserverCell) →
  sameCell i j ≡ false → readAt (release s i) j ≡ readAt s j
releaseElsewhere s i j eq rewrite overrideElsewhere (gate s) i j false eq = refl

releaseRetainsMemory : (s : AuthorityState) (i : ObserverCell) →
  memory (release s i) ≡ memory s
releaseRetainsMemory s i = refl

releaseRetainsFace : (s : AuthorityState) (i : ObserverCell) →
  trialectic (release s i) ≡ trialectic s
releaseRetainsFace s i = refl

releaseRecordsOldGate : (s : AuthorityState) (i : ObserverCell) →
  priorGateEdits (release s i) ≡ ((i , gate s i) ∷ priorGateEdits s)
releaseRecordsOldGate s i = refl

-- A reinforcement is an action-weight edit, not a semantic revision.
-- Preserve the old memory state using the existing versioned carrier.
reinforceVersion : Memory.VersionedMemory → Memory.VersionedMemory
reinforceVersion m = Memory.versionedMemory
  (Memory.reinforce (Memory.current m))
  (Memory.semanticRevisions m)
  (Memory.current m ∷ Memory.priorMemoryStates m)
  (Memory.overwriteForbidden m) (Memory.overwriteForbiddenIsTrue m)

strengthen : AuthorityState → AuthorityState
strengthen s = authorityState (reinforceVersion (memory s))
  (gate s) (trialectic s) (priorGateEdits s)

strengthenWeight : (s : AuthorityState) → weight (strengthen s) ≡ suc (weight s)
strengthenWeight s = refl

strengthenKeepsPrior : (s : AuthorityState) →
  Memory.priorMemoryStates (memory (strengthen s)) ≡
  (Memory.current (memory s) ∷ Memory.priorMemoryStates (memory s))
strengthenKeepsPrior s = refl

-- Exact behavioral quotient for the explicitly admitted action/query family.
-- Gate and weight are both necessary even at zero current weight.
-- History and the face remain retained source coordinates; this scalar
-- consumer does not read them. An additional consumer may require them.
data Action : Set where
  setGate : ObserverCell → Bool → Action
  reinforce : Action

step : Action → AuthorityState → AuthorityState
step (setGate i b) s = writeGate s i b
step reinforce s = strengthen s

SignatureEqual : AuthorityState → AuthorityState → Set
SignatureEqual s t = (weight s ≡ weight t) ×
  ((i : ObserverCell) → gate s i ≡ gate t i)

readCong : {s t : AuthorityState} → SignatureEqual s t →
  (i : ObserverCell) → readAt s i ≡ readAt t i
readCong {s} {t} (w , g) i = cong₂ emit w (g i)

stepCong : {s t : AuthorityState} → SignatureEqual s t →
  (a : Action) → SignatureEqual (step a s) (step a t)
stepCong {s} {t} (w , g) (setGate i b) =
  w , overrideCong {g = gate s} {h = gate t} g i b
stepCong {s} {t} (w , g) reinforce = cong suc w , g

FutureEqual : AuthorityState → AuthorityState → Set
FutureEqual s t = (word : List Action) (i : ObserverCell) →
  readAt (Future.run step word s) i ≡ readAt (Future.run step word t) i

-- Forward: equality survives every finite admitted edit word.
signatureSuffices : {s t : AuthorityState} →
  SignatureEqual s t → FutureEqual s t
signatureSuffices {s} {t} eq [] i = readCong {s} {t} eq i
signatureSuffices {s} {t} eq (a ∷ rest) i =
  signatureSuffices {step a s} {step a t} (stepCong {s} {t} eq a) rest i

readAfterGrant : (s : AuthorityState) (i : ObserverCell) →
  readAt (writeGate s i true) i ≡ weight s
readAfterGrant s i rewrite overrideHere (gate s) i true = refl

-- Reverse: one grant probes the underlying weight. One reinforcement
-- followed by any position read separates a latent disabled gate from an
-- enabled one, even if the original weight was zero.
weightFromFuture : {s t : AuthorityState} → FutureEqual s t → weight s ≡ weight t
weightFromFuture {s} {t} eq = trans (sym (readAfterGrant s cellAA))
  (trans (eq (setGate cellAA true ∷ []) cellAA) (readAfterGrant t cellAA))

gateFromPositiveRead : {n m : Nat} {a b : Bool} →
  n ≡ m → emit (suc n) a ≡ emit (suc m) b → a ≡ b
gateFromPositiveRead {a = true} {b = true} refl eq = refl
gateFromPositiveRead {a = false} {b = false} refl eq = refl
gateFromPositiveRead {a = true} {b = false} refl ()
gateFromPositiveRead {a = false} {b = true} refl ()

signatureNecessary : {s t : AuthorityState} →
  FutureEqual s t → SignatureEqual s t
signatureNecessary {s} {t} eq = w , λ i →
  gateFromPositiveRead {a = gate s i} {b = gate t i} w
    (eq (reinforce ∷ []) i)
  where
    w : weight s ≡ weight t
    w = weightFromFuture {s} {t} eq

-- Reuse the actual two-sided regulator. The branch-to-position association
-- and source-valid appraisal must be supplied by the caller.
decisionGate : Branch.MarginalDecision → Bool
decisionGate Branch.retainBranch = true
decisionGate Branch.pruneBranch = false

regulateAt : AuthorityState → ObserverCell →
  Regulation.TraumaBranchDeformation → Branch.Branch → AuthorityState
regulateAt s i history candidate =
  writeGate s i (decisionGate (Regulation.regulatedDecision history candidate))

-- A previously closed exploratory route may be reopened, while a trap
-- branch may be released despite pressure to keep all alternatives.
regulationReopensExploration : (s : AuthorityState) (i : ObserverCell) →
  readAt (regulateAt s i Regulation.prematureClosure Branch.exploratoryRoute) i
  ≡ weight s
regulationReopensExploration s i = readAfterGrant s i

regulationReleasesTrap : (s : AuthorityState) (i : ObserverCell) →
  readAt (regulateAt s i Regulation.branchHoarding Branch.attractiveDeadEnd) i
  ≡ zero
regulationReleasesTrap s i = releaseHere s i

regulationRetainsVersionAndFace :
  (s : AuthorityState) (i : ObserverCell)
  (history : Regulation.TraumaBranchDeformation) (candidate : Branch.Branch) →
  (memory (regulateAt s i history candidate) ≡ memory s) ×
  (trialectic (regulateAt s i history candidate) ≡ trialectic s)
regulationRetainsVersionAndFace s i history candidate = refl , refl

regulationLocalFrame :
  (s : AuthorityState) (i j : ObserverCell)
  (history : Regulation.TraumaBranchDeformation) (candidate : Branch.Branch) →
  sameCell i j ≡ false →
  readAt (regulateAt s i history candidate) j ≡ readAt s j
regulationLocalFrame s i j history candidate neq
  rewrite overrideElsewhere (gate s) i j
    (decisionGate (Regulation.regulatedDecision history candidate)) neq = refl


-- Historical appraisal coverage: a complete inventory does not imply
-- a common revision/consumer. This finite coordinate mirror uses Nat
-- labels for already validated identifiers, not a proof about hashing.
-- Distinct observation slots remain distinct; observation equality is
-- deliberately not part of this grouping. Slot completeness, evidence
-- licensing and current authority remain independently checked.
module HistoricalCoordinateCoverage where

  open import Data.Nat using (_≟_)
  open import Relation.Nullary using (yes; no)

  Scope : Set
  Scope = Nat × Nat

  data AllAt (target : Scope) : List Scope → Set where
    atEmpty : AllAt target []
    atCons : {s : Scope} {ss : List Scope} →
      s ≡ target → AllAt target ss → AllAt target (s ∷ ss)

  allAt : Scope → List Scope → Bool
  allAt target [] = true
  allAt (r , c) ((r′ , c′) ∷ ss) with r′ ≟ r | c′ ≟ c
  ... | yes _ | yes _ = allAt (r , c) ss
  ... | yes _ | no _ = false
  ... | no _ | yes _ = false
  ... | no _ | no _ = false

  falseTrue : false ≡ true → ⊥
  falseTrue ()

  allAtSound : (target : Scope) (ss : List Scope) →
    allAt target ss ≡ true → AllAt target ss
  allAtSound target [] eq = atEmpty
  allAtSound (r , c) ((r′ , c′) ∷ ss) eq with r′ ≟ r | c′ ≟ c
  ... | yes refl | yes refl = atCons refl (allAtSound (r , c) ss eq)
  ... | yes _ | no _ = ⊥-elim (falseTrue eq)
  ... | no _ | yes _ = ⊥-elim (falseTrue eq)
  ... | no _ | no _ = ⊥-elim (falseTrue eq)

  allAtComplete : (target : Scope) (ss : List Scope) →
    AllAt target ss → allAt target ss ≡ true
  allAtComplete target [] atEmpty = refl
  allAtComplete (r , c) (.((r , c)) ∷ ss) (atCons refl tail)
    with r ≟ r | c ≟ c
  ... | yes _ | yes _ = allAtComplete (r , c) ss tail
  ... | yes _ | no neq = ⊥-elim (neq refl)
  ... | no neq | yes _ = ⊥-elim (neq refl)
  ... | no neq | no _ = ⊥-elim (neq refl)

  mixedRevisionRejected :
    allAt (0 , 0) ((0 , 0) ∷ (1 , 0) ∷ []) ≡ false
  mixedRevisionRejected = refl

  mixedConsumerRejected :
    allAt (0 , 0) ((0 , 0) ∷ (0 , 1) ∷ []) ≡ false
  mixedConsumerRejected = refl

  coherentCoordinates :
    allAt (0 , 0) ((0 , 0) ∷ (0 , 0) ∷ []) ≡ true
  coherentCoordinates = refl
