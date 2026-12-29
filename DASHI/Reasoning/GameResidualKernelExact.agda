module DASHI.Reasoning.GameResidualKernelExact where

open import DASHI.Core.Prelude
import DASHI.Core.QueryIndexedProjectionAdequacyExact as Q
import DASHI.Foundations.Base369BinaryTernaryRefinement as B
import Data.Nat as N
import Data.Nat.Properties as NP
import Data.List as GL

-- Direct consumer of the existing 2^a 3^b refinement owner.
chessBoardResolution : B.Resolution23
chessBoardResolution = B.resolution23 6 0

chessBoardCount : B.sectorCount chessBoardResolution ≡ 64
chessBoardCount = refl

-- A fixed board with kings on e1/e8 and white rook on h1, White to move,
-- no other pieces and no en passant. Castling right differs. In this
-- fixture the path is clear and not attacked. This is the abstract rule
-- coordinate, not yet an Agda implementation of the full legal move test.
data CastleState : Set where rightPresent rightAbsent : CastleState
data Placement : Set where samePlacement : Placement
data CastleQuery : Set where castleQuery : CastleQuery

placement : CastleState → Placement
placement _ = samePlacement

castleAnswer : CastleQuery → CastleState → Bool
castleAnswer castleQuery rightPresent = true
castleAnswer castleQuery rightAbsent = false

castleSemantics : Q.QuerySemantics CastleState CastleQuery Bool
castleSemantics = Q.querySemantics castleAnswer

placementDefect : Q.QueryAdequacyDefect placement castleSemantics castleQuery
placementDefect = Q.queryAdequacyDefect
  {project = placement} {semantics = castleSemantics} {query = castleQuery}
  rightPresent rightAbsent refl (λ ())

placementCannotDecideCastle :
  Q.AdequateFor placement castleSemantics castleQuery → ⊥
placementCannotDecideCastle = Q.queryAdequacyDefectBlocksFactorisation
  {project = placement} {semantics = castleSemantics} {query = castleQuery}
  placementDefect

-- The full fixture coordinate is sufficient; in the general game the
-- producer must establish adequacy of its actual dependency projection.
fullCastleAdequate : Q.AdequateFor (λ (s : CastleState) → s) castleSemantics castleQuery
fullCastleAdequate = Q.factorsForQuery
  {project = λ s → s} {semantics = castleSemantics} {query = castleQuery}
  (castleAnswer castleQuery) (λ _ → refl)

-- Retain a cached consumer answer ONLY when its adequate observation agrees.
-- Adequacy is a proof about the consumer, not inferred from a refresh mask.
retainSound :
  ∀ {State Observation Query Answer : Set}
  (p : State → Observation) (sem : Q.QuerySemantics State Query Answer)
  (q : Query) (old new : State) →
  ((a : Observation → Answer) →
    ((s : State) → Q.answer sem q s ≡ a (p s)) →
    p old ≡ p new → Q.answer sem q old ≡ Q.answer sem q new)
retainSound p sem q old new a factor same =
  trans (factor old) (trans (cong a same) (sym (factor new)))

-- Scores may be order-preservingly shifted to natural numbers for this
-- comparison. This theorem does not generate or calibrate the bounds.
strictIntervalDominance :
  (loser upper lower winner : N.ℕ) →
  loser N.≤ upper → upper N.< lower → lower N.≤ winner →
  loser N.< winner
strictIntervalDominance loser upper lower winner lu ul lw =
  NP.<-≤-trans (NP.≤-<-trans lu ul) lw


-- Go positional superko: the same current board and side-to-move can
-- have different recapture legality when the proposed successor occurred
-- in only one history. This is the abstract rule-coordinate fixture;
-- native reachability and full board transition correspondence are separate.
data GoHistoryState : Set where successorSeen successorUnseen : GoHistoryState
data GoPlacementTurn : Set where sameGoPlacementTurn : GoPlacementTurn
data GoQuery : Set where recaptureQuery : GoQuery

goPlacementTurn : GoHistoryState → GoPlacementTurn
goPlacementTurn _ = sameGoPlacementTurn

goAnswer : GoQuery → GoHistoryState → Bool
goAnswer recaptureQuery successorSeen = false
goAnswer recaptureQuery successorUnseen = true

goSemantics : Q.QuerySemantics GoHistoryState GoQuery Bool
goSemantics = Q.querySemantics goAnswer

goHistoryDefect : Q.QueryAdequacyDefect goPlacementTurn goSemantics recaptureQuery
goHistoryDefect = Q.queryAdequacyDefect
  {project = goPlacementTurn} {semantics = goSemantics} {query = recaptureQuery}
  successorSeen successorUnseen refl (λ ())

goPlacementCannotDecideRecapture :
  Q.AdequateFor goPlacementTurn goSemantics recaptureQuery → ⊥
goPlacementCannotDecideRecapture = Q.queryAdequacyDefectBlocksFactorisation
  {project = goPlacementTurn} {semantics = goSemantics} {query = recaptureQuery}
  goHistoryDefect

goHistoryCoordinateAdequate :
  Q.AdequateFor (λ (s : GoHistoryState) → s) goSemantics recaptureQuery
goHistoryCoordinateAdequate = Q.factorsForQuery
  {project = λ s → s} {semantics = goSemantics} {query = recaptureQuery}
  (goAnswer recaptureQuery) (λ _ → refl)

-- Exact pointwise inverse on an admitted capture delta. Local role is
-- exclusive: a coordinate is untouched, newly placed, or captured.
-- The constructor determines both original and successor occupation.
data GoCell : Set where emptyCell blackCell whiteCell : GoCell
data GoPointDelta : Set where
  unchanged : GoCell → GoPointDelta
  blackPlaced whitePlaced blackCaptured whiteCaptured : GoPointDelta

goBefore : GoPointDelta → GoCell
goBefore (unchanged c) = c
goBefore blackPlaced = emptyCell
goBefore whitePlaced = emptyCell
goBefore blackCaptured = blackCell
goBefore whiteCaptured = whiteCell

goAfter : GoPointDelta → GoCell
goAfter (unchanged c) = c
goAfter blackPlaced = blackCell
goAfter whitePlaced = whiteCell
goAfter blackCaptured = emptyCell
goAfter whiteCaptured = emptyCell

-- Residual does not retain the value of an unchanged point.
data GoUndoTag : Set where keepPoint removePlacement restoreBlack restoreWhite : GoUndoTag
goUndoTag : GoPointDelta → GoUndoTag
goUndoTag (unchanged _) = keepPoint
goUndoTag blackPlaced = removePlacement
goUndoTag whitePlaced = removePlacement
goUndoTag blackCaptured = restoreBlack
goUndoTag whiteCaptured = restoreWhite

goUndoCell : GoUndoTag → GoCell → GoCell
goUndoCell keepPoint c = c
goUndoCell removePlacement _ = emptyCell
goUndoCell restoreBlack _ = blackCell
goUndoCell restoreWhite _ = whiteCell

goPointReopen : (d : GoPointDelta) → goUndoCell (goUndoTag d) (goAfter d) ≡ goBefore d
goPointReopen (unchanged _) = refl
goPointReopen blackPlaced = refl
goPointReopen whitePlaced = refl
goPointReopen blackCaptured = refl
goPointReopen whiteCaptured = refl

goBoardPointReopen : ∀ {Point : Set} (d : Point → GoPointDelta) (p : Point) →
  goUndoCell (goUndoTag (d p)) (goAfter (d p)) ≡ goBefore (d p)
goBoardPointReopen d p = goPointReopen (d p)


------------------------------------------------------------------------
-- Chronology versus search observation: exact pointwise count transport.
-- Equality of the actual Rust canonical count vectors and correspondence
-- to legal chess transitions remains an independent executable weld.

incrementIf : Bool → Nat → Nat
incrementIf false n = n
incrementIf true n = suc n

countStep : ∀ {Key : Set} → (Key → Key → Bool) →
  (Key → Nat) → Key → Key → Nat
countStep eq counts next probe = incrementIf (eq next probe) (counts probe)

countStepCong :
  ∀ {Key : Set} (eq : Key → Key → Bool)
  (a b : Key → Nat) (next : Key) →
  ((probe : Key) → a probe ≡ b probe) →
  (probe : Key) → countStep eq a next probe ≡ countStep eq b next probe
countStepCong eq a b next same probe =
  cong (incrementIf (eq next probe)) (same probe)

halfmoveStep : Bool → Nat → Nat
halfmoveStep false n = suc n
halfmoveStep true n = 0

halfmoveStepCong : (reset : Bool) (a b : Nat) →
  a ≡ b → halfmoveStep reset a ≡ halfmoveStep reset b
halfmoveStepCong reset a b same = cong (halfmoveStep reset) same

-- Same placement but different repetition multiplicities: draw claim
-- differs. Abstract fixture only, not a proof of legal reachability.
data RepetitionFixture : Set where firstOccurrence thirdOccurrence : RepetitionFixture
data RepetitionQuery : Set where claimQuery : RepetitionQuery

repetitionPlacement : RepetitionFixture → Placement
repetitionPlacement _ = samePlacement

repetitionAnswer : RepetitionQuery → RepetitionFixture → Bool
repetitionAnswer claimQuery firstOccurrence = false
repetitionAnswer claimQuery thirdOccurrence = true

repetitionSemantics : Q.QuerySemantics RepetitionFixture RepetitionQuery Bool
repetitionSemantics = Q.querySemantics repetitionAnswer

repetitionPlacementDefect :
  Q.QueryAdequacyDefect repetitionPlacement repetitionSemantics claimQuery
repetitionPlacementDefect = Q.queryAdequacyDefect
  {project = repetitionPlacement} {semantics = repetitionSemantics} {query = claimQuery}
  firstOccurrence thirdOccurrence refl (λ ())

repetitionPlacementCannotDecideClaim :
  Q.AdequateFor repetitionPlacement repetitionSemantics claimQuery → ⊥
repetitionPlacementCannotDecideClaim = Q.queryAdequacyDefectBlocksFactorisation
  {project = repetitionPlacement} {semantics = repetitionSemantics} {query = claimQuery}
  repetitionPlacementDefect

-- Frame channels: a proof of unchanged placement alone cannot establish
-- unchanged metadata; neither is the metadata channel a substitute for placement.
record FrameObservation (Spatial Metadata : Set) : Set where
  constructor frameObservation
  field
    spatial : Spatial
    metadata : Metadata

frameObservationCong :
  ∀ {Spatial Metadata : Set} (a b : Spatial) (m n : Metadata) →
  a ≡ b → m ≡ n →
  frameObservation a m ≡ frameObservation b n
frameObservationCong a b m n refl refl = refl


------------------------------------------------------------------------
-- Positional superko is a set observation, not a multiplicity observation.
-- For equal membership predicates, insertion and every finite sequence of
-- insertions preserve equality pointwise. Pass leaves this predicate alone.
goSeenInsert : ∀ {Key : Set} → (Key → Key → Bool) →
  (Key → Bool) → Key → Key → Bool
goSeenInsert eq seen next probe with eq next probe
... | true = true
... | false = seen probe

goSeenInsertCong : ∀ {Key : Set} (eq : Key → Key → Bool)
  (a b : Key → Bool) (next : Key) →
  ((probe : Key) → a probe ≡ b probe) →
  (probe : Key) → goSeenInsert eq a next probe ≡ goSeenInsert eq b next probe
goSeenInsertCong eq a b next same probe with eq next probe
... | true = refl
... | false = same probe

goSeenReject : Bool → Bool
goSeenReject true = false
goSeenReject false = true

goSameMembershipSameAdmission : ∀ {Key : Set}
  (a b : Key → Bool) (next : Key) →
  ((probe : Key) → a probe ≡ b probe) →
  goSeenReject (a next) ≡ goSeenReject (b next)
goSameMembershipSameAdmission a b next same = cong goSeenReject (same next)

-- Closure of a component under the same-colour adjacency relation
-- prevents a path from escaping the retained support. This is the
-- geometric half of the group-refresh criterion; the board-specific
-- producer must prove edge closure from unchanged boundary occupation.
data GoReach {Point : Set} (Edge : Point → Point → Set)
  (start : Point) : Point → Set where
  goHere : GoReach Edge start start
  goExtend : ∀ {p q} → GoReach Edge start p → Edge p q → GoReach Edge start q

goClosedReach : ∀ {Point : Set} {Edge : Point → Point → Set}
  {start target : Point} (Inside : Point → Set) →
  Inside start →
  (∀ {p q} → Inside p → Edge p q → Inside q) →
  GoReach Edge start target → Inside target
goClosedReach Inside root closed goHere = root
goClosedReach Inside root closed (goExtend path edge) =
  closed (goClosedReach Inside root closed path) edge

-- With closure and actual internal path witnesses, membership and
-- reachability are mutually sufficient (no graph-wide recomputation).
goInternalReach : ∀ {Point : Set} {Edge : Point → Point → Set}
  {start target : Point} (Inside : Point → Set) →
  ((p : Point) → Inside p → GoReach Edge start p) →
  Inside target → GoReach Edge start target
goInternalReach Inside witness inside = witness _ inside



------------------------------------------------------------------------
-- Incremental ray observer: an occupied cell stops the visible prefix,
-- so differing tails beyond the first blocker do not alter the attack.
-- The board-to-ray enumeration and reverse mask lowering are separate.

rayVisible : List Bool → Nat
rayVisible [] = 0
rayVisible (true ∷ tail) = 1
rayVisible (false ∷ tail) = suc (rayVisible tail)

data RayPrefixAgreement : List Bool → List Bool → Set where
  rayEmpty : RayPrefixAgreement [] []
  rayBlocked : ∀ {xs ys} → RayPrefixAgreement (true ∷ xs) (true ∷ ys)
  rayOpen : ∀ {xs ys} → RayPrefixAgreement xs ys →
    RayPrefixAgreement (false ∷ xs) (false ∷ ys)

rayPrefixRetention : ∀ {xs ys} → RayPrefixAgreement xs ys →
  rayVisible xs ≡ rayVisible ys
rayPrefixRetention rayEmpty = refl
rayPrefixRetention rayBlocked = refl
rayPrefixRetention (rayOpen same) = cong suc (rayPrefixRetention same)

-- An appended count is reversible, including the count-zero boundary.
decrementIf : Bool → Nat → Nat
decrementIf false n = n
decrementIf true zero = zero
decrementIf true (suc n) = n

countIncrementReopen : (hit : Bool) (n : Nat) →
  decrementIf hit (incrementIf hit n) ≡ n
countIncrementReopen false n = refl
countIncrementReopen true n = refl

countStepReopen :
  ∀ {Key : Set} (eq : Key → Key → Bool) (counts : Key → Nat) (next probe : Key) →
  decrementIf (eq next probe) (countStep eq counts next probe) ≡ counts probe
countStepReopen eq counts next probe = countIncrementReopen (eq next probe) (counts probe)

------------------------------------------------------------------------
-- A shared search DAG unfolds into a finite-horizon decision tree.
-- The following induction pays value containment for that unfolding,
-- not Rust graph termination, key sufficiency or reverse-edge scheduling.
-- Signed evaluator values can be translated to Naturals by a common shift.

record GameBounds : Set where
  constructor gameBounds
  field
    low high : Nat

open GameBounds

ContainsValue : GameBounds → Nat → Set
ContainsValue b v = (low b N.≤ v) × (v N.≤ high b)

joinMaxBounds : GameBounds → GameBounds → GameBounds
joinMaxBounds a b = gameBounds (low a N.⊔ low b) (high a N.⊔ high b)

joinMinBounds : GameBounds → GameBounds → GameBounds
joinMinBounds a b = gameBounds (low a N.⊓ low b) (high a N.⊓ high b)

maxBoundsSound : (a b : GameBounds) (x y : Nat) →
  ContainsValue a x → ContainsValue b y →
  ContainsValue (joinMaxBounds a b) (x N.⊔ y)
maxBoundsSound a b x y (al , au) (bl , bu) =
  NP.⊔-mono-≤ al bl , NP.⊔-mono-≤ au bu

minBoundsSound : (a b : GameBounds) (x y : Nat) →
  ContainsValue a x → ContainsValue b y →
  ContainsValue (joinMinBounds a b) (x N.⊓ y)
minBoundsSound a b x y (al , au) (bl , bu) =
  NP.⊓-mono-≤ al bl , NP.⊓-mono-≤ au bu

data BoundTree : Set where
  admittedLeaf : (b : GameBounds) (v : Nat) → ContainsValue b v → BoundTree
  maxNode minNode : BoundTree → BoundTree → BoundTree

treeBounds : BoundTree → GameBounds
treeBounds (admittedLeaf b v proof) = b
treeBounds (maxNode a b) = joinMaxBounds (treeBounds a) (treeBounds b)
treeBounds (minNode a b) = joinMinBounds (treeBounds a) (treeBounds b)

treeValue : BoundTree → Nat
treeValue (admittedLeaf b v proof) = v
treeValue (maxNode a b) = treeValue a N.⊔ treeValue b
treeValue (minNode a b) = treeValue a N.⊓ treeValue b

treeBoundsSound : (t : BoundTree) → ContainsValue (treeBounds t) (treeValue t)
treeBoundsSound (admittedLeaf b v proof) = proof
treeBoundsSound (maxNode a b) =
  maxBoundsSound (treeBounds a) (treeBounds b) (treeValue a) (treeValue b)
    (treeBoundsSound a) (treeBoundsSound b)
treeBoundsSound (minNode a b) =
  minBoundsSound (treeBounds a) (treeBounds b) (treeValue a) (treeValue b)
    (treeBoundsSound a) (treeBoundsSound b)

RefinesBounds : GameBounds → GameBounds → Set
RefinesBounds old new = (low old N.≤ low new) × (high new N.≤ high old)

maxRefines : (a b c d : GameBounds) →
  RefinesBounds a c → RefinesBounds b d →
  RefinesBounds (joinMaxBounds a b) (joinMaxBounds c d)
maxRefines a b c d (al , au) (bl , bu) =
  NP.⊔-mono-≤ al bl , NP.⊔-mono-≤ au bu

minRefines : (a b c d : GameBounds) →
  RefinesBounds a c → RefinesBounds b d →
  RefinesBounds (joinMinBounds a b) (joinMinBounds c d)
minRefines a b c d (al , au) (bl , bu) =
  NP.⊓-mono-≤ al bl , NP.⊓-mono-≤ au bu


------------------------------------------------------------------------
-- Benson-style finite region/chain pruning: preservation of any
-- simultaneously supported witness. A witness chain needs two distinct
-- vital regions; all boundary chains of either witness region belong to
-- the witness family. A pruning round must retain such a chain.
-- The native finite incidence enumeration and greatest fixed point
-- correspondence are separate obligations.
goOtherRegion :
  ∀ {Region : Set} (a b filled : Region) →
  (a ≡ b → ⊥) → a ≡ filled → b ≡ filled → ⊥
goOtherRegion a b filled distinct af bf = distinct (trans af (sym bf))

record GoVitalPair {Chain Region : Set}
  (Vital : Chain → Region → Set) (ActiveRegion : Region → Set)
  (c : Chain) : Set where
  constructor goVitalPair
  field
    firstRegion secondRegion : Region
    distinctRegions : firstRegion ≡ secondRegion → ⊥
    firstVital : Vital c firstRegion
    secondVital : Vital c secondRegion
    firstActive : ActiveRegion firstRegion
    secondActive : ActiveRegion secondRegion

goVitalPairTransport :
  ∀ {Chain Region : Set} {Vital : Chain → Region → Set}
  {A B : Region → Set} {c : Chain} →
  (∀ r → A r → B r) → GoVitalPair Vital A c → GoVitalPair Vital B c
goVitalPairTransport preserve (goVitalPair a b distinct va vb aa ab) =
  goVitalPair a b distinct va vb (preserve a aa) (preserve b ab)

-- A candidate region survives the boundary deletion exactly when every
-- incident chain survives. Any closed witness subfamily therefore
-- survives a pruning round whose input contains that family.
goBoundaryWitnessTransport :
  ∀ {Chain Region : Set} (Boundary : Region → Chain → Set)
  (W A : Chain → Set) (r : Region) →
  (∀ c → W c → A c) →
  (∀ c → Boundary r c → W c) →
  (∀ c → Boundary r c → A c)
goBoundaryWitnessTransport Boundary W A r inclusion closed c incident =
  inclusion c (closed c incident)

-- For a fixed finite incidence producer, a closed supported witness is
-- preserved by one deletion round: retain its regions via the entire
-- boundary witness, then retain its chains via distinct vital pairs.
-- The predicates here encode the actual deletion admission, not a count
-- of points inside one region.
goPruneWitness :
  ∀ {Chain Region : Set}
  (Boundary : Region → Chain → Set) (Vital : Chain → Region → Set)
  (W A : Chain → Set) (R : Region → Set) →
  (∀ c → W c → A c) →
  (∀ r → R r → (∀ c → Boundary r c → W c)) →
  (∀ c → W c → GoVitalPair Vital R c) →
  (∀ c → W c → GoVitalPair Vital
    (λ r → ∀ d → Boundary r d → A d) c)
goPruneWitness Boundary Vital W A R inclusion closed pairs c wc =
  goVitalPairTransport
    (λ r rr → goBoundaryWitnessTransport Boundary W A r inclusion (closed r rr))
    (pairs c wc)


------------------------------------------------------------------------
-- Local capture observations are transported separately from global
-- admission. The full producer must prove its local dependency factor.
-- The receiving history is deliberately queried on the patched WHOLE board.
goAnd : Bool → Bool → Bool
goAnd true x = x
goAnd false x = false

goGlobalAdmission : Bool → Bool → Bool → Bool
goGlobalAdmission geometry terminal seen =
  goAnd geometry (goAnd (goSeenReject terminal) (goSeenReject seen))

goRegionalAdmissionTransport :
  (oldGeometry newGeometry terminal seen : Bool) →
  oldGeometry ≡ newGeometry →
  goGlobalAdmission oldGeometry terminal seen ≡
  goGlobalAdmission newGeometry terminal seen
goRegionalAdmissionTransport oldGeometry newGeometry terminal seen same =
  cong (λ g → goGlobalAdmission g terminal seen) same

goLocalSuccessCannotOverrideHistory :
  goGlobalAdmission true false true ≡ false
goLocalSuccessCannotOverrideHistory = refl

goLocalSuccessCannotOverrideTerminal :
  goGlobalAdmission true true false ≡ false
goLocalSuccessCannotOverrideTerminal = refl

-- Pointwise update of a cached patch: untouched exterior values come
-- from the receiver, never the earlier donor board.
goPatch : ∀ {Point Cell : Set} →
  (Point → Bool) → (Point → Cell) → (Point → Cell) → Point → Cell
goPatch dirty replacement receiver p with dirty p
... | true = replacement p
... | false = receiver p

goPatchOutside : ∀ {Point Cell : Set}
  (dirty : Point → Bool) (replacement receiver : Point → Cell) (p : Point) →
  dirty p ≡ false → goPatch dirty replacement receiver p ≡ receiver p
goPatchOutside dirty replacement receiver p eq rewrite eq = refl

goPatchInside : ∀ {Point Cell : Set}
  (dirty : Point → Bool) (replacement receiver : Point → Cell) (p : Point) →
  dirty p ≡ true → goPatch dirty replacement receiver p ≡ replacement p
goPatchInside dirty replacement receiver p eq rewrite eq = refl

-- A refusal is not a proof of absence. Preserve the old admissible
-- interval rather than folding an incomplete collection of alternatives.
goCapacityGuard : ∀ {Bound : Set} → Bool → Bound → Bound → Bound
goCapacityGuard false old proposed = old
goCapacityGuard true old proposed = proposed

goCapacityRefusalPreserves : ∀ {Bound : Set} (old proposed : Bound) →
  goCapacityGuard false old proposed ≡ old
goCapacityRefusalPreserves old proposed = refl


------------------------------------------------------------------------
-- Exact retirement is a substitution of equal observations, not a
-- promotion of an unknown interval into an exact value.
-- An action edge can own a resident observation or a retained receipt.
-- Concrete arena IDs, parent incidence and memory admission remain
-- separate executable obligations.

data AcquisitionValue : Set where
  residentValue : GameBounds → AcquisitionValue
  deferredValue : GameBounds → AcquisitionValue
  retiredExactValue : Nat → AcquisitionValue

acquisitionBounds : AcquisitionValue → GameBounds
acquisitionBounds (residentValue b) = b
acquisitionBounds (deferredValue b) = b
acquisitionBounds (retiredExactValue v) = gameBounds v v

exactRetirement :
  (v : Nat) → acquisitionBounds (residentValue (gameBounds v v)) ≡
    acquisitionBounds (retiredExactValue v)
exactRetirement v = refl

maxRetirement :
  (v : Nat) (other : GameBounds) →
  joinMaxBounds (acquisitionBounds (residentValue (gameBounds v v))) other ≡
  joinMaxBounds (acquisitionBounds (retiredExactValue v)) other
maxRetirement v other = refl

minRetirement :
  (v : Nat) (other : GameBounds) →
  joinMinBounds other (acquisitionBounds (residentValue (gameBounds v v))) ≡
  joinMinBounds other (acquisitionBounds (retiredExactValue v))
minRetirement v other = refl

-- A root reopened without a retained receipt uses its declared range,
-- provided by the evaluator contract. Capacity refusal does not change
-- the truth of an admitted interval.
deferredContains : (lo hi v : Nat) → lo N.≤ v → v N.≤ hi →
  ContainsValue (acquisitionBounds (deferredValue (gameBounds lo hi))) v
deferredContains lo hi v lower upper = lower , upper

------------------------------------------------------------------------
-- Persistent ordered index: a rotation does not alter its in-order
-- observation. This proves the algebraic rotation weld, not AVL height
-- balance, insertion complexity, Rust reference-count lifetime or hashing.
import Data.List.Properties as GLP

data OrderedCountTree (Entry : Set) : Set where
  countEmpty : OrderedCountTree Entry
  countBranch : OrderedCountTree Entry → Entry → OrderedCountTree Entry → OrderedCountTree Entry

countEntries : ∀ {Entry : Set} → OrderedCountTree Entry → List Entry
countEntries countEmpty = []
countEntries (countBranch l x r) = countEntries l GL.++ (x ∷ countEntries r)

rotateCountRightPreservesEntries :
  ∀ {Entry : Set} (a b c : OrderedCountTree Entry) (x y : Entry) →
  countEntries (countBranch (countBranch a x b) y c) ≡
  countEntries (countBranch a x (countBranch b y c))
rotateCountRightPreservesEntries a b c x y =
  GLP.++-assoc (countEntries a) (x ∷ countEntries b) (y ∷ countEntries c)

rotateCountLeftPreservesEntries :
  ∀ {Entry : Set} (a b c : OrderedCountTree Entry) (x y : Entry) →
  countEntries (countBranch a x (countBranch b y c)) ≡
  countEntries (countBranch (countBranch a x b) y c)
rotateCountLeftPreservesEntries a b c x y =
  sym (rotateCountRightPreservesEntries a b c x y)


------------------------------------------------------------------------
-- Compose admitted pointwise patches. The receiving exterior survives
-- every step that does not write it. This is a trajectory transport
-- theorem, not a proof of completeness over opponent alternatives.
record GoPatchStep (Point Cell : Set) : Set where
  constructor goPatchStep
  field
    stepDirty : Point → Bool
    stepReplacement : Point → Cell

goRunPatches : ∀ {Point Cell : Set} →
  GL.List (GoPatchStep Point Cell) → (Point → Cell) → Point → Cell
goRunPatches GL.[] board = board
goRunPatches (goPatchStep dirty replacement GL.∷ rest) board =
  goRunPatches rest (goPatch dirty replacement board)

data GoNeverWritten {Point Cell : Set} (p : Point) :
  GL.List (GoPatchStep Point Cell) → Set where
  goNeverNil : GoNeverWritten p GL.[]
  goNeverCons : ∀ {dirty replacement rest} →
    dirty p ≡ false → GoNeverWritten p rest →
    GoNeverWritten p (goPatchStep dirty replacement GL.∷ rest)

goTrajectoryExterior :
  ∀ {Point Cell : Set} (steps : GL.List (GoPatchStep Point Cell))
  (board : Point → Cell) (p : Point) →
  GoNeverWritten p steps → goRunPatches steps board p ≡ board p
goTrajectoryExterior GL.[] board p goNeverNil = refl
goTrajectoryExterior (goPatchStep dirty replacement GL.∷ rest) board p
  (goNeverCons untouched later) =
  trans (goTrajectoryExterior rest (goPatch dirty replacement board) p later)
        (goPatchOutside dirty replacement board p untouched)

-- Each step must preserve the chosen relation between its producer and
-- receiver. Composition preserves it over the complete ordered line.
goRunSteps : ∀ {State : Set} →
  GL.List (State → State) → State → State
goRunSteps GL.[] s = s
goRunSteps (f GL.∷ fs) s = goRunSteps fs (f s)

data GoRelatedSteps {State : Set} (R : State → State → Set) :
  GL.List (State → State) → Set where
  goRelatedNil : GoRelatedSteps R GL.[]
  goRelatedCons : ∀ {f fs} →
    (∀ {a b} → R a b → R (f a) (f b)) →
    GoRelatedSteps R fs → GoRelatedSteps R (f GL.∷ fs)

goTrajectoryRelation :
  ∀ {State : Set} (R : State → State → Set)
  (steps : GL.List (State → State)) {a b : State} →
  GoRelatedSteps R steps → R a b →
  R (goRunSteps steps a) (goRunSteps steps b)
goTrajectoryRelation R GL.[] goRelatedNil related = related
goTrajectoryRelation R (f GL.∷ fs) (goRelatedCons preserve later) related =
  goTrajectoryRelation R fs later (preserve related)


------------------------------------------------------------------------
-- Binary capture objective: existential success at an attacker node,
-- universal success at a defender node, with polarity reversed for
-- non-capture. These are fold-level proof bodies; the legal inventory
-- and the native producer/receiver correspondence remain separate.
goOr : Bool → Bool → Bool
goOr true x = true
goOr false x = x

goAny : GL.List Bool → Bool
goAny GL.[] = false
goAny (x GL.∷ xs) = goOr x (goAny xs)

goAll : GL.List Bool → Bool
goAll GL.[] = true
goAll (x GL.∷ xs) = goAnd x (goAll xs)

data GoSome (v : Bool) : GL.List Bool → Set where
  goSomeHere : ∀ {x xs} → x ≡ v → GoSome v (x GL.∷ xs)
  goSomeLater : ∀ {x xs} → GoSome v xs → GoSome v (x GL.∷ xs)

data GoEvery (v : Bool) : GL.List Bool → Set where
  goEveryNil : GoEvery v GL.[]
  goEveryCons : ∀ {x xs} → x ≡ v → GoEvery v xs → GoEvery v (x GL.∷ xs)

goSomeTrueSound : ∀ {xs} → GoSome true xs → goAny xs ≡ true
goSomeTrueSound (goSomeHere refl) = refl
goSomeTrueSound (goSomeLater {x = true} witness) = refl
goSomeTrueSound (goSomeLater {x = false} witness) = goSomeTrueSound witness

goSomeFalseSound : ∀ {xs} → GoSome false xs → goAll xs ≡ false
goSomeFalseSound (goSomeHere refl) = refl
goSomeFalseSound (goSomeLater {x = false} witness) = refl
goSomeFalseSound (goSomeLater {x = true} witness) = goSomeFalseSound witness

goEveryTrueSound : ∀ {xs} → GoEvery true xs → goAll xs ≡ true
goEveryTrueSound goEveryNil = refl
goEveryTrueSound (goEveryCons refl rest) = goEveryTrueSound rest

goEveryFalseSound : ∀ {xs} → GoEvery false xs → goAny xs ≡ false
goEveryFalseSound goEveryNil = refl
goEveryFalseSound (goEveryCons refl rest) = goEveryFalseSound rest


------------------------------------------------------------------------
-- Resource ownership: the union is charged once per live allocation.
-- This is the pointwise marginal law; concrete address inventory,
-- reference counts, allocation sizes and physical allocator behavior
-- must be connected separately.

liveAllocationPayload : Nat → Nat → Nat
liveAllocationPayload zero bytes = 0
liveAllocationPayload (suc refs) bytes = bytes

allocationMarginal : Nat → Nat → Nat
allocationMarginal zero bytes = bytes
allocationMarginal (suc refs) bytes = 0

acquireAllocationPayload : (refs bytes : Nat) →
  liveAllocationPayload (suc refs) bytes ≡
  liveAllocationPayload refs bytes + allocationMarginal refs bytes
acquireAllocationPayload zero bytes = refl
acquireAllocationPayload (suc refs) bytes = sym (NP.+-identityʳ bytes)

retireAllocationPayload : (remaining bytes : Nat) →
  liveAllocationPayload remaining bytes + allocationMarginal remaining bytes ≡
  liveAllocationPayload (suc remaining) bytes
retireAllocationPayload remaining bytes =
  sym (acquireAllocationPayload remaining bytes)

-- An additional reference to a retained owner has zero marginal payload.
sharedReferenceFree : (refs bytes : Nat) →
  liveAllocationPayload (suc (suc refs)) bytes ≡
  liveAllocationPayload (suc refs) bytes
sharedReferenceFree refs bytes = refl

-- A declared external reservation reduces the budget available to the
-- existing owner and the new acquisition; no physical allocation theorem.
resourceReservationAssoc : (used pending reserved : Nat) →
  (used + pending) + reserved ≡ used + (pending + reserved)
resourceReservationAssoc used pending reserved = NP.+-assoc used pending reserved

resourceReservationAdmission :
  (used pending reserved cap : Nat) →
  used + (pending + reserved) N.≤ cap →
  (used + pending) + reserved N.≤ cap
resourceReservationAdmission used pending reserved cap admitted =
  subst (λ n → n N.≤ cap)
    (sym (resourceReservationAssoc used pending reserved)) admitted


------------------------------------------------------------------------
-- Exact action-class contraction: only the set of attained Boolean
-- child values matters to the existential/universal fold. Multiplicity
-- and enumeration order are irrelevant if both directions of coverage
-- are supplied. Coverage is a producer obligation, not a heuristic.
goAnyTrueWitness : (xs : GL.List Bool) → goAny xs ≡ true → GoSome true xs
goAnyTrueWitness GL.[] ()
goAnyTrueWitness (true GL.∷ xs) eq = goSomeHere refl
goAnyTrueWitness (false GL.∷ xs) eq = goSomeLater (goAnyTrueWitness xs eq)

goAllFalseWitness : (xs : GL.List Bool) → goAll xs ≡ false → GoSome false xs
goAllFalseWitness GL.[] ()
goAllFalseWitness (false GL.∷ xs) eq = goSomeHere refl
goAllFalseWitness (true GL.∷ xs) eq = goSomeLater (goAllFalseWitness xs eq)

goBoolTrueEquiv : (a b : Bool) →
  (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
goBoolTrueEquiv true true f g = refl
goBoolTrueEquiv false false f g = refl
goBoolTrueEquiv true false f g with f refl
... | ()
goBoolTrueEquiv false true f g with g refl
... | ()

goBoolFalseEquiv : (a b : Bool) →
  (a ≡ false → b ≡ false) → (b ≡ false → a ≡ false) → a ≡ b
goBoolFalseEquiv true true f g = refl
goBoolFalseEquiv false false f g = refl
goBoolFalseEquiv true false f g with g refl
... | ()
goBoolFalseEquiv false true f g with f refl
... | ()

goCoveredAny : (full reps : GL.List Bool) →
  (GoSome true full → GoSome true reps) →
  (GoSome true reps → GoSome true full) →
  goAny full ≡ goAny reps
goCoveredAny full reps forward backward =
  goBoolTrueEquiv (goAny full) (goAny reps)
    (λ eq → goSomeTrueSound (forward (goAnyTrueWitness full eq)))
    (λ eq → goSomeTrueSound (backward (goAnyTrueWitness reps eq)))

goCoveredAll : (full reps : GL.List Bool) →
  (GoSome false full → GoSome false reps) →
  (GoSome false reps → GoSome false full) →
  goAll full ≡ goAll reps
goCoveredAll full reps forward backward =
  goBoolFalseEquiv (goAll full) (goAll reps)
    (λ eq → goSomeFalseSound (forward (goAllFalseWitness full eq)))
    (λ eq → goSomeFalseSound (backward (goAllFalseWitness reps eq)))


------------------------------------------------------------------------
-- Incremental allocation incidence. Child edges belong to the allocation,
-- not to each incoming root reference. Finite acyclic graph completeness
-- and the address-to-allocation relation remain separate producer duties.

outgoingOwnership : Nat → Nat
outgoingOwnership zero = 0
outgoingOwnership (suc refs) = 1

firstReachIntroducesChildren :
  outgoingOwnership 1 ≡ suc (outgoingOwnership 0)
firstReachIntroducesChildren = refl

retainedReachPreservesChildren : (refs : Nat) →
  outgoingOwnership (suc (suc refs)) ≡ outgoingOwnership (suc refs)
retainedReachPreservesChildren refs = refl

lastReferenceRetiresChildren :
  outgoingOwnership 0 ≡ 0
lastReferenceRetiresChildren = refl

nonfinalRetirementPreservesChildren : (refs : Nat) →
  outgoingOwnership (suc refs) ≡ outgoingOwnership (suc (suc refs))
nonfinalRetirementPreservesChildren refs = sym (retainedReachPreservesChildren refs)

-- An admitted first-reach traversal cut. A retained subtree contributes
-- zero marginal bytes even if its hidden descendants have large payload.
-- Fresh-node disjointness is an assumption on the concrete cut producer.
data ResourceCut : Set where
  retainedResource : Nat → ResourceCut
  freshResource : Nat → ResourceCut → ResourceCut → ResourceCut
  emptyResource : ResourceCut

cutMarginal : ResourceCut → Nat
cutMarginal (retainedResource _) = 0
cutMarginal (freshResource n l r) = n + (cutMarginal l + cutMarginal r)
cutMarginal emptyResource = 0

retainedCutIndependent : (old new : Nat) →
  cutMarginal (retainedResource old) ≡ cutMarginal (retainedResource new)
retainedCutIndependent old new = refl

scratchReleaseAdmission : (used scratch cap : Nat) →
  used + scratch N.≤ cap → used N.≤ cap
scratchReleaseAdmission used scratch cap admitted =
  NP.≤-trans (NP.m≤m+n used scratch) admitted

-- Host staging lifetime is an explicit ticket event, not the passage of
-- a later game frame. This is not a device fence correspondence theorem.
data StageLifetime : Set where stagePending stageRetired : StageLifetime

stageFrameAdvance : StageLifetime → StageLifetime
stageFrameAdvance s = s

stageAck : Bool → StageLifetime → StageLifetime
stageAck true stagePending = stageRetired
stageAck false s = s
stageAck true stageRetired = stageRetired

laterFrameKeepsPending : stageFrameAdvance stagePending ≡ stagePending
laterFrameKeepsPending = refl

foreignAckKeepsPending : stageAck false stagePending ≡ stagePending
foreignAckKeepsPending = refl

matchingAckRetires : stageAck true stagePending ≡ stageRetired
matchingAckRetires = refl


------------------------------------------------------------------------
-- Per-colour finite-horizon history obstruction, using the EXISTING
-- exclusive GoPointDelta carrier, not a new abstract inverse interface.
data GoColour : Set where goBlack goWhite : GoColour

goHasColour : GoColour → GoCell → Bool
goHasColour goBlack blackCell = true
goHasColour goWhite whiteCell = true
goHasColour _ _ = false

goMissingBit : Bool → Bool → Nat
goMissingBit true false = 1
goMissingBit _ _ = 0

goMissingColour : GoColour → GoCell → GoCell → Nat
goMissingColour c wanted actual =
  goMissingBit (goHasColour c wanted) (goHasColour c actual)

goColourGain : GoColour → GoPointDelta → Nat
goColourGain goBlack blackPlaced = 1
goColourGain goWhite whitePlaced = 1
goColourGain _ _ = 0

goMissingUnchanged : (c : GoColour) (wanted actual : GoCell) →
  goMissingColour c wanted actual ≤ goMissingColour c wanted actual
goMissingUnchanged c wanted actual = ≤-refl

-- Explicit finite cases: only insertion of the queried colour can
-- reduce a missing-coordinate count, by at most one.
goPointDeficitBound : (c : GoColour) (wanted : GoCell) (d : GoPointDelta) →
  goMissingColour c wanted (goBefore d) ≤
  goColourGain c d + goMissingColour c wanted (goAfter d)
goPointDeficitBound goBlack wanted (unchanged x) = goMissingUnchanged goBlack wanted x
goPointDeficitBound goWhite wanted (unchanged x) = goMissingUnchanged goWhite wanted x
goPointDeficitBound goBlack emptyCell blackPlaced = z≤n
goPointDeficitBound goBlack blackCell blackPlaced = s≤s z≤n
goPointDeficitBound goBlack whiteCell blackPlaced = z≤n
goPointDeficitBound goWhite emptyCell blackPlaced = z≤n
goPointDeficitBound goWhite blackCell blackPlaced = z≤n
goPointDeficitBound goWhite whiteCell blackPlaced = s≤s z≤n
goPointDeficitBound goBlack emptyCell whitePlaced = z≤n
goPointDeficitBound goBlack blackCell whitePlaced = s≤s z≤n
goPointDeficitBound goBlack whiteCell whitePlaced = z≤n
goPointDeficitBound goWhite emptyCell whitePlaced = z≤n
goPointDeficitBound goWhite blackCell whitePlaced = z≤n
goPointDeficitBound goWhite whiteCell whitePlaced = s≤s z≤n
goPointDeficitBound goBlack emptyCell blackCaptured = z≤n
goPointDeficitBound goBlack blackCell blackCaptured = z≤n
goPointDeficitBound goBlack whiteCell blackCaptured = z≤n
goPointDeficitBound goWhite emptyCell blackCaptured = z≤n
goPointDeficitBound goWhite blackCell blackCaptured = z≤n
goPointDeficitBound goWhite whiteCell blackCaptured = s≤s z≤n
goPointDeficitBound goBlack emptyCell whiteCaptured = z≤n
goPointDeficitBound goBlack blackCell whiteCaptured = s≤s z≤n
goPointDeficitBound goBlack whiteCell whiteCaptured = z≤n
goPointDeficitBound goWhite emptyCell whiteCaptured = z≤n
goPointDeficitBound goWhite blackCell whiteCaptured = z≤n
goPointDeficitBound goWhite whiteCell whiteCaptured = z≤n

goColourDeficit : GoColour → List GoCell → List GoCell → Nat
goColourDeficit c [] actual = 0
goColourDeficit c (w ∷ ws) [] = 0
goColourDeficit c (w ∷ ws) (a ∷ as) =
  goMissingColour c w a + goColourDeficit c ws as

goTotalGain : GoColour → List GoPointDelta → Nat
goTotalGain c [] = 0
goTotalGain c (d ∷ ds) = goColourGain c d + goTotalGain c ds

goFourReorder : (g a r b : Nat) →
  (g + a) + (r + b) ≡ (g + r) + (a + b)
goFourReorder g a r b =
  trans (+-assoc g a (r + b))
    (trans (cong (g +_) (sym (+-assoc a r b)))
      (trans (cong (λ x → g + (x + b)) (+-comm a r))
        (trans (cong (g +_) (+-assoc r a b))
          (sym (+-assoc g r (a + b))))))

goBoardDeficitBound : (c : GoColour) (wanted : List GoCell)
  (ds : List GoPointDelta) →
  goColourDeficit c wanted (GL.map goBefore ds) ≤
  goTotalGain c ds + goColourDeficit c wanted (GL.map goAfter ds)
goBoardDeficitBound c [] ds = z≤n
goBoardDeficitBound c (w ∷ ws) [] = z≤n
goBoardDeficitBound c (w ∷ ws) (d ∷ ds) =
  subst (λ n → goMissingColour c w (goBefore d) +
      goColourDeficit c ws (GL.map goBefore ds) ≤ n)
    (goFourReorder (goColourGain c d) (goMissingColour c w (goAfter d))
      (goTotalGain c ds) (goColourDeficit c ws (GL.map goAfter ds)))
    (+-mono-≤ (goPointDeficitBound c w d) (goBoardDeficitBound c ws ds))

data GoColourRun (c : GoColour) : Nat → List GoCell → List GoCell → Set where
  goColourRunNil : ∀ {s} → GoColourRun c 0 s s
  goColourRunCons : ∀ {budget final} (ds : List GoPointDelta) →
    GoColourRun c budget (GL.map goAfter ds) final →
    GoColourRun c (goTotalGain c ds + budget) (GL.map goBefore ds) final

goRunDeficitBound : ∀ {c budget initial final} (wanted : List GoCell) →
  GoColourRun c budget initial final →
  goColourDeficit c wanted initial ≤ budget + goColourDeficit c wanted final
goRunDeficitBound wanted goColourRunNil = ≤-refl
goRunDeficitBound {c} {final = final} wanted
  (goColourRunCons {budget} ds tail) =
  ≤-trans (goBoardDeficitBound c wanted ds)
    (subst (λ n → goTotalGain c ds +
        goColourDeficit c wanted (GL.map goAfter ds) ≤ n)
      (sym (+-assoc (goTotalGain c ds) budget (goColourDeficit c wanted final)))
      (+-mono-≤ ≤-refl (goRunDeficitBound wanted tail)))

goMissingSelf : (c : GoColour) (x : GoCell) → goMissingColour c x x ≡ 0
goMissingSelf goBlack emptyCell = refl
goMissingSelf goBlack blackCell = refl
goMissingSelf goBlack whiteCell = refl
goMissingSelf goWhite emptyCell = refl
goMissingSelf goWhite blackCell = refl
goMissingSelf goWhite whiteCell = refl

goDeficitSelf : (c : GoColour) (xs : List GoCell) → goColourDeficit c xs xs ≡ 0
goDeficitSelf c [] = refl
goDeficitSelf c (x ∷ xs) rewrite goMissingSelf c x | goDeficitSelf c xs = refl

-- A reachable historical board has missing-stone deficit no greater
-- than the actual number of insertions of that colour.
goHistoricalReachCost : ∀ {c budget initial wanted} →
  GoColourRun c budget initial wanted →
  goColourDeficit c wanted initial ≤ budget
goHistoricalReachCost {c} {budget} {initial = initial} {wanted = wanted} run =
  subst (λ n → goColourDeficit c wanted initial ≤ n)
    (trans (cong (budget +_) (goDeficitSelf c wanted)) (+-identityʳ budget))
    (goRunDeficitBound wanted run)


------------------------------------------------------------------------
-- Root-threshold transport: construct an actual unresolved leaf of the
-- admitted finite minimax unfolding. No assumption of a heuristic cutoff.
-- This pays the demand-existence lemma (not native graph scheduling).

atLeast : Nat → Nat → Bool
atLeast zero n = true
atLeast (suc t) zero = false
atLeast (suc t) (suc n) = atLeast t n

gameOr gameAnd : Bool → Bool → Bool
gameOr false b = b
gameOr true b = true
gameAnd false b = false
gameAnd true b = b

thresholdMax : (t x y : Nat) →
  atLeast t (x N.⊔ y) ≡ gameOr (atLeast t x) (atLeast t y)
thresholdMax zero x y = refl
thresholdMax (suc t) zero y = refl
thresholdMax (suc t) (suc x) zero with atLeast t x
... | false = refl
... | true = refl
thresholdMax (suc t) (suc x) (suc y) = thresholdMax t x y

thresholdMin : (t x y : Nat) →
  atLeast t (x N.⊓ y) ≡ gameAnd (atLeast t x) (atLeast t y)
thresholdMin zero x y = refl
thresholdMin (suc t) zero y = refl
thresholdMin (suc t) (suc x) zero with atLeast t x
... | false = refl
... | true = refl
thresholdMin (suc t) (suc x) (suc y) = thresholdMin t x y

BoolGap : Bool → Bool → Set
BoolGap l h = (l ≡ false) × (h ≡ true)

orGap : (a b c d : Bool) →
  BoolGap (gameOr a c) (gameOr b d) → BoolGap a b ⊎ BoolGap c d
orGap true b c d (() , high)
orGap false b true d (() , high)
orGap false true false d (refl , high) = inj₁ (refl , refl)
orGap false false false true (refl , refl) = inj₂ (refl , refl)
orGap false false false false (refl , ())

andGap : (a b c d : Bool) →
  BoolGap (gameAnd a c) (gameAnd b d) → BoolGap a b ⊎ BoolGap c d
andGap false false false false (low , ())
andGap false false false true (low , ())
andGap false false true false (low , ())
andGap false false true true (low , ())
andGap false true false false (low , ())
andGap false true false true (refl , refl) = inj₁ (refl , refl)
andGap false true true false (low , ())
andGap false true true true (refl , refl) = inj₁ (refl , refl)
andGap true false false false (low , ())
andGap true false false true (low , ())
andGap true false true false (() , high)
andGap true false true true (() , high)
andGap true true false false (low , ())
andGap true true false true (refl , refl) = inj₂ (refl , refl)
andGap true true true false (() , high)
andGap true true true true (() , high)

UnresolvedAt : Nat → GameBounds → Set
UnresolvedAt t b = BoolGap (atLeast t (low b)) (atLeast t (high b))

maxDemand : (t : Nat) (a b : GameBounds) →
  UnresolvedAt t (joinMaxBounds a b) →
  UnresolvedAt t a ⊎ UnresolvedAt t b
maxDemand t a b (l , h) =
  orGap (atLeast t (low a)) (atLeast t (high a))
    (atLeast t (low b)) (atLeast t (high b))
    (trans (sym (thresholdMax t (low a) (low b))) l ,
     trans (sym (thresholdMax t (high a) (high b))) h)

minDemand : (t : Nat) (a b : GameBounds) →
  UnresolvedAt t (joinMinBounds a b) →
  UnresolvedAt t a ⊎ UnresolvedAt t b
minDemand t a b (l , h) =
  andGap (atLeast t (low a)) (atLeast t (high a))
    (atLeast t (low b)) (atLeast t (high b))
    (trans (sym (thresholdMin t (low a) (low b))) l ,
     trans (sym (thresholdMin t (high a) (high b))) h)

data ThresholdLeaf (t : Nat) : BoundTree → Set where
  thresholdHere : ∀ {b v} {p : ContainsValue b v} →
    UnresolvedAt t b → ThresholdLeaf t (admittedLeaf b v p)
  thresholdMaxLeft : ∀ {a b} → ThresholdLeaf t a → ThresholdLeaf t (maxNode a b)
  thresholdMaxRight : ∀ {a b} → ThresholdLeaf t b → ThresholdLeaf t (maxNode a b)
  thresholdMinLeft : ∀ {a b} → ThresholdLeaf t a → ThresholdLeaf t (minNode a b)
  thresholdMinRight : ∀ {a b} → ThresholdLeaf t b → ThresholdLeaf t (minNode a b)

constructThresholdLeaf : (t : Nat) (tree : BoundTree) →
  UnresolvedAt t (treeBounds tree) → ThresholdLeaf t tree
constructThresholdLeaf t (admittedLeaf b v proof) unresolved = thresholdHere unresolved
constructThresholdLeaf t (maxNode a b) unresolved with maxDemand t (treeBounds a) (treeBounds b) unresolved
... | inj₁ p = thresholdMaxLeft (constructThresholdLeaf t a p)
... | inj₂ p = thresholdMaxRight (constructThresholdLeaf t b p)
constructThresholdLeaf t (minNode a b) unresolved with minDemand t (treeBounds a) (treeBounds b) unresolved
... | inj₁ p = thresholdMinLeft (constructThresholdLeaf t a p)
... | inj₂ p = thresholdMinRight (constructThresholdLeaf t b p)

------------------------------------------------------------------------
-- Irreversible chess epochs. Strict progress at a boundary followed by
-- nondecrease makes a past structural key impossible to revisit.
-- The native board producer must establish rank monotonicity for captures,
-- pawn advancement/promotion and castle-right losses.

epochNoReturn : (past cut future : Nat) →
  past N.< cut → cut N.≤ future → past ≡ future → ⊥
epochNoReturn past cut future strict later same =
  NP.<-irrefl same (NP.<-≤-trans strict later)

-- A finite decreasing natural rank supplies an explicit path-length
-- ceiling, without assuming a graph is acyclic merely because it is finite.
data DecreasingPath : Nat → Nat → Nat → Set where
  rankEnd : ∀ {r} → DecreasingPath r r zero
  rankStep : ∀ {a b c n} → b N.< a →
    DecreasingPath b c n → DecreasingPath a c (suc n)

decreasingPathLength : ∀ {a b n} → DecreasingPath a b n → n N.≤ a
decreasingPathLength rankEnd = N.z≤n
decreasingPathLength (rankStep strict rest) =
  NP.≤-trans (N.s≤s (decreasingPathLength rest)) strict

------------------------------------------------------------------------
-- Selected exact Walsh characters for the binary coordinate. Using a
-- finite carrier makes the complete eight-coordinate identity executable
-- by normalization, not a claim about unspecified Fourier weights.

data BoardAxis : Set where ax0 ax1 ax2 ax3 ax4 ax5 ax6 ax7 : BoardAxis

axisCentreTwice : BoardAxis → Nat
axisCentreTwice ax0 = 0
axisCentreTwice ax1 = 2
axisCentreTwice ax2 = 4
axisCentreTwice ax3 = 6
axisCentreTwice ax4 = 6
axisCentreTwice ax5 = 4
axisCentreTwice ax6 = 2
axisCentreTwice ax7 = 0

-- (1 - chi)/2 indicators for masks 6 and 5.
axisPhase6 axisPhase5 : BoardAxis → Nat
axisPhase6 ax0 = 0
axisPhase6 ax1 = 0
axisPhase6 ax2 = 1
axisPhase6 ax3 = 1
axisPhase6 ax4 = 1
axisPhase6 ax5 = 1
axisPhase6 ax6 = 0
axisPhase6 ax7 = 0
axisPhase5 ax0 = 0
axisPhase5 ax1 = 1
axisPhase5 ax2 = 0
axisPhase5 ax3 = 1
axisPhase5 ax4 = 1
axisPhase5 ax5 = 0
axisPhase5 ax6 = 1
axisPhase5 ax7 = 0

axisCharacterCentre : (a : BoardAxis) →
  axisCentreTwice a ≡ 4 * axisPhase6 a + 2 * axisPhase5 a
axisCharacterCentre ax0 = refl
axisCharacterCentre ax1 = refl
axisCharacterCentre ax2 = refl
axisCharacterCentre ax3 = refl
axisCharacterCentre ax4 = refl
axisCharacterCentre ax5 = refl
axisCharacterCentre ax6 = refl
axisCharacterCentre ax7 = refl


------------------------------------------------------------------------
-- Actual finite geometric restriction calculus. Edge labels are the
-- regional inclusion bit (pass is true). Restrict exactly one player's
-- inventory; keep every branch of the other player. The finite tree
-- records a fixed horizon and actual terminal leaves.
data GoTacticalTree : Nat → Set where
  goTacticalLeaf : ∀ {h} → Bool → GoTacticalTree h
  goTacticalAttack : ∀ {h} → List (Bool × GoTacticalTree h) → GoTacticalTree (suc h)
  goTacticalDefend : ∀ {h} → List (Bool × GoTacticalTree h) → GoTacticalTree (suc h)

goTacticalValue : (h : Nat) → GoTacticalTree h → Bool
goTacticalValue h (goTacticalLeaf v) = v
goTacticalValue (suc h) (goTacticalAttack xs) =
  goAny (GL.map (λ e → goTacticalValue h (proj₂ e)) xs)
goTacticalValue (suc h) (goTacticalDefend xs) =
  goAll (GL.map (λ e → goTacticalValue h (proj₂ e)) xs)

mutual
  goRestrictTree : (h : Nat) → Bool → GoTacticalTree h → GoTacticalTree h
  goRestrictTree h side (goTacticalLeaf v) = goTacticalLeaf v
  goRestrictTree (suc h) true (goTacticalAttack xs) =
    goTacticalAttack (goRestrictEdges h true true xs)
  goRestrictTree (suc h) false (goTacticalAttack xs) =
    goTacticalAttack (goRestrictEdges h false false xs)
  goRestrictTree (suc h) true (goTacticalDefend xs) =
    goTacticalDefend (goRestrictEdges h true false xs)
  goRestrictTree (suc h) false (goTacticalDefend xs) =
    goTacticalDefend (goRestrictEdges h false true xs)

  goRestrictEdges : (h : Nat) → Bool → Bool →
    List (Bool × GoTacticalTree h) → List (Bool × GoTacticalTree h)
  goRestrictEdges h side filter [] = []
  goRestrictEdges h side true ((false , t) ∷ xs) =
    goRestrictEdges h side true xs
  goRestrictEdges h side filter ((true , t) ∷ xs) =
    (true , goRestrictTree h side t) ∷ goRestrictEdges h side filter xs
  goRestrictEdges h side false ((false , t) ∷ xs) =
    (false , goRestrictTree h side t) ∷ goRestrictEdges h side false xs

-- At attack nodes the lower tree can omit branches; at defend nodes
-- the upper tree can omit branches. Retained branches are recursively
-- related, not assumed to have already equal values.
mutual
  data GoTreeBelow : ∀ {h} → GoTacticalTree h → GoTacticalTree h → Set where
    goBelowLeaf : ∀ {h v} → GoTreeBelow {h} (goTacticalLeaf v) (goTacticalLeaf v)
    goBelowAttack : ∀ {h xs ys} → GoAttackCover {h} xs ys →
      GoTreeBelow (goTacticalAttack xs) (goTacticalAttack ys)
    goBelowDefend : ∀ {h xs ys} → GoDefendCover {h} xs ys →
      GoTreeBelow (goTacticalDefend xs) (goTacticalDefend ys)

  data GoAttackCover {h : Nat} :
    List (Bool × GoTacticalTree h) → List (Bool × GoTacticalTree h) → Set where
    goAttackEmpty : ∀ {ys} → GoAttackCover [] ys
    goAttackDrop : ∀ {xs ys y} → GoAttackCover xs ys → GoAttackCover xs (y ∷ ys)
    goAttackKeep : ∀ {a b xs ys} →
      GoTreeBelow (proj₂ a) (proj₂ b) → GoAttackCover xs ys →
      GoAttackCover (a ∷ xs) (b ∷ ys)

  data GoDefendCover {h : Nat} :
    List (Bool × GoTacticalTree h) → List (Bool × GoTacticalTree h) → Set where
    goDefendEmpty : ∀ {xs} → GoDefendCover xs []
    goDefendDrop : ∀ {xs ys x} → GoDefendCover xs ys → GoDefendCover (x ∷ xs) ys
    goDefendKeep : ∀ {a b xs ys} →
      GoTreeBelow (proj₂ a) (proj₂ b) → GoDefendCover xs ys →
      GoDefendCover (a ∷ xs) (b ∷ ys)

goAllTrueWitness : (xs : List Bool) → goAll xs ≡ true → GoEvery true xs
goAllTrueWitness [] eq = goEveryNil
goAllTrueWitness (false ∷ xs) ()
goAllTrueWitness (true ∷ xs) eq = goEveryCons refl (goAllTrueWitness xs eq)

goEdgeValues : (h : Nat) → List (Bool × GoTacticalTree h) → List Bool
goEdgeValues h = GL.map (λ e → goTacticalValue h (proj₂ e))

mutual
  goTreeBelowSound : ∀ {h x y} → GoTreeBelow {h} x y →
    goTacticalValue h x ≡ true → goTacticalValue h y ≡ true
  goTreeBelowSound goBelowLeaf eq = eq
  goTreeBelowSound {suc h} (goBelowAttack {xs = xs} cover) eq =
    goSomeTrueSound (goAttackSome cover (goAnyTrueWitness (goEdgeValues h xs) eq))
  goTreeBelowSound {suc h} (goBelowDefend {xs = xs} cover) eq =
    goEveryTrueSound (goDefendEvery cover (goAllTrueWitness (goEdgeValues h xs) eq))

  goAttackSome : ∀ {h xs ys} → GoAttackCover {h} xs ys →
    GoSome true (goEdgeValues h xs) → GoSome true (goEdgeValues h ys)
  goAttackSome goAttackEmpty ()
  goAttackSome (goAttackDrop rest) witness =
    goSomeLater (goAttackSome rest witness)
  goAttackSome (goAttackKeep pair rest) (goSomeHere eq) =
    goSomeHere (goTreeBelowSound pair eq)
  goAttackSome (goAttackKeep pair rest) (goSomeLater later) =
    goSomeLater (goAttackSome rest later)

  goDefendEvery : ∀ {h xs ys} → GoDefendCover {h} xs ys →
    GoEvery true (goEdgeValues h xs) → GoEvery true (goEdgeValues h ys)
  goDefendEvery goDefendEmpty witness = goEveryNil
  goDefendEvery (goDefendDrop rest) (goEveryCons eq later) =
    goDefendEvery rest later
  goDefendEvery (goDefendKeep pair rest) (goEveryCons eq later) =
    goEveryCons (goTreeBelowSound pair eq) (goDefendEvery rest later)

-- Construct the coverage proofs from the actual restriction algorithm,
-- rather than requiring the caller to assert coverage or value equality.
mutual
  goRestrictLower : (h : Nat) (t : GoTacticalTree h) →
    GoTreeBelow (goRestrictTree h true t) t
  goRestrictLower h (goTacticalLeaf v) = goBelowLeaf
  goRestrictLower (suc h) (goTacticalAttack xs) =
    goBelowAttack (goLowerAttackEdges h xs)
  goRestrictLower (suc h) (goTacticalDefend xs) =
    goBelowDefend (goLowerDefendEdges h xs)

  goLowerAttackEdges : (h : Nat) (xs : List (Bool × GoTacticalTree h)) →
    GoAttackCover (goRestrictEdges h true true xs) xs
  goLowerAttackEdges h [] = goAttackEmpty
  goLowerAttackEdges h ((false , t) ∷ xs) = goAttackDrop (goLowerAttackEdges h xs)
  goLowerAttackEdges h ((true , t) ∷ xs) =
    goAttackKeep (goRestrictLower h t) (goLowerAttackEdges h xs)

  goLowerDefendEdges : (h : Nat) (xs : List (Bool × GoTacticalTree h)) →
    GoDefendCover (goRestrictEdges h true false xs) xs
  goLowerDefendEdges h [] = goDefendEmpty
  goLowerDefendEdges h ((false , t) ∷ xs) =
    goDefendKeep (goRestrictLower h t) (goLowerDefendEdges h xs)
  goLowerDefendEdges h ((true , t) ∷ xs) =
    goDefendKeep (goRestrictLower h t) (goLowerDefendEdges h xs)

mutual
  goRestrictUpper : (h : Nat) (t : GoTacticalTree h) →
    GoTreeBelow t (goRestrictTree h false t)
  goRestrictUpper h (goTacticalLeaf v) = goBelowLeaf
  goRestrictUpper (suc h) (goTacticalAttack xs) =
    goBelowAttack (goUpperAttackEdges h xs)
  goRestrictUpper (suc h) (goTacticalDefend xs) =
    goBelowDefend (goUpperDefendEdges h xs)

  goUpperAttackEdges : (h : Nat) (xs : List (Bool × GoTacticalTree h)) →
    GoAttackCover xs (goRestrictEdges h false false xs)
  goUpperAttackEdges h [] = goAttackEmpty
  goUpperAttackEdges h ((false , t) ∷ xs) =
    goAttackKeep (goRestrictUpper h t) (goUpperAttackEdges h xs)
  goUpperAttackEdges h ((true , t) ∷ xs) =
    goAttackKeep (goRestrictUpper h t) (goUpperAttackEdges h xs)

  goUpperDefendEdges : (h : Nat) (xs : List (Bool × GoTacticalTree h)) →
    GoDefendCover xs (goRestrictEdges h false true xs)
  goUpperDefendEdges h [] = goDefendEmpty
  goUpperDefendEdges h ((false , t) ∷ xs) = goDefendDrop (goUpperDefendEdges h xs)
  goUpperDefendEdges h ((true , t) ∷ xs) =
    goDefendKeep (goRestrictUpper h t) (goUpperDefendEdges h xs)

goRestrictedAttackWin : (h : Nat) (t : GoTacticalTree h) →
  goTacticalValue h (goRestrictTree h true t) ≡ true →
  goTacticalValue h t ≡ true
goRestrictedAttackWin h t = goTreeBelowSound (goRestrictLower h t)

goFalseFromNotTrue : (v : Bool) → (v ≡ true → ⊥) → v ≡ false
goFalseFromNotTrue false contradiction = refl
goFalseFromNotTrue true contradiction = ⊥-elim (contradiction refl)

goRestrictedDefendSurvives : (h : Nat) (t : GoTacticalTree h) →
  goTacticalValue h (goRestrictTree h false t) ≡ false →
  goTacticalValue h t ≡ false
goRestrictedDefendSurvives h t upperFalse =
  goFalseFromNotTrue (goTacticalValue h t) (λ fullTrue →
    goTrueNotFalse (trans (sym (goTreeBelowSound (goRestrictUpper h t) fullTrue)) upperFalse))
  where
    goTrueNotFalse : true ≡ false → ⊥
    goTrueNotFalse ()

-- Concrete full-region closure: all edge labels true. The whole-board
-- receiver is reached by finite grid dilation in the native producer.
mutual
  data GoAllInside : ∀ {h} → GoTacticalTree h → Set where
    goInsideLeaf : ∀ {h v} → GoAllInside {h} (goTacticalLeaf v)
    goInsideAttack : ∀ {h xs} → GoInsideEdges {h} xs → GoAllInside (goTacticalAttack xs)
    goInsideDefend : ∀ {h xs} → GoInsideEdges {h} xs → GoAllInside (goTacticalDefend xs)

  data GoInsideEdges {h : Nat} : List (Bool × GoTacticalTree h) → Set where
    goInsideNil : GoInsideEdges []
    goInsideCons : ∀ {t xs} → GoAllInside t → GoInsideEdges xs →
      GoInsideEdges ((true , t) ∷ xs)

mutual
  goWholeRegionTree : ∀ {h t} (side : Bool) → GoAllInside {h} t →
    goRestrictTree h side t ≡ t
  goWholeRegionTree side goInsideLeaf = refl
  goWholeRegionTree {suc h} true (goInsideAttack xs) =
    cong goTacticalAttack (goWholeRegionEdges true true xs)
  goWholeRegionTree {suc h} false (goInsideAttack xs) =
    cong goTacticalAttack (goWholeRegionEdges false false xs)
  goWholeRegionTree {suc h} true (goInsideDefend xs) =
    cong goTacticalDefend (goWholeRegionEdges true false xs)
  goWholeRegionTree {suc h} false (goInsideDefend xs) =
    cong goTacticalDefend (goWholeRegionEdges false true xs)

  goWholeRegionEdges : ∀ {h xs} (side filter : Bool) → GoInsideEdges {h} xs →
    goRestrictEdges h side filter xs ≡ xs
  goWholeRegionEdges side filter goInsideNil = refl
  goWholeRegionEdges side filter (goInsideCons head tail) =
    cong₂ (λ a b → (true , a) ∷ b) (goWholeRegionTree side head)
      (goWholeRegionEdges side filter tail)


------------------------------------------------------------------------
-- Board-graph no-mate closure is the original closed-reach geometry,
-- with the actual target observation removed from the closed component.
-- This rules out every legal path, not just a finite search depth.

closedComponentExcludesMate :
  ∀ {Board : Set} {Legal : Board → Board → Set} {start target : Board}
  (Inside Mate : Board → Set) →
  Inside start →
  (∀ {p q} → Inside p → Legal p q → Inside q) →
  ((p : Board) → Inside p → Mate p → ⊥) →
  GoReach Legal start target → Mate target → ⊥
closedComponentExcludesMate Inside Mate root closed absent path mate =
  absent _ (goClosedReach Inside root closed path) mate


------------------------------------------------------------------------
-- One legal placement credit per turn (pass receives at most that credit).
-- Concrete native correspondence must show that a legal Go receipt has
-- this shape, using the existing exclusive point delta constructors.
data GoPassiveDelta : GoPointDelta → Set where
  goPassiveUnchanged : ∀ x → GoPassiveDelta (unchanged x)
  goPassiveBlackCapture : GoPassiveDelta blackCaptured
  goPassiveWhiteCapture : GoPassiveDelta whiteCaptured

data GoNoInsert : List GoPointDelta → Set where
  goNoInsertNil : GoNoInsert []
  goNoInsertCons : ∀ {d ds} → GoPassiveDelta d → GoNoInsert ds →
    GoNoInsert (d ∷ ds)

goPassiveGainZero : ∀ c {d} → GoPassiveDelta d → goColourGain c d ≡ 0
goPassiveGainZero goBlack (goPassiveUnchanged x) = refl
goPassiveGainZero goWhite (goPassiveUnchanged x) = refl
goPassiveGainZero goBlack goPassiveBlackCapture = refl
goPassiveGainZero goWhite goPassiveBlackCapture = refl
goPassiveGainZero goBlack goPassiveWhiteCapture = refl
goPassiveGainZero goWhite goPassiveWhiteCapture = refl

goNoInsertGainZero : ∀ c {ds} → GoNoInsert ds → goTotalGain c ds ≡ 0
goNoInsertGainZero c goNoInsertNil = refl
goNoInsertGainZero c (goNoInsertCons d ds)
  rewrite goPassiveGainZero c d | goNoInsertGainZero c ds = refl

data GoMoveShape (mover : GoColour) : List GoPointDelta → Set where
  goMovePassShape : ∀ {ds} → GoNoInsert ds → GoMoveShape mover ds
  goMoveBlackShape : ∀ {ds} → mover ≡ goBlack → GoNoInsert ds →
    GoMoveShape mover (blackPlaced ∷ ds)
  goMoveWhiteShape : ∀ {ds} → mover ≡ goWhite → GoNoInsert ds →
    GoMoveShape mover (whitePlaced ∷ ds)
  goMovePrefix : ∀ {d ds} → GoPassiveDelta d → GoMoveShape mover ds →
    GoMoveShape mover (d ∷ ds)

goTurnCredit : GoColour → GoColour → Nat
goTurnCredit goBlack goBlack = 1
goTurnCredit goBlack goWhite = 0
goTurnCredit goWhite goBlack = 0
goTurnCredit goWhite goWhite = 1

goMoveGainBound : ∀ c {mover ds} → GoMoveShape mover ds →
  goTotalGain c ds ≤ goTurnCredit c mover
goMoveGainBound c (goMovePassShape ds) rewrite goNoInsertGainZero c ds = z≤n
goMoveGainBound goBlack (goMoveBlackShape refl ds)
  rewrite goNoInsertGainZero goBlack ds = ≤-refl
goMoveGainBound goWhite (goMoveBlackShape refl ds)
  rewrite goNoInsertGainZero goWhite ds = ≤-refl
goMoveGainBound goBlack (goMoveWhiteShape refl ds)
  rewrite goNoInsertGainZero goBlack ds = ≤-refl
goMoveGainBound goWhite (goMoveWhiteShape refl ds)
  rewrite goNoInsertGainZero goWhite ds = ≤-refl
goMoveGainBound c (goMovePrefix d ds)
  rewrite goPassiveGainZero c d = goMoveGainBound c ds

goOtherColour : GoColour → GoColour
goOtherColour goBlack = goWhite
goOtherColour goWhite = goBlack

goTurnBudget : GoColour → GoColour → Nat → Nat
goTurnBudget c mover zero = 0
goTurnBudget c mover (suc h) =
  goTurnCredit c mover + goTurnBudget c (goOtherColour mover) h

data GoAlternatingRun : GoColour → Nat → List GoCell → List GoCell → Set where
  goAlternatingNil : ∀ {mover s} → GoAlternatingRun mover 0 s s
  goAlternatingCons : ∀ {mover h final} (ds : List GoPointDelta) →
    GoMoveShape mover ds →
    GoAlternatingRun (goOtherColour mover) h (GL.map goAfter ds) final →
    GoAlternatingRun mover (suc h) (GL.map goBefore ds) final

goAlternatingDeficitBound : ∀ c {mover h initial final} (wanted : List GoCell) →
  GoAlternatingRun mover h initial final →
  goColourDeficit c wanted initial ≤
    goTurnBudget c mover h + goColourDeficit c wanted final
goAlternatingDeficitBound c wanted goAlternatingNil = ≤-refl
goAlternatingDeficitBound c {mover} {suc h} {final = final} wanted
  (goAlternatingCons ds shape tail) =
  ≤-trans (goBoardDeficitBound c wanted ds)
    (subst (λ n → goTotalGain c ds +
      goColourDeficit c wanted (GL.map goAfter ds) ≤ n)
      (sym (+-assoc (goTurnCredit c mover)
        (goTurnBudget c (goOtherColour mover) h) (goColourDeficit c wanted final)))
      (+-mono-≤ (goMoveGainBound c shape) (goAlternatingDeficitBound c wanted tail)))

goHistoricalTurnCost : ∀ c {mover h initial wanted} →
  GoAlternatingRun mover h initial wanted →
  goColourDeficit c wanted initial ≤ goTurnBudget c mover h
goHistoricalTurnCost c {mover} {h} {initial} {wanted} run =
  subst (λ n → goColourDeficit c wanted initial ≤ n)
    (trans (cong (goTurnBudget c mover h +_) (goDeficitSelf c wanted))
      (+-identityʳ (goTurnBudget c mover h)))
    (goAlternatingDeficitBound c wanted run)

-- One-step no-reentry for a pruned historical board: if it could meet
-- the next budget, the current board would already meet this budget.
goHistoryNoReentry : ∀ c {mover h} (wanted : List GoCell)
  (ds : List GoPointDelta) → GoMoveShape mover ds →
  goColourDeficit c wanted (GL.map goAfter ds) ≤
    goTurnBudget c (goOtherColour mover) h →
  goColourDeficit c wanted (GL.map goBefore ds) ≤
    goTurnBudget c mover (suc h)
goHistoryNoReentry c wanted ds shape next =
  ≤-trans (goBoardDeficitBound c wanted ds)
    (+-mono-≤ (goMoveGainBound c shape) next)


------------------------------------------------------------------------
-- Exact threshold certificate receiver for the actual minimax unfolding.
-- These constructors carry the quantified coverage, not an asserted inverse.
data ThresholdProof (t : Nat) : BoundTree → Bool → Set where
  thresholdValue : ∀ {b v} {p : ContainsValue b v} {truth} →
    atLeast t v ≡ truth → ThresholdProof t (admittedLeaf b v p) truth
  maxTrueLeft : ∀ {a b} → ThresholdProof t a true → ThresholdProof t (maxNode a b) true
  maxTrueRight : ∀ {a b} → ThresholdProof t b true → ThresholdProof t (maxNode a b) true
  maxFalseBoth : ∀ {a b} → ThresholdProof t a false → ThresholdProof t b false →
    ThresholdProof t (maxNode a b) false
  minFalseLeft : ∀ {a b} → ThresholdProof t a false → ThresholdProof t (minNode a b) false
  minFalseRight : ∀ {a b} → ThresholdProof t b false → ThresholdProof t (minNode a b) false
  minTrueBoth : ∀ {a b} → ThresholdProof t a true → ThresholdProof t b true →
    ThresholdProof t (minNode a b) true

orTrueRight : (b : Bool) → gameOr b true ≡ true
orTrueRight false = refl
orTrueRight true = refl

andFalseRight : (b : Bool) → gameAnd b false ≡ false
andFalseRight false = refl
andFalseRight true = refl

thresholdProofSound : ∀ {t tree truth} →
  ThresholdProof t tree truth → atLeast t (treeValue tree) ≡ truth
thresholdProofSound (thresholdValue eq) = eq
thresholdProofSound {t} (maxTrueLeft {a} {b} p)
  rewrite thresholdMax t (treeValue a) (treeValue b) | thresholdProofSound p = refl
thresholdProofSound {t} (maxTrueRight {a} {b} p)
  rewrite thresholdMax t (treeValue a) (treeValue b) | thresholdProofSound p =
  orTrueRight (atLeast t (treeValue a))
thresholdProofSound {t} (maxFalseBoth {a} {b} p q)
  rewrite thresholdMax t (treeValue a) (treeValue b) | thresholdProofSound p | thresholdProofSound q = refl
thresholdProofSound {t} (minFalseLeft {a} {b} p)
  rewrite thresholdMin t (treeValue a) (treeValue b) | thresholdProofSound p = refl
thresholdProofSound {t} (minFalseRight {a} {b} p)
  rewrite thresholdMin t (treeValue a) (treeValue b) | thresholdProofSound p =
  andFalseRight (atLeast t (treeValue a))
thresholdProofSound {t} (minTrueBoth {a} {b} p q)
  rewrite thresholdMin t (treeValue a) (treeValue b) | thresholdProofSound p | thresholdProofSound q = refl

-- Adjacent integer thresholds uniquely determine a value, including zero.
adjacentThresholdValue : (v x : Nat) →
  atLeast v x ≡ true → atLeast (suc v) x ≡ false → x ≡ v
adjacentThresholdValue zero zero lo hi = refl
adjacentThresholdValue zero (suc x) lo ()
adjacentThresholdValue (suc v) zero () hi
adjacentThresholdValue (suc v) (suc x) lo hi =
  cong suc (adjacentThresholdValue v x lo hi)

twoThresholdExact : (v : Nat) (tree : BoundTree) →
  ThresholdProof v tree true → ThresholdProof (suc v) tree false →
  treeValue tree ≡ v
twoThresholdExact v tree lo hi =
  adjacentThresholdValue v (treeValue tree) (thresholdProofSound lo) (thresholdProofSound hi)


------------------------------------------------------------------------
-- Concrete group retention over an induced colour graph. All paths in
-- the old group stay inside its support, and a new path cannot leave
-- through its unchanged one-hop rim. Reuse GoReach rather than introducing
-- another abstract adequacy carrier.
goColourEdge : ∀ {Point : Set} →
  (Point → Point → Set) → (Point → Set) → Point → Point → Set
goColourEdge Adj Colour p q = Adj p q × Colour q

goTransportInsidePath : ∀ {Point : Set} {Adj : Point → Point → Set}
  {Old New Inside : Point → Set} {root target : Point} →
  Inside root →
  (∀ {p q} → Inside p → Adj p q → Old q → Inside q) →
  (∀ p → Inside p → New p) →
  GoReach (goColourEdge Adj Old) root target →
  GoReach (goColourEdge Adj New) root target
goTransportInsidePath root closed retained goHere = goHere
goTransportInsidePath {Adj = Adj} {Old = Old} {Inside = Inside}
  root closed retained (goExtend {p} {q} path (edge , old)) =
  goExtend (goTransportInsidePath root closed retained path)
    (edge , retained q (closed
      (goClosedReach {Edge = goColourEdge Adj Old} Inside root
        (λ inside (e , colour) → closed inside e colour) path) edge old))

goRetainedGroupForward : ∀ {Point : Set} {Adj : Point → Point → Set}
  {Old New Inside : Point → Set} {root target : Point} →
  Inside root →
  (∀ {p q} → Inside p → Adj p q → Old q → Inside q) →
  (∀ p → Inside p → New p) →
  ((p : Point) → Inside p → GoReach (goColourEdge Adj Old) root p) →
  Inside target → GoReach (goColourEdge Adj New) root target
goRetainedGroupForward root closed retained witness inside =
  goTransportInsidePath root closed retained (witness _ inside)

goRetainedGroupBackward : ∀ {Point : Set} {Adj : Point → Point → Set}
  {Old New Inside : Point → Set} {root target : Point} →
  Inside root →
  (∀ {p q} → Inside p → Adj p q → Old q → Inside q) →
  (∀ {p q} → Inside p → Adj p q → New q → Old q) →
  GoReach (goColourEdge Adj New) root target → Inside target
goRetainedGroupBackward {Adj = Adj} {New = New} {Inside = Inside}
  root closed rimRetained =
  goClosedReach {Edge = goColourEdge Adj New} Inside root
    (λ inside (edge , colour) → closed inside edge (rimRetained inside edge colour))

-- A liberty is an empty point incident to some member of the complete
-- chain. Transport the actual existential witness in both directions.
goLiberty : ∀ {Point : Set} →
  (Point → Point → Set) → (Point → Set) → (Point → Set) → Point → Set
goLiberty {Point} Adj Inside Empty q =
  Σ Point (λ p → Inside p × (Adj p q × Empty q))

goLibertyTransport : ∀ {Point : Set} {Adj : Point → Point → Set}
  {Inside NewInside Empty NewEmpty : Point → Set} {q : Point} →
  (∀ p → Inside p → NewInside p) →
  (∀ p → Inside p → Adj p q → Empty q → NewEmpty q) →
  goLiberty Adj Inside Empty q → goLiberty Adj NewInside NewEmpty q
goLibertyTransport member rim (p , inside , edge , empty) =
  p , member p inside , edge , rim p inside edge empty

------------------------------------------------------------------------
-- Original-liberty injection into the finite attacking-turn budget.
-- The marked carrier is a literal equal-length board mask: selected
-- coordinates start empty and are occupied by the attacker at capture.
-- Unselected coordinates contribute zero regardless of other captures.
-- The concrete capture-boundary producer must establish this mask from
-- initial liberties and first target removal under a defending pass.
data GoLibertyMask (c : GoColour) : Nat →
  List GoCell → List GoCell → List GoCell → Set where
  goLibertyNil : GoLibertyMask c 0 [] [] []
  goLibertySkip : ∀ {n wanted initial final} (a b : GoCell) →
    GoLibertyMask c n wanted initial final →
    GoLibertyMask c n (emptyCell ∷ wanted) (a ∷ initial) (b ∷ final)
  goLibertyBlack : ∀ {n wanted initial final} →
    c ≡ goBlack → GoLibertyMask c n wanted initial final →
    GoLibertyMask c (suc n) (blackCell ∷ wanted)
      (emptyCell ∷ initial) (blackCell ∷ final)
  goLibertyWhite : ∀ {n wanted initial final} →
    c ≡ goWhite → GoLibertyMask c n wanted initial final →
    GoLibertyMask c (suc n) (whiteCell ∷ wanted)
      (emptyCell ∷ initial) (whiteCell ∷ final)

goMissingEmptyWanted : (c : GoColour) (x : GoCell) →
  goMissingColour c emptyCell x ≡ 0
goMissingEmptyWanted goBlack x = refl
goMissingEmptyWanted goWhite x = refl

goLibertyMaskInitial : ∀ {c n wanted initial final} →
  GoLibertyMask c n wanted initial final →
  goColourDeficit c wanted initial ≡ n
goLibertyMaskInitial goLibertyNil = refl
goLibertyMaskInitial {c} (goLibertySkip a b tail)
  rewrite goMissingEmptyWanted c a = goLibertyMaskInitial tail
goLibertyMaskInitial (goLibertyBlack refl tail) =
  cong suc (goLibertyMaskInitial tail)
goLibertyMaskInitial (goLibertyWhite refl tail) =
  cong suc (goLibertyMaskInitial tail)

goLibertyMaskFinal : ∀ {c n wanted initial final} →
  GoLibertyMask c n wanted initial final →
  goColourDeficit c wanted final ≡ 0
goLibertyMaskFinal goLibertyNil = refl
goLibertyMaskFinal {c} (goLibertySkip a b tail)
  rewrite goMissingEmptyWanted c b = goLibertyMaskFinal tail
goLibertyMaskFinal (goLibertyBlack refl tail) = goLibertyMaskFinal tail
goLibertyMaskFinal (goLibertyWhite refl tail) = goLibertyMaskFinal tail

goCaptureRequiresLibertyBudget : ∀ {c mover h n wanted initial final} →
  GoLibertyMask c n wanted initial final →
  GoAlternatingRun mover h initial final →
  n ≤ goTurnBudget c mover h
goCaptureRequiresLibertyBudget {c} {mover} {h} {n} {wanted} {initial} mask run =
  subst (λ x → x ≤ goTurnBudget c mover h) (goLibertyMaskInitial mask)
    (subst (λ x → goColourDeficit c wanted initial ≤ x)
      (trans (cong (goTurnBudget c mover h +_) (goLibertyMaskFinal mask))
        (+-identityʳ (goTurnBudget c mover h)))
      (goAlternatingDeficitBound c wanted run))

-- Distinct vital regions cannot both be filled by one placement.
-- A point's region label is single-valued; the equality contradiction
-- supplies the first-event exclusion used by the two-region life proof.
goOnePlacementNotBothRegions : ∀ {Region : Set} {a b hit : Region} →
  (a ≡ b → ⊥) → hit ≡ a → hit ≡ b → ⊥
goOnePlacementNotBothRegions distinct first second =
  distinct (trans (sym first) second)


------------------------------------------------------------------------
-- First-event exclusion on the actual two-phase placement/capture
-- geometry. Rule fields express local native obligations: one placement
-- at an empty point, capture of complete adjacent owner chains only when
-- they have no pre-removal liberty, and a post-removal invader liberty.
-- No field asserts retained life, region preservation or a minimax value.
record GoAttackRule {Point : Set} (Adj : Point → Point → Set)
  (owner invader : GoCell) (before placed after : Point → GoCell)
  (hit : Point) : Set where
  field
    ownerNotEmpty : owner ≡ emptyCell → ⊥
    ownerNotInvader : owner ≡ invader → ⊥
    hitWasEmpty : before hit ≡ emptyCell
    hitPlaced : placed hit ≡ invader
    invaderNotEmpty : invader ≡ emptyCell → ⊥
    onePlacement : (q : Point) → (q ≡ hit) ⊎ (placed q ≡ before q)
    Removed : Point → Set
    removedOwner : ∀ {q} → Removed q → placed q ≡ owner
    removedEmpty : ∀ {q} → Removed q → after q ≡ emptyCell
    removalSplit : (q : Point) → Removed q ⊎ (after q ≡ placed q)
    removedChainClosed : ∀ {p q} →
      Removed p → Adj p q → placed q ≡ owner → Removed q
    removedNoLiberty : ∀ {p q} →
      Removed p → Adj p q → placed q ≡ emptyCell → ⊥
    invaderHasLiberty :
      Σ Point (λ p → GoReach (goColourEdge Adj (λ q → after q ≡ invader)) hit p ×
        Σ Point (λ q → Adj p q × (after q ≡ emptyCell)))

open GoAttackRule

-- All old owner points survive the placement phase, since the sole
-- placement is at a point that was empty.
goOldOwnerPlaced : ∀ {Point : Set} {Adj : Point → Point → Set}
  {owner invader before placed after hit}
  (rule : GoAttackRule Adj owner invader before placed after hit)
  (q : Point) → before q ≡ owner → placed q ≡ owner
goOldOwnerPlaced {before = before} rule q old with onePlacement rule q
... | inj₁ eq = ⊥-elim (ownerNotEmpty rule
  (trans (sym old) (trans (cong before eq) (hitWasEmpty rule))))
... | inj₂ same = trans same old

goRemovedAlongOldPath : ∀ {Point : Set} {Adj : Point → Point → Set}
  {owner invader before placed after hit root target}
  (rule : GoAttackRule Adj owner invader before placed after hit) →
  Removed rule root →
  GoReach (goColourEdge Adj (λ q → before q ≡ owner)) root target →
  Removed rule target
goRemovedAlongOldPath rule removed goHere = removed
goRemovedAlongOldPath rule removed (goExtend {q = q} path (edge , old)) =
  removedChainClosed rule (goRemovedAlongOldPath rule removed path) edge
    (goOldOwnerPlaced rule q old)

record GoTwoResidualLiberties {Point : Set} (Adj : Point → Point → Set)
  (owner : GoCell) (before : Point → GoCell) (root : Point) : Set where
  field
    rootOwner : before root ≡ owner
    a b pa pb : Point
    distinctLiberties : a ≡ b → ⊥
    aEmpty : before a ≡ emptyCell
    bEmpty : before b ≡ emptyCell
    pathA : GoReach (goColourEdge Adj (λ q → before q ≡ owner)) root pa
    pathB : GoReach (goColourEdge Adj (λ q → before q ≡ owner)) root pb
    edgeA : Adj pa a
    edgeB : Adj pb b

open GoTwoResidualLiberties

-- At most one of the two residual liberties is consumed before capture.
goUnconsumedLiberty : ∀ {Point : Set} {Adj : Point → Point → Set}
  {owner invader before placed after hit root}
  (rule : GoAttackRule Adj owner invader before placed after hit)
  (pair : GoTwoResidualLiberties Adj owner before root) →
  (placed (a pair) ≡ emptyCell) ⊎ (placed (b pair) ≡ emptyCell)
goUnconsumedLiberty rule pair with onePlacement rule (a pair)
... | inj₂ same = inj₁ (trans same (aEmpty pair))
... | inj₁ first with onePlacement rule (b pair)
...   | inj₂ same = inj₂ (trans same (bEmpty pair))
...   | inj₁ second = ⊥-elim (distinctLiberties pair (trans first (sym second)))

goTwoLibertiesExcludeRemoval : ∀ {Point : Set} {Adj : Point → Point → Set}
  {owner invader before placed after hit root}
  (rule : GoAttackRule Adj owner invader before placed after hit) →
  GoTwoResidualLiberties Adj owner before root → Removed rule root → ⊥
goTwoLibertiesExcludeRemoval rule pair removed with goUnconsumedLiberty rule pair
... | inj₁ ea = removedNoLiberty rule
  (goRemovedAlongOldPath rule removed (pathA pair)) (edgeA pair) ea
... | inj₂ eb = removedNoLiberty rule
  (goRemovedAlongOldPath rule removed (pathB pair)) (edgeB pair) eb

goTwoLibertiesRetainStone : ∀ {Point : Set} {Adj : Point → Point → Set}
  {owner invader before placed after hit root}
  (rule : GoAttackRule Adj owner invader before placed after hit) →
  GoTwoResidualLiberties Adj owner before root → after root ≡ owner
goTwoLibertiesRetainStone {root = root} rule pair with removalSplit rule root
... | inj₁ removed = ⊥-elim (goTwoLibertiesExcludeRemoval rule pair removed)
... | inj₂ same = trans same (goOldOwnerPlaced rule root (rootOwner pair))

-- Finite region enumeration: actually construct an empty-coordinate
-- witness or prove that none of the listed coordinates is empty.
data GoPointIn {Point : Set} (p : Point) : List Point → Set where
  goPointHere : ∀ {xs} → GoPointIn p (p ∷ xs)
  goPointThere : ∀ {x xs} → GoPointIn p xs → GoPointIn p (x ∷ xs)

goBlackNotEmpty : blackCell ≡ emptyCell → ⊥
goBlackNotEmpty ()

goWhiteNotEmpty : whiteCell ≡ emptyCell → ⊥
goWhiteNotEmpty ()

goRegionSearchCons : ∀ {Point : Set} (board : Point → GoCell)
  (p : Point) (ps : List Point) →
  (board p ≡ emptyCell → ⊥) →
  ((Σ Point (λ q → GoPointIn q ps × (board q ≡ emptyCell))) ⊎
    (∀ q → GoPointIn q ps → board q ≡ emptyCell → ⊥)) →
  (Σ Point (λ q → GoPointIn q (p ∷ ps) × (board q ≡ emptyCell))) ⊎
  (∀ q → GoPointIn q (p ∷ ps) → board q ≡ emptyCell → ⊥)
goRegionSearchCons board p ps notEmpty (inj₁ (q , member , empty)) =
  inj₁ (q , goPointThere member , empty)
goRegionSearchCons board p ps notEmpty (inj₂ noEmpty) =
  inj₂ λ where
    .p goPointHere empty → notEmpty empty
    q (goPointThere member) empty → noEmpty q member empty

goFindRegionEmpty : ∀ {Point : Set} (board : Point → GoCell)
  (region : List Point) →
  (Σ Point (λ q → GoPointIn q region × (board q ≡ emptyCell))) ⊎
  (∀ q → GoPointIn q region → board q ≡ emptyCell → ⊥)
goFindRegionEmpty board [] = inj₂ (λ q ())
goFindRegionEmpty board (p ∷ ps) with board p in eq
... | emptyCell = inj₁ (p , goPointHere , eq)
... | blackCell = goRegionSearchCons board p ps
  (λ empty → goBlackNotEmpty (trans (sym eq) empty)) (goFindRegionEmpty board ps)
... | whiteCell = goRegionSearchCons board p ps
  (λ empty → goWhiteNotEmpty (trans (sym eq) empty)) (goFindRegionEmpty board ps)

-- A closed original region retains a residual empty point. If the
-- placement is elsewhere, its old witness remains empty. If inside,
-- the invader's mandatory post-capture liberty cannot escape the
-- surviving owner boundary. The finite scan returns the new witness.
goRegionResidualStep : ∀ {Point : Set} {Adj : Point → Point → Set}
  {owner invader before placed after hit}
  (rule : GoAttackRule Adj owner invader before placed after hit)
  (Retained : Point → Set) (region : List Point) →
  (∀ q → Retained q → GoTwoResidualLiberties Adj owner before q) →
  (∀ {p q} → GoPointIn p region → Adj p q →
    GoPointIn q region ⊎ Retained q) →
  (Σ Point (λ q → GoPointIn q region × (before q ≡ emptyCell))) →
  Σ Point (λ q → GoPointIn q region × (after q ≡ emptyCell))
goRegionResidualStep {Adj = Adj} {owner = owner} {invader = invader} {before = before} {placed = placed} {after = after} {hit = hit}
  rule Retained region pairs closed (old , member , empty)
  with goFindRegionEmpty after region
... | inj₁ witness = witness
... | inj₂ noEmpty = ⊥-elim (impossible (onePlacement rule old))
  where
    retained : ∀ q → Retained q → after q ≡ owner
    retained q r = goTwoLibertiesRetainStone rule (pairs q r)

    edgeClosed : ∀ {p q} → GoPointIn p region →
      goColourEdge Adj (λ x → after x ≡ invader) p q → GoPointIn q region
    edgeClosed {q = q} inside (edge , colour) with closed inside edge
    ... | inj₁ next = next
    ... | inj₂ wall = ⊥-elim (ownerNotInvader rule (trans (sym (retained q wall)) colour))

    insideImpossible : GoPointIn hit region → ⊥
    insideImpossible start with invaderHasLiberty rule
    ... | p , path , q , edge , liberty
      with closed (goClosedReach {Edge = goColourEdge Adj (λ x → after x ≡ invader)}
          (λ x → GoPointIn x region) start edgeClosed path) edge
    ...   | inj₁ inside = noEmpty q inside liberty
    ...   | inj₂ wall = ownerNotEmpty rule (trans (sym (retained q wall)) liberty)

    impossible : (old ≡ hit) ⊎ (placed old ≡ before old) → ⊥
    impossible (inj₁ eq) = insideImpossible (subst (λ x → GoPointIn x region) eq member)
    impossible (inj₂ same) with removalSplit rule old
    ... | inj₁ removed = noEmpty old member (removedEmpty rule removed)
    ... | inj₂ unchangedCell = noEmpty old member (trans unchangedCell (trans same empty))


-- The geometry certificate is fixed; residual empty witnesses change.
-- Every retained point can reach a neighbour of EVERY point in each
-- of its two disjoint vital regions using only retained owner support.
record GoFixedVitalPair {Point Region : Set}
  (Adj : Point → Point → Set) (Retained : Point → Set)
  (cells : Region → List Point) (root : Point) : Set where
  constructor goFixedVitalPair
  field
    leftRegion rightRegion : Region
    separate : ∀ q → GoPointIn q (cells leftRegion) →
      GoPointIn q (cells rightRegion) → ⊥
    leftVital : ∀ q → GoPointIn q (cells leftRegion) →
      Σ Point (λ p → GoReach (goColourEdge Adj Retained) root p × Adj p q)
    rightVital : ∀ q → GoPointIn q (cells rightRegion) →
      Σ Point (λ p → GoReach (goColourEdge Adj Retained) root p × Adj p q)

open GoFixedVitalPair

record GoLifeResidual {Point Region : Set}
  (owner : GoCell) (Retained : Point → Set)
  (cells : Region → List Point) (board : Point → GoCell) : Set where
  constructor goLifeResidual
  field
    retainedOwner : ∀ p → Retained p → board p ≡ owner
    regionEmpty : ∀ r → Σ Point (λ p → GoPointIn p (cells r) × (board p ≡ emptyCell))

open GoLifeResidual

goMapRetainedPath : ∀ {Point : Set} {Adj : Point → Point → Set}
  {Retained : Point → Set} {owner : GoCell} {board : Point → GoCell}
  {root target : Point} →
  (∀ p → Retained p → board p ≡ owner) →
  GoReach (goColourEdge Adj Retained) root target →
  GoReach (goColourEdge Adj (λ p → board p ≡ owner)) root target
goMapRetainedPath keep goHere = goHere
goMapRetainedPath keep (goExtend {q = q} path (edge , member)) =
  goExtend (goMapRetainedPath keep path) (edge , keep q member)

goBuildResidualLiberties : ∀ {Point Region : Set}
  {Adj : Point → Point → Set} {Retained : Point → Set}
  {cells : Region → List Point} {owner : GoCell} {board : Point → GoCell}
  {root : Point} →
  GoLifeResidual owner Retained cells board → Retained root →
  GoFixedVitalPair Adj Retained cells root →
  GoTwoResidualLiberties Adj owner board root
goBuildResidualLiberties {cells = cells} {root = root} state rootMember pair
  with regionEmpty state (leftRegion pair) | regionEmpty state (rightRegion pair)
... | a₀ , ma , ea | b₀ , mb , eb
  with leftVital pair a₀ ma | rightVital pair b₀ mb
...   | pa₀ , la , aa | pb₀ , lb , ab =
  record
    { rootOwner = retainedOwner state root rootMember
    ; a = a₀ ; b = b₀ ; pa = pa₀ ; pb = pb₀
    ; distinctLiberties = λ eq → separate pair b₀
        (subst (λ q → GoPointIn q (cells (leftRegion pair))) eq ma) mb
    ; aEmpty = ea ; bEmpty = eb
    ; pathA = goMapRetainedPath (retainedOwner state) la
    ; pathB = goMapRetainedPath (retainedOwner state) lb
    ; edgeA = aa ; edgeB = ab }

-- Actual first-event induction: both halves of the residual are
-- reconstructed from the fixed certificate after every attack.
goLifeAttackStep : ∀ {Point Region : Set} {Adj : Point → Point → Set}
  {owner invader before placed after hit}
  (rule : GoAttackRule Adj owner invader before placed after hit)
  (Retained : Point → Set) (cells : Region → List Point) →
  (∀ q → Retained q → GoFixedVitalPair Adj Retained cells q) →
  (∀ r {p q} → GoPointIn p (cells r) → Adj p q →
    GoPointIn q (cells r) ⊎ Retained q) →
  GoLifeResidual owner Retained cells before →
  GoLifeResidual owner Retained cells after
goLifeAttackStep {Adj = Adj} {owner = owner} {before = before} rule Retained cells pairs closed state =
  goLifeResidual
    (λ q member → goTwoLibertiesRetainStone rule (liberties q member))
    (λ r → goRegionResidualStep rule Retained (cells r) liberties
      (closed r) (regionEmpty state r))
  where
    liberties : ∀ q → Retained q → GoTwoResidualLiberties Adj owner before q
    liberties q member = goBuildResidualLiberties state member (pairs q member)

data GoPassDefenseRun {Point : Set} (Adj : Point → Point → Set)
  (owner invader : GoCell) : (Point → GoCell) → (Point → GoCell) → Set where
  goDefenseDone : ∀ {board} → GoPassDefenseRun Adj owner invader board board
  goDefensePass : ∀ {board final} →
    GoPassDefenseRun Adj owner invader board final →
    GoPassDefenseRun Adj owner invader board final
  goDefenseAttack : ∀ {before placed after final hit} →
    GoAttackRule Adj owner invader before placed after hit →
    GoPassDefenseRun Adj owner invader after final →
    GoPassDefenseRun Adj owner invader before final

goLifePassDefense : ∀ {Point Region : Set} {Adj : Point → Point → Set}
  {owner invader before final}
  (Retained : Point → Set) (cells : Region → List Point) →
  (∀ q → Retained q → GoFixedVitalPair Adj Retained cells q) →
  (∀ r {p q} → GoPointIn p (cells r) → Adj p q →
    GoPointIn q (cells r) ⊎ Retained q) →
  GoPassDefenseRun Adj owner invader before final →
  GoLifeResidual owner Retained cells before →
  GoLifeResidual owner Retained cells final
goLifePassDefense Retained cells pairs closed goDefenseDone state = state
goLifePassDefense Retained cells pairs closed (goDefensePass tail) state =
  goLifePassDefense Retained cells pairs closed tail state
goLifePassDefense Retained cells pairs closed (goDefenseAttack rule tail) state =
  goLifePassDefense Retained cells pairs closed tail
    (goLifeAttackStep rule Retained cells pairs closed state)

-- Attacker-only occupancy monotonicity on originally empty points.
goPlacedInvaderRetained : ∀ {Point : Set} {Adj : Point → Point → Set}
  {owner invader before placed after hit}
  (rule : GoAttackRule Adj owner invader before placed after hit) →
  (q : Point) → placed q ≡ invader → after q ≡ invader
goPlacedInvaderRetained rule q colour with removalSplit rule q
... | inj₁ removed = ⊥-elim (ownerNotInvader rule (trans (sym (removedOwner rule removed)) colour))
... | inj₂ same = trans same colour

goInvaderBeforeRetained : ∀ {Point : Set} {Adj : Point → Point → Set}
  {owner invader before placed after hit}
  (rule : GoAttackRule Adj owner invader before placed after hit) →
  (q : Point) → before q ≡ invader → after q ≡ invader
goInvaderBeforeRetained {before = before} rule q colour with onePlacement rule q
... | inj₁ eq = ⊥-elim (invaderNotEmpty rule
  (trans (sym colour) (trans (cong before eq) (hitWasEmpty rule))))
... | inj₂ same = goPlacedInvaderRetained rule q (trans same colour)

goEmptyOrInvaderStep : ∀ {Point : Set} {Adj : Point → Point → Set}
  {owner invader before placed after hit}
  (rule : GoAttackRule Adj owner invader before placed after hit) →
  (q : Point) → (before q ≡ emptyCell) ⊎ (before q ≡ invader) →
  (after q ≡ emptyCell) ⊎ (after q ≡ invader)
goEmptyOrInvaderStep rule q (inj₂ colour) = inj₂ (goInvaderBeforeRetained rule q colour)
goEmptyOrInvaderStep {placed = placed} rule q (inj₁ empty) with onePlacement rule q
... | inj₁ eq = inj₂ (goPlacedInvaderRetained rule q (trans (cong placed eq) (hitPlaced rule)))
... | inj₂ same with removalSplit rule q
...   | inj₁ removed = inj₁ (removedEmpty rule removed)
...   | inj₂ unchangedCell = inj₁ (trans unchangedCell (trans same empty))

-- At actual first removal every marked original liberty adjacent to
-- the still-intact chain is occupied by the attacker after the move.
goFirstRemovalFillsLiberty : ∀ {Point : Set} {Adj : Point → Point → Set}
  {owner invader before placed after hit root p q}
  (rule : GoAttackRule Adj owner invader before placed after hit) →
  Removed rule root →
  GoReach (goColourEdge Adj (λ x → before x ≡ owner)) root p →
  Adj p q → (before q ≡ emptyCell) ⊎ (before q ≡ invader) →
  after q ≡ invader
goFirstRemovalFillsLiberty {q = q} rule removed path edge (inj₂ colour) =
  goInvaderBeforeRetained rule q colour
goFirstRemovalFillsLiberty {placed = placed} {q = q} rule removed path edge (inj₁ empty)
  with onePlacement rule q
... | inj₁ eq = goPlacedInvaderRetained rule q (trans (cong placed eq) (hitPlaced rule))
... | inj₂ same = ⊥-elim (removedNoLiberty rule
  (goRemovedAlongOldPath rule removed path) edge (trans same empty))

goOriginalLibertyAfterPrefix : ∀ {Point : Set} {Adj : Point → Point → Set}
  {owner invader initial final} →
  GoPassDefenseRun Adj owner invader initial final →
  (q : Point) → (initial q ≡ emptyCell) ⊎ (initial q ≡ invader) →
  (final q ≡ emptyCell) ⊎ (final q ≡ invader)
goOriginalLibertyAfterPrefix goDefenseDone q occupancy = occupancy
goOriginalLibertyAfterPrefix (goDefensePass tail) q occupancy =
  goOriginalLibertyAfterPrefix tail q occupancy
goOriginalLibertyAfterPrefix (goDefenseAttack rule tail) q occupancy =
  goOriginalLibertyAfterPrefix tail q (goEmptyOrInvaderStep rule q occupancy)

goOriginalLibertyAtFirstRemoval : ∀ {Point : Set} {Adj : Point → Point → Set}
  {owner invader initial before placed after hit root p q} →
  GoPassDefenseRun Adj owner invader initial before →
  (rule : GoAttackRule Adj owner invader before placed after hit) →
  Removed rule root →
  GoReach (goColourEdge Adj (λ x → before x ≡ owner)) root p →
  Adj p q → initial q ≡ emptyCell → after q ≡ invader
goOriginalLibertyAtFirstRemoval {q = q} prefix rule removed path edge empty =
  goFirstRemovalFillsLiberty rule removed path edge
    (goOriginalLibertyAfterPrefix prefix q (inj₁ empty))

-- Enumerate the actual finite marked board, constructing the mask
-- consumed by goCaptureRequiresLibertyBudget. No asserted cardinality
-- or assumed aggregate deficit equality is needed.
goMarkColour : GoColour → GoCell
goMarkColour goBlack = blackCell
goMarkColour goWhite = whiteCell

goMarkCount : ∀ {Point : Set} → (Point → Bool) → List Point → Nat
goMarkCount marked [] = 0
goMarkCount marked (p ∷ ps) with marked p
... | false = goMarkCount marked ps
... | true = suc (goMarkCount marked ps)

goMarkWanted : ∀ {Point : Set} → GoColour → (Point → Bool) →
  List Point → List GoCell
goMarkWanted c marked [] = []
goMarkWanted c marked (p ∷ ps) with marked p
... | false = emptyCell ∷ goMarkWanted c marked ps
... | true = goMarkColour c ∷ goMarkWanted c marked ps

goBuildCaptureMask : ∀ {Point : Set} (c : GoColour)
  (marked : Point → Bool) (initial final : Point → GoCell)
  (points : List Point) →
  (∀ p → marked p ≡ true → initial p ≡ emptyCell) →
  (∀ p → marked p ≡ true → final p ≡ goMarkColour c) →
  GoLibertyMask c (goMarkCount marked points)
    (goMarkWanted c marked points) (GL.map initial points) (GL.map final points)
goBuildCaptureMask c marked initial final [] old new = goLibertyNil
goBuildCaptureMask goBlack marked initial final (p ∷ ps) old new with marked p in eq
... | false = goLibertySkip (initial p) (final p)
  (goBuildCaptureMask goBlack marked initial final ps old new)
... | true rewrite old p eq | new p eq =
  goLibertyBlack refl (goBuildCaptureMask goBlack marked initial final ps old new)
goBuildCaptureMask goWhite marked initial final (p ∷ ps) old new with marked p in eq
... | false = goLibertySkip (initial p) (final p)
  (goBuildCaptureMask goWhite marked initial final ps old new)
... | true rewrite old p eq | new p eq =
  goLibertyWhite refl (goBuildCaptureMask goWhite marked initial final ps old new)

goMarkedCaptureBudget : ∀ {Point : Set} (c : GoColour)
  (marked : Point → Bool) (initial final : Point → GoCell)
  (points : List Point) {mover h} →
  (∀ p → marked p ≡ true → initial p ≡ emptyCell) →
  (∀ p → marked p ≡ true → final p ≡ goMarkColour c) →
  GoAlternatingRun mover h (GL.map initial points) (GL.map final points) →
  goMarkCount marked points ≤ goTurnBudget c mover h
goMarkedCaptureBudget c marked initial final points old new run =
  goCaptureRequiresLibertyBudget (goBuildCaptureMask c marked initial final points old new) run


------------------------------------------------------------------------
-- DCP1 uses signed scores; encode by a common nonnegative offset within
-- the admitted bounded score range. These exact arithmetic laws pay the
-- threshold and min/max transport, independently of any chosen offset.
offsetThreshold : (k t x : Nat) →
  atLeast (k + t) (k + x) ≡ atLeast t x
offsetThreshold zero t x = refl
offsetThreshold (suc k) t x = offsetThreshold k t x

offsetMax : (k x y : Nat) →
  k + (x N.⊔ y) ≡ (k + x) N.⊔ (k + y)
offsetMax zero x y = refl
offsetMax (suc k) x y = cong suc (offsetMax k x y)

offsetMin : (k x y : Nat) →
  k + (x N.⊓ y) ≡ (k + x) N.⊓ (k + y)
offsetMin zero x y = refl
offsetMin (suc k) x y = cong suc (offsetMin k x y)

-- The finite wire receiver checks an exact root and every outgoing edge
-- of every reached member. Its negative result uses the earlier
-- closedComponentExcludesMate theorem, with no new inverse assumption.


------------------------------------------------------------------------
-- Concrete point-delta lowering from the two-phase attack facts.
-- A board enumeration records the unique hit and all other points as
-- nonhits. The result constructs GoMoveShape rather than assumes it.
goPlacedDelta : GoColour → GoPointDelta
goPlacedDelta goBlack = blackPlaced
goPlacedDelta goWhite = whitePlaced

goOpponentRemovedDelta : GoColour → GoPointDelta
goOpponentRemovedDelta goBlack = whiteCaptured
goOpponentRemovedDelta goWhite = blackCaptured

goPlacedBefore : ∀ c → goBefore (goPlacedDelta c) ≡ emptyCell
goPlacedBefore goBlack = refl
goPlacedBefore goWhite = refl

goPlacedAfter : ∀ c → goAfter (goPlacedDelta c) ≡ goMarkColour c
goPlacedAfter goBlack = refl
goPlacedAfter goWhite = refl

goRemovedBefore : ∀ c → goBefore (goOpponentRemovedDelta c) ≡ goMarkColour (goOtherColour c)
goRemovedBefore goBlack = refl
goRemovedBefore goWhite = refl

goRemovedAfter : ∀ c → goAfter (goOpponentRemovedDelta c) ≡ emptyCell
goRemovedAfter goBlack = refl
goRemovedAfter goWhite = refl

goRemovedPassive : ∀ c → GoPassiveDelta (goOpponentRemovedDelta c)
goRemovedPassive goBlack = goPassiveWhiteCapture
goRemovedPassive goWhite = goPassiveBlackCapture

goHitLower : ∀ {Point : Set} {Adj : Point → Point → Set}
  (c : GoColour) {before placed after hit} →
  (rule : GoAttackRule Adj (goMarkColour (goOtherColour c))
    (goMarkColour c) before placed after hit) →
  (goBefore (goPlacedDelta c) ≡ before hit) ×
  (goAfter (goPlacedDelta c) ≡ after hit)
goHitLower c {hit = hit} rule =
  trans (goPlacedBefore c) (sym (hitWasEmpty rule)) ,
  trans (goPlacedAfter c) (sym (goPlacedInvaderRetained rule hit (hitPlaced rule)))

goAwayLower : ∀ {Point : Set} {Adj : Point → Point → Set}
  (c : GoColour) {before placed after hit} →
  (rule : GoAttackRule Adj (goMarkColour (goOtherColour c))
    (goMarkColour c) before placed after hit) →
  (q : Point) → (q ≡ hit → ⊥) →
  Σ GoPointDelta (λ d → GoPassiveDelta d ×
    ((goBefore d ≡ before q) × (goAfter d ≡ after q)))
goAwayLower c {before = before} rule q away with onePlacement rule q
... | inj₁ eq = ⊥-elim (away eq)
... | inj₂ same with removalSplit rule q
...   | inj₁ gone =
  goOpponentRemovedDelta c , goRemovedPassive c ,
    trans (goRemovedBefore c) (sym (trans (sym same) (removedOwner rule gone))) ,
    trans (goRemovedAfter c) (sym (removedEmpty rule gone))
...   | inj₂ equal =
  unchanged (before q) , goPassiveUnchanged (before q) , refl , sym (trans equal same)

goLowerPassiveList : ∀ {Point : Set} {Adj : Point → Point → Set}
  (c : GoColour) {before placed after hit} →
  (rule : GoAttackRule Adj (goMarkColour (goOtherColour c))
    (goMarkColour c) before placed after hit) →
  (xs : List Point) → (∀ q → GoPointIn q xs → q ≡ hit → ⊥) →
  Σ (List GoPointDelta) (λ ds → GoNoInsert ds ×
    ((GL.map goBefore ds ≡ GL.map before xs) ×
     (GL.map goAfter ds ≡ GL.map after xs)))
goLowerPassiveList c rule [] away = [] , goNoInsertNil , refl , refl
goLowerPassiveList c rule (q ∷ qs) away
  with goAwayLower c rule q (away q goPointHere)
     | goLowerPassiveList c rule qs (λ p member → away p (goPointThere member))
... | d , passive , old , new | ds , noInsert , olds , news =
  (d ∷ ds) , goNoInsertCons passive noInsert ,
    cong₂ _∷_ old olds , cong₂ _∷_ new news

data GoUniqueHit {Point : Set} (hit : Point) : List Point → Set where
  goHitHead : ∀ {qs} →
    (∀ q → GoPointIn q qs → q ≡ hit → ⊥) →
    GoUniqueHit hit (hit ∷ qs)
  goHitLater : ∀ {q qs} → (q ≡ hit → ⊥) →
    GoUniqueHit hit qs → GoUniqueHit hit (q ∷ qs)

goInsertShape : ∀ c {ds} → GoNoInsert ds → GoMoveShape c (goPlacedDelta c ∷ ds)
goInsertShape goBlack noInsert = goMoveBlackShape refl noInsert
goInsertShape goWhite noInsert = goMoveWhiteShape refl noInsert

goLowerAttackList : ∀ {Point : Set} {Adj : Point → Point → Set}
  (c : GoColour) {before placed after hit} →
  (rule : GoAttackRule Adj (goMarkColour (goOtherColour c))
    (goMarkColour c) before placed after hit) →
  (xs : List Point) → GoUniqueHit hit xs →
  Σ (List GoPointDelta) (λ ds → GoMoveShape c ds ×
    ((GL.map goBefore ds ≡ GL.map before xs) ×
     (GL.map goAfter ds ≡ GL.map after xs)))
goLowerAttackList c rule (hit ∷ qs) (goHitHead away)
  with goHitLower c rule | goLowerPassiveList c rule qs away
... | old , new | ds , noInsert , olds , news =
  (goPlacedDelta c ∷ ds) , goInsertShape c noInsert ,
    cong₂ _∷_ old olds , cong₂ _∷_ new news
goLowerAttackList c rule (q ∷ qs) (goHitLater away tail)
  with goAwayLower c rule q away | goLowerAttackList c rule qs tail
... | d , passive , old , new | ds , shape , olds , news =
  (d ∷ ds) , goMovePrefix passive shape ,
    cong₂ _∷_ old olds , cong₂ _∷_ new news
