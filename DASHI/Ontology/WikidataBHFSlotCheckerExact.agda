{-# OPTIONS --safe #-}
module DASHI.Ontology.WikidataBHFSlotCheckerExact where

------------------------------------------------------------------------
-- READ-ONLY B/H/F SLOT CHECKER
--
-- This is the typed core for the next Wikidata phase.  It consumes a
-- normalized parent/root identifier, classifies it into constitution (B),
-- agency/history (H), role/frame (F), or unresolved, and emits a review
-- row.  It does not edit Wikidata and does not promote a proposal to truth.
--
-- CSV/QLever parsing remains an outer acquisition concern.  Keeping the
-- kernel carrier typed means an unresolved or unrecognised QID cannot be
-- silently assigned a slot.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.String using (String)

data Slot : Set where
  constitution : Slot
  agencyHistory : Slot
  roleFrame : Slot
  unresolved : Slot

data RootId : Set where
  q41176 : RootId
  q811979 : RootId
  q43229 : RootId
  q1530022 : RootId
  q105889895 : RootId
  q12910132 : RootId
  q2514663 : RootId
  unknownRoot : RootId

slotForRoot : RootId → Slot
slotForRoot q41176 = constitution
slotForRoot q811979 = constitution
slotForRoot q43229 = agencyHistory
slotForRoot q1530022 = agencyHistory
slotForRoot q105889895 = roleFrame
slotForRoot q12910132 = roleFrame
slotForRoot q2514663 = roleFrame
slotForRoot unknownRoot = unresolved

data CollisionKind : Set where
  noCollision : CollisionKind
  orthogonalCollision : CollisionKind
  unresolvedCollision : CollisionKind

collisionKind : Slot → Slot → CollisionKind
collisionKind constitution constitution = noCollision
collisionKind agencyHistory agencyHistory = noCollision
collisionKind roleFrame roleFrame = noCollision
collisionKind unresolved _ = unresolvedCollision
collisionKind _ unresolved = unresolvedCollision
collisionKind _ _ = orthogonalCollision

data ReviewAction : Set where
  retainBaseCandidate : ReviewAction
  proposeSplitCollapsedEntity : ReviewAction
  holdForHumanReview : ReviewAction

actionForCollision : CollisionKind → ReviewAction
actionForCollision noCollision = retainBaseCandidate
actionForCollision orthogonalCollision = proposeSplitCollapsedEntity
actionForCollision unresolvedCollision = holdForHumanReview

record ParentObservation : Set where
  constructor parent-observation
  field
    childId : String
    parentId : RootId

record ReviewRow : Set where
  constructor review-row
  field
    child : String
    parent : RootId
    slot : Slot
    collision : CollisionKind
    action : ReviewAction

reviewRow : ParentObservation → RootId → ReviewRow
reviewRow observation otherParent =
  review-row
    (ParentObservation.childId observation)
    (ParentObservation.parentId observation)
    (slotForRoot (ParentObservation.parentId observation))
    (collisionKind
      (slotForRoot (ParentObservation.parentId observation))
      (slotForRoot otherParent))
    (actionForCollision
      (collisionKind
        (slotForRoot (ParentObservation.parentId observation))
        (slotForRoot otherParent)))

record ReviewQueue : Set where
  constructor review-queue
  field
    rows : List ReviewRow
    proposalOnly : Bool
    editsPermitted : Bool

canonicalReviewQueueBoundary : ReviewQueue
canonicalReviewQueueBoundary =
  review-queue [] true false

orthogonalParentsProduceProposal :
  collisionKind constitution roleFrame ≡ orthogonalCollision
orthogonalParentsProduceProposal = refl

unknownParentIsHeld :
  actionForCollision (collisionKind unresolved constitution)
  ≡ holdForHumanReview
unknownParentIsHeld = refl

sameSlotDoesNotCollide :
  collisionKind constitution constitution ≡ noCollision
sameSlotDoesNotCollide = refl

pilotReligiousSiteIsRoleFrame :
  slotForRoot q105889895 ≡ roleFrame
pilotReligiousSiteIsRoleFrame = refl

pilotBuiltStructureIsConstitution :
  slotForRoot q811979 ≡ constitution
pilotBuiltStructureIsConstitution = refl


------------------------------------------------------------------------
-- Batch fold and collision-count carrier.
------------------------------------------------------------------------

record BatchCandidate : Set where
  constructor batch-candidate
  field
    observation : ParentObservation
    comparisonParent : RootId

batchReviewRows : List BatchCandidate → List ReviewRow
batchReviewRows [] = []
batchReviewRows (candidate ∷ candidates) =
  reviewRow
    (BatchCandidate.observation candidate)
    (BatchCandidate.comparisonParent candidate)
  ∷ batchReviewRows candidates

batchLength : {A : Set} → List A → Nat
batchLength [] = zero
batchLength (_ ∷ xs) = suc (batchLength xs)

batchReviewRowsPreserveInput :
  (candidates : List BatchCandidate) →
  batchLength (batchReviewRows candidates) ≡ batchLength candidates
batchReviewRowsPreserveInput [] = refl
batchReviewRowsPreserveInput (_ ∷ candidates) =
  batchReviewRowsPreserveInput candidates

orthogonalContribution : CollisionKind → Nat
orthogonalContribution orthogonalCollision = suc zero
orthogonalContribution _ = zero

orthogonalRowCount : List ReviewRow → Nat
orthogonalRowCount [] = zero
orthogonalRowCount
  (review-row child parent slot collision action ∷ rows) =
  orthogonalContribution collision + orthogonalRowCount rows

batchOrthogonalCount : List BatchCandidate → Nat
batchOrthogonalCount candidates =
  orthogonalRowCount (batchReviewRows candidates)

pinnedWorshipBatch : List BatchCandidate
pinnedWorshipBatch =
  batch-candidate
    (parent-observation "Q1370598" q811979)
    q105889895
  ∷ batch-candidate
    (parent-observation "Q1370598" q105889895)
    q811979
  ∷ []

pinnedWorshipBatchHasTwoRows :
  batchLength pinnedWorshipBatch ≡ 2
pinnedWorshipBatchHasTwoRows = refl

pinnedWorshipBatchHasTwoOrthogonalCollisions :
  batchOrthogonalCount pinnedWorshipBatch ≡ 2
pinnedWorshipBatchHasTwoOrthogonalCollisions = refl

record BatchSummary : Set where
  constructor batch-summary
  field
    inputRows : Nat
    outputRows : Nat
    orthogonalCollisions : Nat
    proposalOnly : Bool
    reviewRequired : Bool

pinnedWorshipBatchSummary : BatchSummary
pinnedWorshipBatchSummary =
  batch-summary
    (batchLength pinnedWorshipBatch)
    (batchLength (batchReviewRows pinnedWorshipBatch))
    (batchOrthogonalCount pinnedWorshipBatch)
    true
    true

pinnedWorshipBatchIsProposalOnly :
  BatchSummary.proposalOnly pinnedWorshipBatchSummary ≡ true
pinnedWorshipBatchIsProposalOnly = refl


record PinnedBHFReceipt : Set where
  constructor pinned-bhf-receipt
  field
    exportSha256 : String
    inputRows : Nat
    beforeP279Edges : Nat
    afterCoreConstitutionEdges : Nat
    residualEdges : Nat
    collisionItems : Nat
    reviewRows : Nat
    proposalOnlyReceipt : Bool
    editsPermittedReceipt : Bool

pinnedBHFReceipt : PinnedBHFReceipt
pinnedBHFReceipt =
  pinned-bhf-receipt
    "1b4cf8506aae18f7327d4b4de42a53f3451dd157afadc893a729e2afd0e18e07"
    17
    9
    2
    7
    2
    9
    true
    false

pinnedBHFReceiptHas17Rows :
  PinnedBHFReceipt.inputRows pinnedBHFReceipt ≡ 17
pinnedBHFReceiptHas17Rows = refl

pinnedBHFReceiptHas9P279Edges :
  PinnedBHFReceipt.beforeP279Edges pinnedBHFReceipt ≡ 9
pinnedBHFReceiptHas9P279Edges = refl

pinnedBHFReceiptHas2CoreEdges :
  PinnedBHFReceipt.afterCoreConstitutionEdges pinnedBHFReceipt ≡ 2
pinnedBHFReceiptHas2CoreEdges = refl

pinnedBHFReceiptHas7ResidualEdges :
  PinnedBHFReceipt.residualEdges pinnedBHFReceipt ≡ 7
pinnedBHFReceiptHas7ResidualEdges = refl

pinnedBHFReceiptHas2CollisionItems :
  PinnedBHFReceipt.collisionItems pinnedBHFReceipt ≡ 2
pinnedBHFReceiptHas2CollisionItems = refl

pinnedBHFReceiptHas9ReviewRows :
  PinnedBHFReceipt.reviewRows pinnedBHFReceipt ≡ 9
pinnedBHFReceiptHas9ReviewRows = refl

pinnedBHFReceiptIsProposalOnly :
  PinnedBHFReceipt.proposalOnlyReceipt pinnedBHFReceipt ≡ true
pinnedBHFReceiptIsProposalOnly = refl

pinnedBHFReceiptDisallowsEdits :
  PinnedBHFReceipt.editsPermittedReceipt pinnedBHFReceipt ≡ false
pinnedBHFReceiptDisallowsEdits = refl
