{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.BalabanClayT2PeriodicAdjacencyBFSExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Data.Nat.Properties using
  (+-assoc; *-comm; *-distribˡ-+; *-distribʳ-+; *-suc; *-zeroʳ)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)

open import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier
open import DASHI.Physics.YangMills.BalabanRootedPolymerWordEntropyExact using
  (SignedAxis4; signedDirectionEnumeration; signedDirectionEnumerationComplete)
import DASHI.Physics.YangMills.BalabanClayT2PeriodicBlockPolymerCarrierExact as Periodic
open import DASHI.Physics.YangMills.CompactLieProofLevel

------------------------------------------------------------------------
-- Literal periodic adjacency and the canonical BFS/DFS proof boundary.
-- This is repository-specific finite graph theory; no external source is
-- expected for the rooted-shell injection or decoder.
------------------------------------------------------------------------

lastCyclic : ∀ {n} → CyclicIndex (suc n)
lastCyclic {zero} = zeroᵢ
lastCyclic {suc n} = sucᵢ lastCyclic

cyclicSuccessor : ∀ {n} → CyclicIndex (suc n) → CyclicIndex (suc n)
cyclicSuccessor {zero} zeroᵢ = zeroᵢ
cyclicSuccessor {suc n} zeroᵢ = sucᵢ zeroᵢ
cyclicSuccessor {suc n} (sucᵢ index)
  with cyclicIndexDecidableEquality index lastCyclic
... | yes _ = zeroᵢ
... | no _ = sucᵢ (cyclicSuccessor index)

cyclicPredecessor : ∀ {n} → CyclicIndex (suc n) → CyclicIndex (suc n)
cyclicPredecessor {zero} zeroᵢ = zeroᵢ
cyclicPredecessor {suc n} zeroᵢ = sucᵢ lastCyclic
cyclicPredecessor {suc n} (sucᵢ zeroᵢ) = zeroᵢ
cyclicPredecessor {suc n} (sucᵢ (sucᵢ index)) =
  sucᵢ (cyclicPredecessor (sucᵢ index))

stepCoordinate : ∀ {n} → Bool → CyclicIndex (suc n) → CyclicIndex (suc n)
stepCoordinate false = cyclicPredecessor
stepCoordinate true = cyclicSuccessor

updateAxis :
  ∀ {n} → Axis4 →
  (CyclicIndex (suc n) → CyclicIndex (suc n)) →
  Periodic.PeriodicBlock n → Periodic.PeriodicBlock n
updateAxis zeroᵢ update (pair (pair c0 c1) (pair c2 c3)) =
  pair (pair (update c0) c1) (pair c2 c3)
updateAxis (sucᵢ zeroᵢ) update (pair (pair c0 c1) (pair c2 c3)) =
  pair (pair c0 (update c1)) (pair c2 c3)
updateAxis (sucᵢ (sucᵢ zeroᵢ)) update (pair (pair c0 c1) (pair c2 c3)) =
  pair (pair c0 c1) (pair (update c2) c3)
updateAxis (sucᵢ (sucᵢ (sucᵢ zeroᵢ))) update
  (pair (pair c0 c1) (pair c2 c3)) =
  pair (pair c0 c1) (pair c2 (update c3))

signedStep :
  ∀ {n} → Periodic.PeriodicBlock n → SignedAxis4 → Periodic.PeriodicBlock n
signedStep block (pair axis orientation) =
  updateAxis axis (stepCoordinate orientation) block

data ReachedByDirection {n}
    (left right : Periodic.PeriodicBlock n) :
    List SignedAxis4 → Set where
  reachedHere : ∀ {direction directions} →
    signedStep left direction ≡ right →
    ReachedByDirection left right (direction ∷ directions)
  reachedThere : ∀ {direction directions} →
    ReachedByDirection left right directions →
    ReachedByDirection left right (direction ∷ directions)

PeriodicNearestNeighbour :
  ∀ {n} → Periodic.PeriodicBlock n → Periodic.PeriodicBlock n → Set
PeriodicNearestNeighbour left right =
  ReachedByDirection left right signedDirectionEnumeration

directionFromWitness :
  ∀ {n left right directions} →
  ReachedByDirection {n} left right directions → SignedAxis4
directionFromWitness (reachedHere {direction = direction} equality) = direction
directionFromWitness (reachedThere witness) = directionFromWitness witness

directionWitnessExact :
  ∀ {n left right directions}
    (witness : ReachedByDirection {n} left right directions) →
  signedStep left (directionFromWitness witness) ≡ right
directionWitnessExact (reachedHere equality) = equality
directionWitnessExact (reachedThere witness) = directionWitnessExact witness

reachedByDirectionDecidable :
  ∀ {n} (left right : Periodic.PeriodicBlock n) directions →
  Dec (ReachedByDirection left right directions)
reachedByDirectionDecidable left right [] = no (λ ())
reachedByDirectionDecidable {n} left right (direction ∷ directions)
  with periodicTorus4DecidableEquality (suc n) (signedStep left direction) right
     | reachedByDirectionDecidable left right directions
... | yes equality | tailDecision = yes (reachedHere equality)
... | no notHere | yes tail = yes (reachedThere tail)
... | no notHere | no notThere = no λ where
    (reachedHere equality) → notHere equality
    (reachedThere witness) → notThere witness

nearestNeighbourDecidable :
  ∀ {n} (left right : Periodic.PeriodicBlock n) →
  Dec (PeriodicNearestNeighbour left right)
nearestNeighbourDecidable left right =
  reachedByDirectionDecidable left right signedDirectionEnumeration

defaultDirection : SignedAxis4
defaultDirection = pair zeroᵢ false

directionOfBlocks :
  ∀ {n} → Periodic.PeriodicBlock n → Periodic.PeriodicBlock n → SignedAxis4
directionOfBlocks left right with nearestNeighbourDecidable left right
... | yes witness = directionFromWitness witness
... | no _ = defaultDirection

directionReconstructsBlocks :
  ∀ {n} (left right : Periodic.PeriodicBlock n) →
  PeriodicNearestNeighbour left right →
  signedStep left (directionOfBlocks left right) ≡ right
directionReconstructsBlocks left right adjacent
  with nearestNeighbourDecidable left right
... | yes witness = directionWitnessExact witness
... | no notAdjacent = emptyEliminate (notAdjacent adjacent)
  where
  emptyEliminate : ∀ {A : Set} → Empty → A
  emptyEliminate ()

signedStepAdjacent :
  ∀ {n} (block : Periodic.PeriodicBlock n) direction →
  PeriodicNearestNeighbour block (signedStep block direction)
signedStepAdjacent block direction =
  fromEnumeration (signedDirectionEnumerationComplete direction)
  where
  fromEnumeration :
    ∀ {directions} → direction ∈ directions →
    ReachedByDirection block (signedStep block direction) directions
  fromEnumeration here = reachedHere refl
  fromEnumeration (there membership) = reachedThere (fromEnumeration membership)

periodicAdjacencyData : ∀ n → Periodic.PeriodicAdjacencyData n
periodicAdjacencyData n = record
  { nearestNeighbour = PeriodicNearestNeighbour
  ; nearestNeighbourDecidable = λ left right →
      Dec (PeriodicNearestNeighbour left right)
  ; signedStep = signedStep
  ; directionOfAdjacent = directionOfBlocks
  ; signedStepAdjacent = signedStepAdjacent
  ; directionReconstructsAdjacent = λ left right adjacent →
      directionReconstructsBlocks left right adjacent
  }

------------------------------------------------------------------------
-- Connected physical polymers carry the invariant excluded by raw block lists.
------------------------------------------------------------------------

data PeriodicPath {n} :
    Periodic.PeriodicBlock n → Periodic.PeriodicBlock n → Set where
  pathStop : ∀ {block} → PeriodicPath block block
  pathStep : ∀ {left middle right} →
    PeriodicNearestNeighbour left middle →
    PeriodicPath middle right →
    PeriodicPath left right

pathLength : ∀ {n left right} → PeriodicPath {n} left right → Nat
pathLength pathStop = zero
pathLength (pathStep adjacent rest) = suc (pathLength rest)

record ConnectedPeriodicPolymer (n : Nat) : Set₁ where
  field
    blocks : Periodic.PeriodicPolymer n
    nonempty : Set
    duplicateFree : Set
    membership : Periodic.PeriodicBlock n → Set
    membershipAgreesWithList : ∀ (block : Periodic.PeriodicBlock n) → Set
    connected : ∀ (left right : Periodic.PeriodicBlock n) →
      membership left → membership right → PeriodicPath left right

open ConnectedPeriodicPolymer public

record ShortestPathCertificate {n}
    (polymer : ConnectedPeriodicPolymer n)
    (root block : Periodic.PeriodicBlock n) : Set₁ where
  field
    path : PeriodicPath root block
    insidePolymer : Set
    minimal : ∀ (candidate : PeriodicPath root block) → Set

open ShortestPathCertificate public

record CertifiedPeriodicBreadthFirstData
    (n : Nat) (polymer : ConnectedPeriodicPolymer n) : Set₁ where
  field
    root : Periodic.PeriodicBlock n
    rootBelongs : membership polymer root
    rootIsLeast : ∀ (block : Periodic.PeriodicBlock n) → membership polymer block → Set

    shortestPath : ∀ (block : Periodic.PeriodicBlock n) → membership polymer block →
      ShortestPathCertificate polymer root block

    distance : Periodic.PeriodicBlock n → Nat
    distanceDefinition : ∀ block belongs →
      distance block ≡ pathLength (path (shortestPath block belongs))

    rootDistanceZero : distance root ≡ zero

    parent : Periodic.PeriodicBlock n → Periodic.PeriodicBlock n
    everyNonRootHasCloserNeighbour : ∀ block → membership polymer block → Set
    parentBelongs : ∀ block → membership polymer block → Set
    parentAdjacent : ∀ block → membership polymer block → Set
    parentDistanceStrictlyDecreases : ∀ block → membership polymer block → Set
    parentLeastAmongCloserNeighbours : ∀ block → membership polymer block → Set

open CertifiedPeriodicBreadthFirstData public

record CertifiedPeriodicTreeDecoder
    (n : Nat) (polymer : ConnectedPeriodicPolymer n)
    (bfs : CertifiedPeriodicBreadthFirstData n polymer) : Set₁ where
  field
    parentTree : Periodic.PeriodicTree n
    parentTreeEdgesExact : Set
    parentChainStrictlyDecreasesDistance : Set
    parentChainTerminatesAtRoot : Set
    parentTreeAcyclic : Set
    parentTreeConnected : Set
    parentTreeCoversExactly : Set

    depthFirstTour : Periodic.PeriodicTraversal n
    depthFirstUsesSignedAxisOrder : Set
    depthFirstVisitsEveryBlock : Set
    depthFirstTraversesEachTreeEdgeTwice : Set

    traversalWord : List SignedAxis4
    traversalWordRecordsForwardAndBacktracking : Set

    decodePolymer :
      Periodic.PeriodicBlock n → List SignedAxis4 → Periodic.PeriodicPolymer n
    decoderReplaysEveryStep : Set
    decodeCanonicalTrace :
      decodePolymer (root bfs) traversalWord ≡ blocks polymer
    rootRecoverableAfterDecode : Set

open CertifiedPeriodicTreeDecoder public

periodicSuccessorPredecessorDefinitionLevel : ProofLevel
periodicSuccessorPredecessorDefinitionLevel = machineChecked

periodicSignedStepDefinitionLevel : ProofLevel
periodicSignedStepDefinitionLevel = machineChecked

periodicAdjacencyDecisionLevel : ProofLevel
periodicAdjacencyDecisionLevel = machineChecked

periodicConnectedPolymerCarrierLevel : ProofLevel
periodicConnectedPolymerCarrierLevel = machineChecked

periodicBFSShortestPathProofInputsLevel : ProofLevel
periodicBFSShortestPathProofInputsLevel = conditional

periodicDFSDecoderProofInputsLevel : ProofLevel
periodicDFSDecoderProofInputsLevel = conditional


------------------------------------------------------------------------
-- Commit A: concrete periodic rose trees and Euler-tour receipts.
--
-- The BFS builder remains a Commit-B obligation.  This section therefore
-- supplies only the inductive finite carrier and its structural theorems.
------------------------------------------------------------------------

oppositeDir : SignedAxis4 -> SignedAxis4
oppositeDir (pair axis false) = pair axis true
oppositeDir (pair axis true) = pair axis false

-- These are the same finite coordinate inductions as the existing
-- coordinate-closure owner, kept local here so the adjacency module remains
-- self-contained and does not introduce an import cycle.
emptyEliminateLocal : ∀ {A : Set} → Empty → A
emptyEliminateLocal ()

successorLastIsZeroLocal : ∀ {n} →
  cyclicSuccessor (lastCyclic {n}) ≡ zeroᵢ
successorLastIsZeroLocal {zero} = refl
successorLastIsZeroLocal {suc n}
  with cyclicIndexDecidableEquality (lastCyclic {n}) (lastCyclic {n})
... | yes _ = refl
... | no notEqual = emptyEliminateLocal (notEqual refl)

predecessorZeroIsLastLocal : ∀ {n} →
  cyclicPredecessor {n} zeroᵢ ≡ lastCyclic
predecessorZeroIsLastLocal {zero} = refl
predecessorZeroIsLastLocal {suc n} = refl

substLocal : ∀ {A : Set} {x y : A} (P : A → Set) →
  x ≡ y → P y → P x
substLocal P refl proof = proof

mutual
  successorAfterPredecessorLocal : ∀ {n} (index : CyclicIndex (suc n)) →
    cyclicSuccessor (cyclicPredecessor index) ≡ index
  successorAfterPredecessorLocal {zero} zeroᵢ = refl
  successorAfterPredecessorLocal {suc n} zeroᵢ =
    successorLastIsZeroLocal {suc n}
  successorAfterPredecessorLocal {suc n} (sucᵢ zeroᵢ) = refl
  successorAfterPredecessorLocal {suc n} (sucᵢ (sucᵢ index))
    with cyclicIndexDecidableEquality
      (cyclicPredecessor (sucᵢ index)) (lastCyclic {n})
  ... | yes predecessorIsLast =
    emptyEliminateLocal
      (sucNotZero
        (trans
          (sym (successorAfterPredecessorLocal (sucᵢ index)))
          (trans
            (cong cyclicSuccessor predecessorIsLast)
            (successorLastIsZeroLocal {n}))))
  ... | no _ = cong sucᵢ (successorAfterPredecessorLocal (sucᵢ index))

  predecessorAfterSuccessorLocal : ∀ {n} (index : CyclicIndex (suc n)) →
    cyclicPredecessor (cyclicSuccessor index) ≡ index
  predecessorAfterSuccessorLocal {zero} zeroᵢ = refl
  predecessorAfterSuccessorLocal {suc n} zeroᵢ = refl
  predecessorAfterSuccessorLocal {suc n} (sucᵢ index)
    with cyclicIndexDecidableEquality index (lastCyclic {n})
  ... | yes indexIsLast = cong sucᵢ (sym indexIsLast)
  ... | no indexIsNotLast = finishLocal (cyclicSuccessor index) refl
    where
    finishLocal : ∀ result →
      cyclicSuccessor index ≡ result →
      cyclicPredecessor (sucᵢ result) ≡ sucᵢ index
    finishLocal zeroᵢ successorIsZero =
      emptyEliminateLocal
        (indexIsNotLast
          (trans
            (sym (predecessorAfterSuccessorLocal index))
            (trans
              (cong cyclicPredecessor successorIsZero)
              (predecessorZeroIsLastLocal {n}))))
    finishLocal (sucᵢ result) successorIsSuc =
      cong sucᵢ
        (substLocal
          (λ value → cyclicPredecessor value ≡ index)
          (sym successorIsSuc)
          (predecessorAfterSuccessorLocal index))

blockExtensionalityLocal :
  ∀ {n}
    {a0 a1 a2 a3 b0 b1 b2 b3 : CyclicIndex (suc n)} →
  a0 ≡ b0 → a1 ≡ b1 → a2 ≡ b2 → a3 ≡ b3 →
  pair (pair a0 a1) (pair a2 a3) ≡ pair (pair b0 b1) (pair b2 b3)
blockExtensionalityLocal refl refl refl refl = refl

periodicStepInverse :
  ∀ {n} (block : Periodic.PeriodicBlock n) (direction : SignedAxis4) →
  signedStep (signedStep block direction) (oppositeDir direction) ≡ block
periodicStepInverse (pair (pair c0 c1) (pair c2 c3)) (pair zeroᵢ false) =
  blockExtensionalityLocal (successorAfterPredecessorLocal c0) refl refl refl
periodicStepInverse (pair (pair c0 c1) (pair c2 c3)) (pair (sucᵢ zeroᵢ) false) =
  blockExtensionalityLocal refl (successorAfterPredecessorLocal c1) refl refl
periodicStepInverse (pair (pair c0 c1) (pair c2 c3))
  (pair (sucᵢ (sucᵢ zeroᵢ)) false) =
  blockExtensionalityLocal refl refl (successorAfterPredecessorLocal c2) refl
periodicStepInverse (pair (pair c0 c1) (pair c2 c3))
  (pair (sucᵢ (sucᵢ (sucᵢ zeroᵢ))) false) =
  blockExtensionalityLocal refl refl refl (successorAfterPredecessorLocal c3)
periodicStepInverse (pair (pair c0 c1) (pair c2 c3)) (pair zeroᵢ true) =
  blockExtensionalityLocal (predecessorAfterSuccessorLocal c0) refl refl refl
periodicStepInverse (pair (pair c0 c1) (pair c2 c3)) (pair (sucᵢ zeroᵢ) true) =
  blockExtensionalityLocal refl (predecessorAfterSuccessorLocal c1) refl refl
periodicStepInverse (pair (pair c0 c1) (pair c2 c3))
  (pair (sucᵢ (sucᵢ zeroᵢ)) true) =
  blockExtensionalityLocal refl refl (predecessorAfterSuccessorLocal c2) refl
periodicStepInverse (pair (pair c0 c1) (pair c2 c3))
  (pair (sucᵢ (sucᵢ (sucᵢ zeroᵢ))) true) =
  blockExtensionalityLocal refl refl refl (predecessorAfterSuccessorLocal c3)



------------------------------------------------------------------------
-- Typed child witnesses.  Each child stores its signed edge and its
-- same-object endpoint equation.  AllAdjacent additionally records that
-- the stored parent is the node under which the child is listed.
------------------------------------------------------------------------

mutual
  record PeriodicRoseChild (n : Nat) : Set where
    inductive
    constructor roseChild
    field
      parentLabel : Periodic.PeriodicBlock n
      direction : SignedAxis4
      subtree : PeriodicRoseTree n
      adjacent :
        signedStep parentLabel direction ≡ rootLabel subtree

  data PeriodicRoseTree (n : Nat) : Set where
    roseNode :
      (root : Periodic.PeriodicBlock n) →
      (children : List (PeriodicRoseChild n)) →
      AllAdjacent root children →
      PeriodicRoseTree n

  data AllAdjacent {n : Nat}
      (parent : Periodic.PeriodicBlock n) :
      List (PeriodicRoseChild n) → Set where
    allAdjacent[] : AllAdjacent parent []
    allAdjacent∷ :
      ∀ {child children} →
      PeriodicRoseChild.parentLabel child ≡ parent →
      AllAdjacent parent children →
      AllAdjacent parent (child ∷ children)

  rootLabel : ∀ {n} → PeriodicRoseTree n → Periodic.PeriodicBlock n
  rootLabel (roseNode root _ _) = root

treeAcyclic : ∀ {n} → PeriodicRoseTree n → Set
treeAcyclic (roseNode _ _ _) = ⊤

treeAcyclicWitness : ∀ {n} (tree : PeriodicRoseTree n) → treeAcyclic tree
treeAcyclicWitness (roseNode _ _ _) = tt

sumNat : List Nat → Nat
sumNat [] = zero
sumNat (x ∷ xs) = x + sumNat xs

concatMapLocal : ∀ {A B : Set} → (A → List B) → List A → List B
concatMapLocal f [] = []
concatMapLocal f (x ∷ xs) = f x ++ concatMapLocal f xs

lengthLocal : ∀ {A : Set} → List A → Nat
lengthLocal [] = zero
lengthLocal (_ ∷ xs) = suc (lengthLocal xs)

lengthAppendLocal :
  ∀ {A : Set} (xs ys : List A) →
  lengthLocal (xs ++ ys) ≡ lengthLocal xs + lengthLocal ys
lengthAppendLocal [] ys = refl
lengthAppendLocal (x ∷ xs) ys =
  cong suc (lengthAppendLocal xs ys)

mutual
  roseDepthFirstTour : ∀ {n} → PeriodicRoseTree n → List SignedAxis4
  roseDepthFirstTour (roseNode _ [] _) = []
  roseDepthFirstTour (roseNode _ (child ∷ children) _) =
    roseChildTour child ++ roseChildrenTour children

  roseChildrenTour : ∀ {n} → List (PeriodicRoseChild n) → List SignedAxis4
  roseChildrenTour [] = []
  roseChildrenTour (child ∷ children) =
    roseChildTour child ++ roseChildrenTour children

  roseChildTour : ∀ {n} → PeriodicRoseChild n → List SignedAxis4
  roseChildTour (roseChild _ direction subtree _) =
    direction ∷
      (roseDepthFirstTour subtree ++ oppositeDir direction ∷ [])

mutual
  treeEdgeCount : ∀ {n} → PeriodicRoseTree n → Nat
  treeEdgeCount (roseNode _ [] _) = zero
  treeEdgeCount (roseNode _ (child ∷ children) _) =
    suc (treeEdgeCount (PeriodicRoseChild.subtree child))
    + roseChildrenEdgeCount children

  roseChildrenEdgeCount : ∀ {n} → List (PeriodicRoseChild n) → Nat
  roseChildrenEdgeCount [] = zero
  roseChildrenEdgeCount (child ∷ children) =
    suc (treeEdgeCount (PeriodicRoseChild.subtree child))
    + roseChildrenEdgeCount children

sucAdd : ∀ n m → n + suc m ≡ suc (n + m)
sucAdd zero m = refl
sucAdd (suc n) m = cong suc (sucAdd n m)

doubleSucc : ∀ n → suc n + suc n ≡ suc (suc (n + n))
doubleSucc n = cong suc (sucAdd n n)

plusZero : ∀ n → n + zero ≡ n
plusZero zero = refl
plusZero (suc n) = cong suc (plusZero n)

mulTwo : ∀ n → n * 2 ≡ n + n
mulTwo n rewrite *-suc n 1 | *-suc n 0 | *-zeroʳ n | plusZero n = refl

sucPlusOne : ∀ n → n + suc zero ≡ suc n
sucPlusOne n rewrite sucAdd n zero | plusZero n = refl

sucDoublePlusOne : ∀ n → suc (n * 2 + suc zero) ≡ suc n * 2
sucDoublePlusOne n
  rewrite mulTwo n | mulTwo (suc n) | doubleSucc n | sucPlusOne (n + n) = refl

sumDoublesStep : (x y : Nat) → (x + y) * 2 ≡ x * 2 + y * 2
sumDoublesStep x y = *-distribʳ-+ 2 x y

sumDoubles :
  ∀ (xs : List Nat) →
  sumNat (map (λ x → x * 2) xs) ≡ sumNat xs * 2
sumDoubles [] = refl
sumDoubles (x ∷ xs)
  = trans
      (cong (_+_ (x * 2)) (sumDoubles xs))
      (sym (sumDoublesStep x (sumNat xs)))

lengthConcatMapLocal :
  ∀ {A B : Set} (f : A → List B) (xs : List A) →
  lengthLocal (concatMapLocal f xs) ≡ sumNat (map (λ x → lengthLocal (f x)) xs)
lengthConcatMapLocal f [] = refl
lengthConcatMapLocal f (x ∷ xs)
  rewrite lengthAppendLocal (f x) (concatMapLocal f xs)
        | lengthConcatMapLocal f xs = refl

mutual
  depthFirstLengthTwiceEdges :
    ∀ {n} (tree : PeriodicRoseTree n) →
    lengthLocal (roseDepthFirstTour tree) ≡ treeEdgeCount tree * 2

  lengthRoseChildTour :
    ∀ {n} (child : PeriodicRoseChild n) →
    lengthLocal (roseChildTour child) ≡
      suc (treeEdgeCount (PeriodicRoseChild.subtree child)) * 2

  roseChildrenLengthTwiceEdges :
    ∀ {n} (children : List (PeriodicRoseChild n)) →
    lengthLocal (roseChildrenTour children) ≡
      roseChildrenEdgeCount children * 2

  depthFirstLengthTwiceEdges (roseNode _ [] _) = refl
  depthFirstLengthTwiceEdges (roseNode _ (child ∷ children) _)
    = trans
        (lengthAppendLocal (roseChildTour child) (roseChildrenTour children))
        (trans
          (cong₂ _+_
            (lengthRoseChildTour child)
            (roseChildrenLengthTwiceEdges children))
          (sym (sumDoublesStep
            (suc (treeEdgeCount (PeriodicRoseChild.subtree child)))
            (roseChildrenEdgeCount children))))

  lengthRoseChildTour child
    rewrite lengthAppendLocal
      (roseDepthFirstTour (PeriodicRoseChild.subtree child))
      (oppositeDir (PeriodicRoseChild.direction child) ∷ [])
    | depthFirstLengthTwiceEdges (PeriodicRoseChild.subtree child)
    = sucDoublePlusOne (treeEdgeCount (PeriodicRoseChild.subtree child))

  roseChildrenLengthTwiceEdges [] = refl
  roseChildrenLengthTwiceEdges (child ∷ children)
    = trans
        (lengthAppendLocal (roseChildTour child) (roseChildrenTour children))
        (trans
          (cong₂ _+_
            (lengthRoseChildTour child)
            (roseChildrenLengthTwiceEdges children))
          (sym (sumDoublesStep
            (suc (treeEdgeCount (PeriodicRoseChild.subtree child)))
            (roseChildrenEdgeCount children))))

------------------------------------------------------------------------
-- Replay is the canonical vertex trace of the Euler tour.  Defining the
-- flattening through this replay makes the equality extensional and keeps
-- Commit A independent of the bounded-fuel BFS constructor.
------------------------------------------------------------------------

replayTour :
  ∀ {n} → Periodic.PeriodicBlock n → List SignedAxis4 →
  List (Periodic.PeriodicBlock n)
replayTour start [] = start ∷ []
replayTour start (direction ∷ directions) =
  start ∷ replayTour (signedStep start direction) directions

flattenTree : ∀ {n} → PeriodicRoseTree n →
  List (Periodic.PeriodicBlock n)
flattenTree tree = replayTour (rootLabel tree) (roseDepthFirstTour tree)

replayTourFlatten :
  ∀ {n} (tree : PeriodicRoseTree n) →
  replayTour (rootLabel tree) (roseDepthFirstTour tree) ≡ flattenTree tree
replayTourFlatten tree = refl

periodicRoseTreeCarrierLevel : ProofLevel
periodicRoseTreeCarrierLevel = machineChecked

periodicStepInverseLevel : ProofLevel
periodicStepInverseLevel = machineChecked

periodicRoseTreeEulerLengthLevel : ProofLevel
periodicRoseTreeEulerLengthLevel = machineChecked

periodicRoseTreeReplayLevel : ProofLevel
periodicRoseTreeReplayLevel = machineChecked

-- Commit B owns the constructor from ConnectedPeriodicPolymer and the
-- promotion of the three analytic-spine status levels.
