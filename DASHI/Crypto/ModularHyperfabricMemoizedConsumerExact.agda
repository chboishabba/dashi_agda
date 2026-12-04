module DASHI.Crypto.ModularHyperfabricMemoizedConsumerExact where

-- Same graph and incidence semantics; no expanded tree on the evaluator path.
-- Donor: PNotEqualsNPRestrictionQuotientMemoizedDPExact, blob
-- 91a02fcb3d6212606a3a4af69505ffb2ae3aed9c (materialized Fin table).
-- RH consumer sufficiency and Paper 9 signed ledger are inherited.
-- Classical DAG dynamic programming; DASHI application weld, not priority
-- on memoization or a cryptanalytic recovery algorithm.
open import DASHI.Core.Prelude
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
import Data.Vec.Base as V
open import Data.List using (_++_; map)
import DASHI.Crypto.ModularHyperfabricSharedReplayExact as S
import DASHI.Crypto.ModularHyperfabricBranchingDAGExact as G
import DASHI.Crypto.ModularWrapHyperfabricExact as W
import DASHI.Crypto.ModularSignedBlockResidualExact as Block
import DASHI.Crypto.FiniteMLWEVectorLabExact as Lab
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R
import DASHI.Core.FiniteProjectedKernelDiscrepancyExact as Gap
import DASHI.Reasoning.TypedHyperfabricCore as HF

module Fold (A : Set) (atom : Lab.Z5 → A) (merge : A → A → A) where

  treeFold : W.Tree → A
  treeFold (W.leaf a) = atom a
  treeFold (W.join l r) = merge (treeFold l) (treeFold r)

  cell : ∀ {n} → G.Cell n → V.Vec A n → A
  cell (G.atom a) prev = atom a
  cell (G.fork a b) prev = merge (V.lookup prev a) (V.lookup prev b)

  push : ∀ {n} → G.Cell n → V.Vec A n → V.Vec A (suc n)
  push c prev = cell c prev V.∷ prev

  -- One explicit materialized table, not a recursively evaluated function
  -- of each queried node. The vector lookup itself is not constant time.
  table : ∀ {n} → G.Graph n → V.Vec A n
  table G.empty = V.[]
  table (G.extend g c) = push c (table g)

  read : ∀ {n} → G.Graph n → Fin n → A
  read g i = V.lookup (table g) i

  exact : ∀ {n} (g : G.Graph n) i → read g i ≡ treeFold (G.eval g i)
  exact G.empty ()
  exact (G.extend g (G.atom a)) fzero = refl
  exact (G.extend g (G.fork a b)) fzero =
    cong₂ merge (exact g a) (exact g b)
  exact (G.extend g c) (fsuc i) = exact g i

  -- A checked materialization derivation charges one cell per extension,
  -- and exactly two reference reads at every fork (even if a=b).
  data Build : ∀ {n} (g : G.Graph n) → V.Vec A n → Nat → Nat → Set where
    done : Build G.empty V.[] zero zero
    addAtom : ∀ {n} {g : G.Graph n} {prev : V.Vec A n} {u r} (a : Lab.Z5) →
      Build g prev u r →
      Build (G.extend g (G.atom a)) (push (G.atom a) prev) (suc u) r
    addFork : ∀ {n} {g : G.Graph n} {prev : V.Vec A n} {u r} (a b : Fin n) →
      Build g prev u r →
      Build (G.extend g (G.fork a b)) (push (G.fork a b) prev)
        (suc u) (suc (suc r))

  canonicalBuild : ∀ {n} (g : G.Graph n) → Build g (table g) n (G.referenceCount g)
  canonicalBuild G.empty = done
  canonicalBuild (G.extend g (G.atom a)) = addAtom a (canonicalBuild g)
  canonicalBuild (G.extend g (G.fork a b)) = addFork a b (canonicalBuild g)

  -- The cached readout is sufficient for its declared consumer; exact
  -- occurrence history remains in g and is not claimed recovered from A.
  sufficient : ∀ {n} (g : G.Graph n) →
    R.ConsumerSufficient (read g) (λ i → treeFold (G.eval g i))
  sufficient g i j eq =
    trans (sym (exact g i)) (trans eq (exact g j))

  oldEntry : ∀ {n} (g : G.Graph n) c i →
    read (G.extend g c) (fsuc i) ≡ read g i
  oldEntry g c i = refl

record Summary : Set where
  constructor summary
  field
    residue : Lab.Z5
    mass debit credit leaves nodes energy : Nat
open Summary public

magnitude : Lab.Z5 → Nat
magnitude a = Gap.natAbsDiff (Block.code a) 2

atomSummary : Lab.Z5 → Summary
atomSummary a = summary a (Block.code a) 0 0 1 1
  (magnitude a * magnitude a)

mergeSummary : Summary → Summary → Summary
mergeSummary l r =
  let w = W.localLedger (residue l) (residue r) in
  summary (Lab.add5 (residue l) (residue r))
    (mass l + mass r)
    (W.JoinLedger.debit w + (debit l + debit r))
    (W.JoinLedger.credit w + (credit l + credit r))
    (leaves l + leaves r)
    (suc (nodes l + nodes r))
    (energy l + energy r)

module M = Fold Summary atomSummary mergeSummary

treeRoot : ∀ t → residue (M.treeFold t) ≡ W.root t
treeRoot (W.leaf a) = refl
treeRoot (W.join l r) = cong₂ Lab.add5 (treeRoot l) (treeRoot r)

treeLedger : ∀ t →
  mass (M.treeFold t) + debit (M.treeFold t) ≡
  Block.code (residue (M.treeFold t)) + credit (M.treeFold t)
treeLedger (W.leaf a) = refl
treeLedger (W.join l r) =
  let x = M.treeFold l
      y = M.treeFold r
      w = W.localLedger (residue x) (residue y)
  in W.combineBalance (mass x) (mass y) (debit x) (debit y)
    (credit x) (credit y) (Block.code (residue x)) (Block.code (residue y))
    (Block.code (Lab.add5 (residue x) (residue y)))
    (W.JoinLedger.debit w) (W.JoinLedger.credit w)
    (treeLedger l) (treeLedger r) (W.JoinLedger.balance w)

-- Path-independent additive trace readout, but counted at EVERY occurrence.
-- It does not identify or remove the distinct left and right incidences.
edgeWeight : (Lab.Z5 → Nat) → (Lab.Z5 → Lab.Z5 → Nat) → W.Edge → Nat
edgeWeight a j (W.leafEdge p x) = a x
edgeWeight a j (W.joinEdge p x y) = j x y

traceFold : (Lab.Z5 → Nat) → (Lab.Z5 → Lab.Z5 → Nat) → W.Tree → Nat
traceFold a j (W.leaf x) = a x
traceFold a j (W.join l r) =
  j (W.root l) (W.root r) + (traceFold a j l + traceFold a j r)

traceFoldExact : ∀ a j p t →
  W.sumEdges (edgeWeight a j) (W.edges p t) ≡ traceFold a j t
traceFoldExact a j p (W.leaf x) = +-identityʳ (a x)
traceFoldExact a j p (W.join l r)
  rewrite W.sumAppend (edgeWeight a j) (W.edges (W.left ∷ p) l)
      (W.edges (W.right ∷ p) r)
        | traceFoldExact a j (W.left ∷ p) l
        | traceFoldExact a j (W.right ∷ p) r = refl

zeroWeight : Lab.Z5 → Nat
zeroWeight _ = 0

debitWeight creditWeight : Lab.Z5 → Lab.Z5 → Nat
debitWeight a b = W.JoinLedger.debit (W.localLedger a b)
creditWeight a b = W.JoinLedger.credit (W.localLedger a b)

treeDebit : ∀ t → debit (M.treeFold t) ≡ traceFold zeroWeight debitWeight t
treeDebit (W.leaf a) = refl
treeDebit (W.join l r)
  rewrite treeRoot l | treeRoot r | treeDebit l | treeDebit r = refl

treeCredit : ∀ t → credit (M.treeFold t) ≡ traceFold zeroWeight creditWeight t
treeCredit (W.leaf a) = refl
treeCredit (W.join l r)
  rewrite treeRoot l | treeRoot r | treeCredit l | treeCredit r = refl

treeMass : ∀ t → mass (M.treeFold t) ≡ traceFold Block.code (λ _ _ → 0) t
treeMass (W.leaf a) = refl
treeMass (W.join l r) rewrite treeMass l | treeMass r = refl

memoRoot : ∀ {n} (g : G.Graph n) i → residue (M.read g i) ≡ G.root g i
memoRoot g i = trans (cong residue (M.exact g i)) (treeRoot (G.eval g i))

memoLedger : ∀ {n} (g : G.Graph n) i →
  mass (M.read g i) + debit (M.read g i) ≡
  Block.code (residue (M.read g i)) + credit (M.read g i)
memoLedger g i rewrite M.exact g i = treeLedger (G.eval g i)

memoMassTrace : ∀ {n} (g : G.Graph n) i →
  mass (M.read g i) ≡ W.sumEdges (edgeWeight Block.code (λ _ _ → 0))
    (HF.visitedEdges (G.trace g i))
memoMassTrace g i =
  trans (cong mass (M.exact g i)) (trans (treeMass (G.eval g i))
    (sym (traceFoldExact Block.code (λ _ _ → 0) [] (G.eval g i))))

memoDebitTrace : ∀ {n} (g : G.Graph n) i →
  debit (M.read g i) ≡ W.sumEdges (edgeWeight zeroWeight debitWeight)
    (HF.visitedEdges (G.trace g i))
memoDebitTrace g i =
  trans (cong debit (M.exact g i)) (trans (treeDebit (G.eval g i))
    (sym (traceFoldExact zeroWeight debitWeight [] (G.eval g i))))

memoCreditTrace : ∀ {n} (g : G.Graph n) i →
  credit (M.read g i) ≡ W.sumEdges (edgeWeight zeroWeight creditWeight)
    (HF.visitedEdges (G.trace g i))
memoCreditTrace g i =
  trans (cong credit (M.exact g i)) (trans (treeCredit (G.eval g i))
    (sym (traceFoldExact zeroWeight creditWeight [] (G.eval g i))))

-- Coarse summary deliberately loses ordered provenance. The previous
-- reversed branches have equal summaries but distinct ordered leaves.
sameSummary : M.read G.diamond G.leftRoot ≡ M.read G.diamond G.rightRoot
sameSummary = refl

summaryCollision : R.ConsumerRelevantCollision (M.read G.diamond)
  (λ i → W.leaves (G.eval G.diamond i))
summaryCollision = R.consumer-relevant-collision G.leftRoot G.rightRoot
  sameSummary G.differentLeaves

summaryCannotErasePath :
  R.ConsumerSufficient (M.read G.diamond) (λ i → W.leaves (G.eval G.diamond i)) → ⊥
summaryCannotErasePath = R.coarseCollisionBlocksSufficiency summaryCollision

-- A shared child contributes twice; no set-style deduplication of incidence.
sharedExact : M.read G.shared fzero ≡ summary Lab.z4 8 0 7 2 3 8
sharedExact = refl

-- Direct occurrence-count and squared-norm correspondence on the same tree.
leafCount : W.Tree → Nat
leafCount (W.leaf a) = 1
leafCount (W.join l r) = leafCount l + leafCount r

squaredNorm : W.Tree → Nat
squaredNorm (W.leaf a) = magnitude a * magnitude a
squaredNorm (W.join l r) = squaredNorm l + squaredNorm r

treeCounts : ∀ t → (leaves (M.treeFold t) ≡ leafCount t) ×
  (nodes (M.treeFold t) ≡ S.nodes t)
treeCounts (W.leaf a) = refl , refl
treeCounts (W.join l r) with treeCounts l | treeCounts r
... | ll , nl | lr , nr =
  cong₂ _+_ ll lr , cong suc (cong₂ _+_ nl nr)

treeEnergy : ∀ t → energy (M.treeFold t) ≡ squaredNorm t
treeEnergy (W.leaf a) = refl
treeEnergy (W.join l r) = cong₂ _+_ (treeEnergy l) (treeEnergy r)

memoEnergy : ∀ {n} (g : G.Graph n) i →
  energy (M.read g i) ≡ squaredNorm (G.eval g i)
memoEnergy g i = trans (cong energy (M.exact g i)) (treeEnergy (G.eval g i))

memoCounts : ∀ {n} (g : G.Graph n) i →
  (leaves (M.read g i) ≡ leafCount (G.eval g i)) ×
  (nodes (M.read g i) ≡ S.nodes (G.eval g i))
memoCounts g i with treeCounts (G.eval g i)
... | l , n = trans (cong leaves (M.exact g i)) l ,
  trans (cong nodes (M.exact g i)) n

-- Decode a single scoped occurrence. The join operands come from the
-- materialized summary of its earlier graph prefix, not expanded subtrees.
-- For a full physical trace exporter the materialized table must be retained
-- and passed to lookups; this logical readout is not a runtime cost proof.
readOccurrence : ∀ {n} → G.Graph n → G.Occurrence n → W.Edge
readOccurrence G.empty (p , ())
readOccurrence (G.extend g (G.atom a)) (p , fzero) = W.leafEdge p a
readOccurrence (G.extend g (G.fork a b)) (p , fzero) =
  W.joinEdge p (residue (M.read g a)) (residue (M.read g b))
readOccurrence (G.extend g c) (p , fsuc i) = readOccurrence g (p , i)

mapRaised : ∀ {n} (g : G.Graph n) (c : G.Cell n)
  (xs : List (G.Occurrence n)) →
  map (readOccurrence (G.extend g c)) (map G.raise xs) ≡
  map (readOccurrence g) xs
mapRaised g c [] = refl
mapRaised g c ((p , i) ∷ xs) =
  cong (readOccurrence g (p , i) ∷_) (mapRaised g c xs)

mapAppend : ∀ {A B : Set} (f : A → B) xs ys →
  map f (xs ++ ys) ≡ map f xs ++ map f ys
mapAppend f [] ys = refl
mapAppend f (x ∷ xs) ys = cong (f x ∷_) (mapAppend f xs ys)

occurrenceEdgeExact : ∀ {n} (g : G.Graph n) p i →
  map (readOccurrence g) (G.occurrences g p i) ≡ W.edges p (G.eval g i)
occurrenceEdgeExact G.empty p ()
occurrenceEdgeExact (G.extend g (G.atom a)) p fzero = refl
occurrenceEdgeExact (G.extend g (G.fork a b)) p fzero
  rewrite memoRoot g a | memoRoot g b
        | mapAppend (readOccurrence (G.extend g (G.fork a b)))
            (map G.raise (G.occurrences g (W.left ∷ p) a))
            (map G.raise (G.occurrences g (W.right ∷ p) b))
        | mapRaised g (G.fork a b) (G.occurrences g (W.left ∷ p) a)
        | mapRaised g (G.fork a b) (G.occurrences g (W.right ∷ p) b)
        | occurrenceEdgeExact g (W.left ∷ p) a
        | occurrenceEdgeExact g (W.right ∷ p) b = refl
occurrenceEdgeExact (G.extend g c) p (fsuc i) =
  trans (mapRaised g c (G.occurrences g p i)) (occurrenceEdgeExact g p i)

occurrenceTraceExact : ∀ {n} (g : G.Graph n) i →
  map (readOccurrence g) (G.occurrences g [] i) ≡
  HF.visitedEdges (G.trace g i)
occurrenceTraceExact g i = occurrenceEdgeExact g [] i
