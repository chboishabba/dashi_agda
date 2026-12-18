module DASHI.Crypto.ModularHyperfabricBranchingDAGExact where

-- Actual shared spatial DAG with topologically scoped references, not merely
-- a node-count formula. Existing W.Tree is its occurrence-level readout.
-- Reuse canonical typed hyperfabric, RH consumer refinement and native trits.
-- Donor #1548 RecursiveHyperfabricQuotientExact (blob 0b8cd110d5c64cb1c47a7d9c8f20e2d1bc89834c):
-- section + consumer closure != lossless inverse; paid work is separate.
-- HistoryTimeReasoningFibreTransportPathExact retains intermediate occurrences.
open import DASHI.Core.Prelude
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.List using (_++_; map)
import DASHI.Crypto.ModularWrapHyperfabricExact as W
import DASHI.Crypto.ModularHyperfabricSharedReplayExact as S
import DASHI.Crypto.FiniteMLWEVectorLabExact as Lab
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Reasoning.TypedHyperfabricCore as HF
import DASHI.ComputerScience.HyperfabricBalancedCounterExact as B
import DASHI.Algebra.Trit as Trit

-- A reference can only address an earlier node; cycles are unconstructible.
-- Fin zero denotes the newest node. Sharing is explicit, including a=a.
data Cell (n : Nat) : Set where
  atom : Lab.Z5 → Cell n
  fork : Fin n → Fin n → Cell n

data Graph : Nat → Set where
  empty : Graph zero
  extend : ∀ {n} → Graph n → Cell n → Graph (suc n)

eval : ∀ {n} → Graph n → Fin n → W.Tree
eval empty ()
eval (extend g (atom a)) fzero = W.leaf a
eval (extend g (fork a b)) fzero = W.join (eval g a) (eval g b)
eval (extend g c) (fsuc i) = eval g i

root : ∀ {n} → Graph n → Fin n → Lab.Z5
root g i = W.root (eval g i)

-- The indexed hyperedge is a join in the literal shared table, not a second
-- unscoped trace. Old links are transported to the extended graph.
data Link : ∀ {n} → Graph n → Set where
  newest : ∀ {n} {g : Graph n} (a b : Fin n) → Link (extend g (fork a b))
  older : ∀ {n} {g : Graph n} {c : Cell n} → Link g → Link (extend g c)

parent : ∀ {n} {g : Graph n} → Link g → Fin n
parent (newest a b) = fzero
parent (older e) = fsuc (parent e)

childL childR : ∀ {n} {g : Graph n} → Link g → Fin n
childL (newest a b) = fsuc a
childL (older e) = fsuc (childL e)
childR (newest a b) = fsuc b
childR (older e) = fsuc (childR e)

linkTree : ∀ {n} {g : Graph n} (e : Link g) →
  eval g (parent e) ≡ W.join (eval g (childL e)) (eval g (childR e))
linkTree (newest a b) = refl
linkTree (older e) = linkTree e

linkRoot : ∀ {n} {g : Graph n} (e : Link g) →
  root g (parent e) ≡ Lab.add5 (root g (childL e)) (root g (childR e))
linkRoot e = cong W.root (linkTree e)

linkCarry : ∀ {n} {g : Graph n} → Link g → Trit.Trit
linkCarry {g = g} e = S.wrapTrit (root g (childL e)) (root g (childR e))

data Incidence {n : Nat} {g : Graph n} : Fin n → Link g → Set where
  leftTouch : (e : Link g) → Incidence (childL e) e
  rightTouch : (e : Link g) → Incidence (childR e) e
  parentTouch : (e : Link g) → Incidence (parent e) e

transport : ∀ {n} {g : Graph n} {v e} → Incidence {g = g} v e → Lab.Z5 → Lab.Z5
transport {g = g} (leftTouch e) x = Lab.add5 x (root g (childR e))
transport {g = g} (rightTouch e) x = Lab.add5 (root g (childL e)) x
transport (parentTouch e) x = x

fabric : ∀ {n} (g : Graph n) → HF.TypedHyperfabric (Fin n) (Link g)
fabric g = record
  { vertexStalk = λ _ → Lab.Z5
  ; edgeStalk = λ _ → Lab.Z5
  ; incidence = Incidence
  ; restrict = transport
  ; edgeProvenance = λ _ → "topological shared table / distinct join incidences" ∷ []
  ; edgeSalience = λ _ → 1
  ; fabricLabel = "shared modular hyperfabric DAG"
  }

section : ∀ {n} (g : Graph n) → HF.GlobalSection (fabric g)
section g = record
  { vertexValue = root g
  ; edgeValue = λ e → root g (parent e)
  ; compatible = glue
  ; sectionReceipt = "actual shared references commute at each signed join"
  }
  where
  glue : ∀ {v e} (i : Incidence {g = g} v e) →
    transport i (root g v) ≡ root g (parent e)
  glue (leftTouch e) = sym (linkRoot e)
  glue (rightTouch e) = sym (linkRoot e)
  glue (parentTouch e) = refl

-- A shared node may occur at many distinct root-relative paths. Emit
-- addresses AND scoped references; never use node identity as path identity.
Occurrence : Nat → Set
Occurrence n = W.Path × Fin n

raise : ∀ {n} → Occurrence n → Occurrence (suc n)
raise (p , i) = p , fsuc i

occurrences : ∀ {n} → Graph n → W.Path → Fin n → List (Occurrence n)
occurrences empty p ()
occurrences (extend g (atom a)) p fzero = (p , fzero) ∷ []
occurrences (extend g (fork a b)) p fzero =
  (p , fzero) ∷
  (map raise (occurrences g (W.left ∷ p) a) ++
   map raise (occurrences g (W.right ∷ p) b))
occurrences (extend g c) p (fsuc i) = map raise (occurrences g p i)

nodeCount : ∀ {n} → Graph n → Nat
nodeCount {n} g = n

referenceCount : ∀ {n} → Graph n → Nat
referenceCount empty = zero
referenceCount (extend g (atom a)) = referenceCount g
referenceCount (extend g (fork a b)) = suc (suc (referenceCount g))

-- Charge reference digit payloads using the existing canonical ternary
-- counter. Tags, framing, lookup and transport work are separately required.
refDigits : ∀ {n} → Fin n → Nat
refDigits i = S.clockDigits (B.encode (toℕ i))

refPayload : ∀ {n} → Graph n → Nat
refPayload empty = zero
refPayload (extend g (atom a)) = refPayload g
refPayload (extend g (fork a b)) = refPayload g + refDigits a + refDigits b

trace : ∀ {n} → Graph n → Fin n → HF.HyperfabricTrace W.Edge
trace g i = W.trace (eval g i)

traceReadback : ∀ {n} (g : Graph n) i →
  W.readLeaves (HF.visitedEdges (trace g i)) ≡ W.leaves (eval g i)
traceReadback g i = W.readback [] (eval g i)

-- Branching checkpoint: append at any earlier root, preserving all old
-- scoped vertices. The exact branch is two new cells; no old tree copied.
branch : ∀ {n} → Graph n → Fin n → Lab.Z5 → Graph (suc (suc n))
branch g i a = extend (extend g (atom a)) (fork (fsuc i) fzero)

branchExact : ∀ {n} (g : Graph n) i a →
  eval (branch g i a) fzero ≡ W.join (eval g i) (W.leaf a)
branchExact g i a = refl

branchPreserves : ∀ {n} (g : Graph n) i a j →
  eval (branch g i a) (fsuc (fsuc j)) ≡ eval g j
branchPreserves g i a j = refl

branchNodes : ∀ {n} (g : Graph n) i a →
  nodeCount (branch g i a) ≡ suc (suc (nodeCount g))
branchNodes g i a = refl

-- Deduplication is consumer-scoped. This instantiates the existing least
-- observer interface; it does NOT identify arbitrary underlying histories.
sameKeyPreserves : ∀ {n} {Key Outcome : Set} (g : Graph n)
  (key : Fin n → Key) (consumer : Fin n → Outcome) →
  D.ConsumerSufficient key consumer → ∀ i j → key i ≡ key j →
  consumer i ≡ consumer j
sameKeyPreserves g key consumer sufficient i j eq = sufficient i j eq

-- A literal shared-child witness: a single leaf used at two incidences.
oneLeaf : Graph 1
oneLeaf = extend empty (atom Lab.z2)

shared : Graph 2
shared = extend oneLeaf (fork fzero fzero)

sharedLink : Link shared
sharedLink = newest fzero fzero

sameChild : childL sharedLink ≡ childR sharedLink
sameChild = refl

sharedOccurrences : occurrences shared [] fzero ≡
  ([] , fzero) ∷
  ((W.left ∷ []) , fsuc fzero) ∷
  ((W.right ∷ []) , fsuc fzero) ∷ []
sharedOccurrences = refl

sharedLeafMultiplicity : W.leaves (eval shared fzero) ≡ Lab.z2 ∷ Lab.z2 ∷ []
sharedLeafMultiplicity = refl

sharedStorage : nodeCount shared ≡ 2
sharedStorage = refl

sharedExpansion : S.nodes (eval shared fzero) ≡ 3
sharedExpansion = refl

-- Two branch roots have identical modular residue but distinct occurrence
-- traces. They may share a residue cache, never a provenance cache key.
base : Graph 2
base = extend (extend empty (atom Lab.z2)) (atom Lab.z3)

diamond : Graph 4
diamond = extend (extend base (fork (fsuc fzero) fzero))
  (fork (fsuc fzero) (fsuc (fsuc fzero)))

leftRoot rightRoot : Fin 4
leftRoot = fsuc fzero
rightRoot = fzero

sameEndpoint : root diamond leftRoot ≡ root diamond rightRoot
sameEndpoint = refl

differentLeaves :
  W.leaves (eval diamond leftRoot) ≡ W.leaves (eval diamond rightRoot) → ⊥
differentLeaves ()

diamondCollision : R.ConsumerRelevantCollision (root diamond)
  (λ i → W.leaves (eval diamond i))
diamondCollision =
  R.consumer-relevant-collision leftRoot rightRoot sameEndpoint differentLeaves

rootCannotDeduplicateLeaves :
  R.ConsumerSufficient (root diamond) (λ i → W.leaves (eval diamond i)) → ⊥
rootCannotDeduplicateLeaves = R.coarseCollisionBlocksSufficiency diamondCollision
