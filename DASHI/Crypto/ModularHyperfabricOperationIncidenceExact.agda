module DASHI.Crypto.ModularHyperfabricOperationIncidenceExact where

-- Operation labels refine the existing graph; they are not a second graph.
-- Classical expression-DAG evaluation, not a claim of priority or search.
-- Source owners: G (scope/incidence/occurrence), M (materialized fold),
-- C (coordinate roots and finite negacyclic product), HF (typed hyperfabric).
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
import Data.Vec.Base as V
import DASHI.Algebra.Trit as T
import DASHI.Crypto.ModularHyperfabricBranchingDAGExact as G
import DASHI.Crypto.ModularHyperfabricCoordinateArithmeticExact as C
import DASHI.Crypto.ModularHyperfabricMemoizedConsumerExact as M
import DASHI.Crypto.FiniteMLWEVectorLabExact as Lab
import DASHI.Reasoning.TypedHyperfabricCore as HF

data Operation : Set where
  plus times reflectedTimes : Operation

data Labels : ∀ {n} → G.Graph n → Set where
  emptyTags : Labels G.empty
  atomTag : ∀ {n} {g : G.Graph n} {a} → Labels g →
    Labels (G.extend g (G.atom a))
  forkTag : ∀ {n} {g : G.Graph n} {a b} → Labels g → Operation →
    Labels (G.extend g (G.fork a b))

tagAt : ∀ {n} {g : G.Graph n} → Labels g → G.Link g → Operation
tagAt (atomTag ts) (G.older e) = tagAt ts e
tagAt (forkTag ts op) (G.newest a b) = op
tagAt (forkTag ts op) (G.older e) = tagAt ts e

allAdd : ∀ {n} (g : G.Graph n) → Labels g
allAdd G.empty = emptyTags
allAdd (G.extend g (G.atom a)) = atomTag (allAdd g)
allAdd (G.extend g (G.fork a b)) = forkTag (allAdd g) plus

module Eval (A : Set) (atom : Lab.Z5 → A)
  (combine : Operation → A → A → A) where

  table : ∀ {n} {g : G.Graph n} → Labels g → V.Vec A n
  table emptyTags = V.[]
  table (atomTag {a = a} ts) = atom a V.∷ table ts
  table (forkTag {a = a} {b = b} ts op) =
    let old = table ts in
    combine op (V.lookup old a) (V.lookup old b) V.∷ old

  read : ∀ {n} {g : G.Graph n} → Labels g → Fin n → A
  read ts i = V.lookup (table ts) i

  -- Independent occurrence-recursive semantics, not used by table.
  reference : ∀ {n} {g : G.Graph n} → Labels g → Fin n → A
  reference emptyTags ()
  reference (atomTag {a = a} ts) fzero = atom a
  reference (atomTag ts) (fsuc i) = reference ts i
  reference (forkTag {a = a} {b = b} ts op) fzero =
    combine op (reference ts a) (reference ts b)
  reference (forkTag ts op) (fsuc i) = reference ts i

  exact : ∀ {n} {g : G.Graph n} (ts : Labels g) i →
    read ts i ≡ reference ts i
  exact emptyTags ()
  exact (atomTag ts) fzero = refl
  exact (atomTag ts) (fsuc i) = exact ts i
  exact (forkTag {a = a} {b = b} ts op) fzero =
    cong₂ (combine op) (exact ts a) (exact ts b)
  exact (forkTag ts op) (fsuc i) = exact ts i

  linkExact : ∀ {n} {g : G.Graph n} (ts : Labels g) (e : G.Link g) →
    read ts (G.parent e) ≡ combine (tagAt ts e)
      (read ts (G.childL e)) (read ts (G.childR e))
  linkExact (atomTag ts) (G.older e) = linkExact ts e
  linkExact (forkTag ts op) (G.newest a b) = refl
  linkExact (forkTag ts op) (G.older e) = linkExact ts e

  -- Actual edge operands and output, on the same scoped link.
  record EdgeReceipt {n : Nat} {g : G.Graph n} (ts : Labels g)
    (e : G.Link g) : Set where
    field
      operation : Operation
      lhs rhs output : A
      operationExact : operation ≡ tagAt ts e
      leftExact : lhs ≡ read ts (G.childL e)
      rightExact : rhs ≡ read ts (G.childR e)
      outputExact : output ≡ read ts (G.parent e)
      equation : output ≡ combine operation lhs rhs

  receipt : ∀ {n} {g : G.Graph n} (ts : Labels g) (e : G.Link g) →
    EdgeReceipt ts e
  receipt ts e = record
    { operation = tagAt ts e
    ; lhs = read ts (G.childL e)
    ; rhs = read ts (G.childR e)
    ; output = read ts (G.parent e)
    ; operationExact = refl ; leftExact = refl ; rightExact = refl
    ; outputExact = refl ; equation = linkExact ts e }

  restrict : ∀ {n} {g : G.Graph n} (ts : Labels g) {v e} →
    G.Incidence {g = g} v e → A → A
  restrict ts (G.leftTouch e) x =
    combine (tagAt ts e) x (read ts (G.childR e))
  restrict ts (G.rightTouch e) x =
    combine (tagAt ts e) (read ts (G.childL e)) x
  restrict ts (G.parentTouch e) x = x

  fabric : ∀ {n} {g : G.Graph n} → Labels g → HF.TypedHyperfabric (Fin n) (G.Link g)
  fabric {g = g} ts = record
    { vertexStalk = λ _ → A
    ; edgeStalk = λ _ → A
    ; incidence = G.Incidence {g = g}
    ; restrict = restrict ts
    ; edgeProvenance = λ _ → "scoped operation incidence" ∷ []
    ; edgeSalience = λ _ → 1
    ; fabricLabel = "operation-labelled shared hyperfabric" }

  section : ∀ {n} {g : G.Graph n} (ts : Labels g) → HF.GlobalSection (fabric ts)
  section {g = g} ts = record
    { vertexValue = read ts
    ; edgeValue = λ e → read ts (G.parent e)
    ; compatible = glue
    ; sectionReceipt = "operation, operands and output commute on actual link" }
    where
    glue : ∀ {v e} (i : G.Incidence {g = g} v e) →
      restrict ts i (read ts v) ≡ read ts (G.parent e)
    glue (G.leftTouch e) = sym (linkExact ts e)
    glue (G.rightTouch e) = sym (linkExact ts e)
    glue (G.parentTouch e) = refl

  -- Arbitrary finite or indexed multi-root consumer readout.
  readRoots : ∀ {n} {g : G.Graph n} {I : Set} →
    Labels g → (I → Fin n) → I → A
  readRoots ts roots i = read ts (roots i)

  rootsExact : ∀ {n} {g : G.Graph n} {I : Set}
    (ts : Labels g) (roots : I → Fin n) i →
    readRoots ts roots i ≡ reference ts (roots i)
  rootsExact ts roots i = exact ts (roots i)

combine5 : Operation → Lab.Z5 → Lab.Z5 → Lab.Z5
combine5 plus = Lab.add5
combine5 times = C.mul5
combine5 reflectedTimes = λ a b → Lab.neg5 (C.mul5 a b)

module Z5 = Eval Lab.Z5 (λ a → a) combine5

-- Compatibility with the previous additive owner, for every scoped graph.
addReference : ∀ {n} (g : G.Graph n) i →
  Z5.reference (allAdd g) i ≡ G.root g i
addReference G.empty ()
addReference (G.extend g (G.atom a)) fzero = refl
addReference (G.extend g (G.atom a)) (fsuc i) = addReference g i
addReference (G.extend g (G.fork a b)) fzero =
  cong₂ Lab.add5 (addReference g a) (addReference g b)
addReference (G.extend g (G.fork a b)) (fsuc i) = addReference g i

addReadExact : ∀ {n} (g : G.Graph n) i →
  Z5.read (allAdd g) i ≡ G.root g i
addReadExact g i = trans (Z5.exact (allAdd g) i) (addReference g i)

-- One native trit per fork, in newest-first order. This is a typed label
-- sidecar, not yet the revised flat physical wire schema.
encodeOp : Operation → T.Trit
encodeOp plus = T.zer
encodeOp times = T.pos
encodeOp reflectedTimes = T.neg

decodeOp : T.Trit → Operation
decodeOp T.zer = plus
decodeOp T.pos = times
decodeOp T.neg = reflectedTimes

opExact : ∀ op → decodeOp (encodeOp op) ≡ op
opExact plus = refl
opExact times = refl
opExact reflectedTimes = refl

writeLabels : ∀ {n} {g : G.Graph n} → Labels g → List T.Trit
writeLabels emptyTags = []
writeLabels (atomTag ts) = writeLabels ts
writeLabels (forkTag ts op) = encodeOp op ∷ writeLabels ts

readLabels : ∀ {n} (g : G.Graph n) → List T.Trit → Maybe (Labels g)
readLabels G.empty [] = just emptyTags
readLabels G.empty (_ ∷ _) = nothing
readLabels (G.extend g (G.atom a)) xs with readLabels g xs
... | nothing = nothing
... | just ts = just (atomTag ts)
readLabels (G.extend g (G.fork a b)) [] = nothing
readLabels (G.extend g (G.fork a b)) (x ∷ xs) with readLabels g xs
... | nothing = nothing
... | just ts = just (forkTag ts (decodeOp x))

labelsExact : ∀ {n} {g : G.Graph n} (ts : Labels g) →
  readLabels g (writeLabels ts) ≡ just ts
labelsExact emptyTags = refl
labelsExact (atomTag ts) rewrite labelsExact ts = refl
labelsExact (forkTag ts op) rewrite labelsExact ts | opExact op = refl

-- One graph for BOTH output coordinates, sharing the original operands.
module DegreeTwo (a b c d : Lab.Z5) where
  g0 : G.Graph 0
  g0 = G.empty
  tags0 : Labels g0
  tags0 = emptyTags
  -- a
  g1 : G.Graph 1
  g1 = G.extend g0 (G.atom a)
  tags1 : Labels g1
  tags1 = atomTag tags0
  -- b
  g2 : G.Graph 2
  g2 = G.extend g1 (G.atom b)
  tags2 : Labels g2
  tags2 = atomTag tags1
  -- c
  g3 : G.Graph 3
  g3 = G.extend g2 (G.atom c)
  tags3 : Labels g3
  tags3 = atomTag tags2
  -- d
  g4 : G.Graph 4
  g4 = G.extend g3 (G.atom d)
  tags4 : Labels g4
  tags4 = atomTag tags3
  -- ac
  g5 : G.Graph 5
  g5 = G.extend g4 (G.fork (fsuc (fsuc (fsuc fzero))) (fsuc fzero))
  tags5 : Labels g5
  tags5 = forkTag tags4 times
  -- bd
  g6 : G.Graph 6
  g6 = G.extend g5 (G.fork (fsuc (fsuc (fsuc fzero))) (fsuc fzero))
  tags6 : Labels g6
  tags6 = forkTag tags5 reflectedTimes
  -- ad
  g7 : G.Graph 7
  g7 = G.extend g6 (G.fork (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)))
  tags7 : Labels g7
  tags7 = forkTag tags6 times
  -- bc
  g8 : G.Graph 8
  g8 = G.extend g7 (G.fork (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))))
  tags8 : Labels g8
  tags8 = forkTag tags7 times
  -- constant
  g9 : G.Graph 9
  g9 = G.extend g8 (G.fork (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)))
  tags9 : Labels g9
  tags9 = forkTag tags8 plus
  -- linear
  g10 : G.Graph 10
  g10 = G.extend g9 (G.fork (fsuc (fsuc fzero)) (fsuc fzero))
  tags10 : Labels g10
  tags10 = forkTag tags9 plus
  result : C.Poly2
  result = C.poly (Z5.read tags10 (fsuc fzero)) (Z5.read tags10 fzero)

  referenceExact : result ≡ C.referenceProduct (C.operands (C.poly a b) (C.poly c d))
  referenceExact = refl

  previousGraphExact : result ≡ C.graphProduct (C.operands (C.poly a b) (C.poly c d))
  previousGraphExact = trans referenceExact
    (sym (C.productExact (C.operands (C.poly a b) (C.poly c d))))

-- Same topology and operands, distinct operation and result: the old
-- graph-only wire is not a sufficient consumer key for operation graphs.
plusVsTimes : Z5.read (allAdd G.shared) fzero ≡ Lab.z4
plusVsTimes = refl

reflectedFixture : Labels G.shared
reflectedFixture = forkTag (atomTag emptyTags) reflectedTimes

reflectedResult : Z5.read reflectedFixture fzero ≡ Lab.z1
reflectedResult = refl

differentOperationResult :
  Z5.read (allAdd G.shared) fzero ≡ Z5.read reflectedFixture fzero → ⊥
differentOperationResult ()
