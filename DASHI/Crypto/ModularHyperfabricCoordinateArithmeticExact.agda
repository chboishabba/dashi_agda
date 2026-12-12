module DASHI.Crypto.ModularHyperfabricCoordinateArithmeticExact where

-- The graph is primary. A vector, matrix or polynomial is a typed
-- coordinate-indexed family of roots of the SAME graph.
-- Existing modular scalar, fold and signed ledger owners are reused.
-- Polynomial degree-2 arithmetic here is a finite verification fixture,
-- not a production lattice scheme or a secret discovery algorithm.
open import DASHI.Core.Prelude
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
import DASHI.Crypto.FiniteMLWEVectorLabExact as Lab
import DASHI.Crypto.ModularHyperfabricBranchingDAGExact as G
import DASHI.Crypto.ModularHyperfabricMemoizedConsumerExact as M
import DASHI.Crypto.ModularWrapHyperfabricExact as W
import DASHI.Crypto.ModularSignedBlockResidualExact as Block
import DASHI.Reasoning.TypedHyperfabricCore as HF

module Coordinates {n : Nat} (g : G.Graph n) where
  View : Set → Set
  View I = I → Fin n

  read : ∀ {I : Set} → View I → I → M.Summary
  read roots i = M.M.read g (roots i)

  scalar : ∀ {I : Set} → View I → I → Lab.Z5
  scalar roots i = M.residue (read roots i)

  coordinateExact : ∀ {I : Set} (roots : View I) i →
    scalar roots i ≡ G.root g (roots i)
  coordinateExact roots i = M.memoRoot g (roots i)

  coordinateBalance : ∀ {I : Set} (roots : View I) i →
    M.mass (read roots i) + M.debit (read roots i) ≡
    Block.code (scalar roots i) + M.credit (read roots i)
  coordinateBalance roots i = M.memoLedger g (roots i)

  coordinateTrace : ∀ {I : Set} → View I → I → HF.HyperfabricTrace W.Edge
  coordinateTrace roots i = G.trace g (roots i)

  traceExact : ∀ {I : Set} (roots : View I) i →
    W.readLeaves (HF.visitedEdges (coordinateTrace roots i)) ≡
    W.leaves (G.eval g (roots i))
  traceExact roots i = G.traceReadback g (roots i)

  -- Reindexing does not change storage, computation or provenance.
  reindex : ∀ {I J : Set} → (J → I) → View I → View J
  reindex f roots j = roots (f j)

  reindexExact : ∀ {I J : Set} (f : J → I) (roots : View I) j →
    read (reindex f roots) j ≡ read roots (f j)
  reindexExact f roots j = refl

  VectorView : Nat → Set
  VectorView d = View (Fin d)

  MatrixView : Nat → Nat → Set
  MatrixView r c = View (Fin r × Fin c)

  PolynomialView : Nat → Set
  PolynomialView d = VectorView d

  ModuleView : Nat → Nat → Set
  ModuleView rank degree = MatrixView rank degree

-- Literal scalar multiplication on existing residue carrier. The second
-- input's centered lift need not be materialized to compute its residue.
mul5 : Lab.Z5 → Lab.Z5 → Lab.Z5
mul5 a Lab.z0 = Lab.z0
mul5 a Lab.z1 = a
mul5 a Lab.z2 = Lab.add5 a a
mul5 a Lab.z3 = Lab.neg5 (Lab.add5 a a)
mul5 a Lab.z4 = Lab.neg5 a

-- Algebraic fold with explicitly supplied product terms. Multiplication
-- receipts retain both source operands; a product leaf alone is not a
-- provenance proof. No claim that the additive graph itself has mul edges.
record ProductReceipt : Set where
  constructor product
  field left right : Lab.Z5
open ProductReceipt public

productValue : ProductReceipt → Lab.Z5
productValue p = mul5 (left p) (right p)

data Orientation : Set where
  direct reflected : Orientation

oriented : Orientation → ProductReceipt → Lab.Z5
oriented direct p = productValue p
oriented reflected p = Lab.neg5 (productValue p)

pairGraph : Lab.Z5 → Lab.Z5 → G.Graph 3
pairGraph a b = G.extend (G.extend (G.extend G.empty (G.atom a)) (G.atom b))
  (G.fork (fsuc fzero) fzero)

pairRoot : ∀ a b → M.residue (M.M.read (pairGraph a b) fzero) ≡ Lab.add5 a b
pairRoot a b = M.memoRoot (pairGraph a b) fzero

record Poly2 : Set where
  constructor poly
  field constant linear : Lab.Z5
open Poly2 public

-- x² = -1 is an orientation change, distinct from coefficient wrap.
record PolyProduct : Set where
  constructor operands
  field first second : Poly2
open PolyProduct public

p00 p01 p10 p11 : PolyProduct → ProductReceipt
p00 p = product (constant (first p)) (constant (second p))
p01 p = product (constant (first p)) (linear (second p))
p10 p = product (linear (first p)) (constant (second p))
p11 p = product (linear (first p)) (linear (second p))

constantGraph linearGraph : PolyProduct → G.Graph 3
constantGraph p = pairGraph (oriented direct (p00 p)) (oriented reflected (p11 p))
linearGraph p = pairGraph (oriented direct (p01 p)) (oriented direct (p10 p))

referenceProduct : PolyProduct → Poly2
referenceProduct p = poly
  (Lab.add5 (productValue (p00 p)) (Lab.neg5 (productValue (p11 p))))
  (Lab.add5 (productValue (p01 p)) (productValue (p10 p)))

graphProduct : PolyProduct → Poly2
graphProduct p = poly
  (M.residue (M.M.read (constantGraph p) fzero))
  (M.residue (M.M.read (linearGraph p) fzero))

productExact : ∀ p → graphProduct p ≡ referenceProduct p
productExact p = cong₂ poly
  (pairRoot (oriented direct (p00 p)) (oriented reflected (p11 p)))
  (pairRoot (oriented direct (p01 p)) (oriented direct (p10 p)))

-- Bidi: the supplied product operands are retained, not inferred from the
-- modular result. Product collisions cannot be silently inverted.
receipt : PolyProduct → Poly2 × PolyProduct
receipt p = graphProduct p , p

reopen : Poly2 × PolyProduct → PolyProduct
reopen = proj₂

reopenExact : ∀ p → reopen (receipt p) ≡ p
reopenExact p = refl

x : Poly2
x = poly Lab.z0 Lab.z1

negacyclicFixture : graphProduct (operands x x) ≡ poly Lab.z4 Lab.z0
negacyclicFixture = refl
