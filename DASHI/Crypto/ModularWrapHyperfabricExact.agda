module DASHI.Crypto.ModularWrapHyperfabricExact where

-- Canonical hyperfabric is the carrier; modular mass is only a readout.
-- Reuse TypedHyperfabricCore and the indexed-edge/trace pattern in
-- TextileFibreHyperfabricExact. Reuse the literal Lab.Z5 and Block.Wrap.
-- The signed balance is Paper 9's residual method, not a new field model.
open import DASHI.Core.Prelude
open import Data.List using (_++_)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:=_)
import DASHI.Crypto.FiniteMLWEVectorLabExact as Lab
import DASHI.Crypto.ModularSignedBlockResidualExact as Block
import DASHI.Reasoning.TypedHyperfabricCore as Hyper
import DASHI.Core.FibreRestrictionCore as Fibre
import DASHI.Core.ProvenanceBearingQuotient as PBQ

-- Paths are root-relative, with newest branch prepended.
data Side : Set where
  left right : Side

Path : Set
Path = List Side

data Tree : Set where
  leaf : Lab.Z5 → Tree
  join : Tree → Tree → Tree

root : Tree → Lab.Z5
root (leaf a) = a
root (join l r) = Lab.add5 (root l) (root r)

data Vertex : Set where
  node : Path → Lab.Z5 → Vertex

data Edge : Set where
  leafEdge : Path → Lab.Z5 → Edge
  joinEdge : Path → Lab.Z5 → Lab.Z5 → Edge

-- The same address occurs at the child's output and its parent's input.
-- The local relation is three-way, and its wrap proof uses the actual operands.
data Incidence : Vertex → Edge → Set where
  atLeaf : ∀ p a → Incidence (node p a) (leafEdge p a)
  atLeft : ∀ p a b → Incidence (node (left ∷ p) a) (joinEdge p a b)
  atRight : ∀ p a b → Incidence (node (right ∷ p) b) (joinEdge p a b)
  atParent : ∀ p a b → Incidence (node p (Lab.add5 a b)) (joinEdge p a b)

restrictValue : ∀ {v e} → Incidence v e → Lab.Z5 → Lab.Z5
restrictValue (atLeaf p a) x = x
restrictValue (atLeft p a b) x = Lab.add5 x b
restrictValue (atRight p a b) x = Lab.add5 a x
restrictValue (atParent p a b) x = x

fabric : Hyper.TypedHyperfabric Vertex Edge
fabric = record
  { vertexStalk = λ _ → Lab.Z5
  ; edgeStalk = λ _ → Lab.Z5
  ; incidence = Incidence
  ; restrict = restrictValue
  ; edgeProvenance = λ _ → "existing Z5 lab / signed block wrap" ∷ []
  ; edgeSalience = λ _ → 1
  ; fabricLabel = "indexed modular carry hyperfabric"
  }

edgeValue : Edge → Lab.Z5
edgeValue (leafEdge p a) = a
edgeValue (joinEdge p a b) = Lab.add5 a b

vertexValue : Vertex → Lab.Z5
vertexValue (node p a) = a

compatibility : ∀ {v e} (i : Incidence v e) →
  restrictValue i (vertexValue v) ≡ edgeValue e
compatibility (atLeaf p a) = refl
compatibility (atLeft p a b) = refl
compatibility (atRight p a b) = refl
compatibility (atParent p a b) = refl

-- Section on the ambient value-labelled incidence family. A particular tree
-- selects its address-consistent subfabric through the trace below.
section : Hyper.GlobalSection fabric
section = record
  { vertexValue = vertexValue
  ; edgeValue = edgeValue
  ; compatible = compatibility
  ; sectionReceipt = "local modular restrictions commute on actual endpoints"
  }

edges : Path → Tree → List Edge
edges p (leaf a) = leafEdge p a ∷ []
edges p (join l r) = joinEdge p (root l) (root r) ∷
  (edges (left ∷ p) l ++ edges (right ∷ p) r)

trace : Tree → Hyper.HyperfabricTrace Edge
trace t = record
  { visitedEdges = edges [] t
  ; traceReceipts = "root-relative path; exact signed wrap at each join" ∷ []
  ; traceLabel = "modular reduction trace"
  }

-- Edge-local nonnegative debit/credit encode the SIGNED carry, not just its
-- absolute magnitude. Offset 2 is the existing Block.code chart.
record JoinLedger (a b : Lab.Z5) : Set where
  constructor ledger
  field
    debit credit : Nat
    balance : Block.code a + Block.code b + debit ≡
      Block.code (Lab.add5 a b) + credit

localLedger : ∀ a b → JoinLedger a b
localLedger a b with Block.wrapWitness a b
... | Block.negativeWrap eq = ledger 5 2 eq
... | Block.noWrap eq = ledger 0 2
  (trans (+-identityʳ (Block.code a + Block.code b)) eq)
... | Block.positiveWrap eq = ledger 0 7
  (trans (+-identityʳ (Block.code a + Block.code b))
    (trans eq (+-assoc (Block.code (Lab.add5 a b)) 2 5)))

massAt debitAt creditAt : Edge → Nat
massAt (leafEdge p a) = Block.code a
massAt (joinEdge p a b) = 0
debitAt (leafEdge p a) = 0
debitAt (joinEdge p a b) = JoinLedger.debit (localLedger a b)
creditAt (leafEdge p a) = 0
creditAt (joinEdge p a b) = JoinLedger.credit (localLedger a b)

sumEdges : (Edge → Nat) → List Edge → Nat
sumEdges f [] = 0
sumEdges f (e ∷ es) = f e + sumEdges f es

sumAppend : ∀ f xs ys →
  sumEdges f (xs ++ ys) ≡ sumEdges f xs + sumEdges f ys
sumAppend f [] ys = refl
sumAppend f (x ∷ xs) ys rewrite sumAppend f xs ys =
  sym (+-assoc (f x) (sumEdges f xs) (sumEdges f ys))

-- Generic cancellation-free composition: valid for any local arithmetic
-- chart with the stated balances, independent of q and block shape.
combineBalance : ∀ ml mr dl dr cl cr a b z d c →
  ml + dl ≡ a + cl → mr + dr ≡ b + cr →
  a + b + d ≡ z + c →
  (ml + mr) + (d + (dl + dr)) ≡ z + (c + (cl + cr))
combineBalance ml mr dl dr cl cr a b z d c l r e =
  trans
    (solve 5 (λ ml mr d dl dr →
      (ml :+ mr) :+ (d :+ (dl :+ dr)) :=
      ((ml :+ dl) :+ (mr :+ dr)) :+ d) refl ml mr d dl dr)
    (trans (cong (λ x → x + d) (cong₂ _+_ l r))
      (trans
        (solve 5 (λ a cl b cr d →
          ((a :+ cl) :+ (b :+ cr)) :+ d :=
          ((a :+ b) :+ d) :+ (cl :+ cr)) refl a cl b cr d)
        (trans (cong (λ x → x + (cl + cr)) e)
          (+-assoc z c (cl + cr)))))

-- The actual visited edges, rather than a parallel carry list, discharge
-- the full signed mass equality at every recursive reduction.
treeBalance : ∀ p t →
  sumEdges massAt (edges p t) + sumEdges debitAt (edges p t) ≡
  Block.code (root t) + sumEdges creditAt (edges p t)
treeBalance p (leaf a) = +-identityʳ (Block.code a + 0)
treeBalance p (join l r)
  rewrite sumAppend massAt (edges (left ∷ p) l) (edges (right ∷ p) r)
        | sumAppend debitAt (edges (left ∷ p) l) (edges (right ∷ p) r)
        | sumAppend creditAt (edges (left ∷ p) l) (edges (right ∷ p) r) =
  combineBalance
    (sumEdges massAt (edges (left ∷ p) l))
    (sumEdges massAt (edges (right ∷ p) r))
    (sumEdges debitAt (edges (left ∷ p) l))
    (sumEdges debitAt (edges (right ∷ p) r))
    (sumEdges creditAt (edges (left ∷ p) l))
    (sumEdges creditAt (edges (right ∷ p) r))
    (Block.code (root l)) (Block.code (root r))
    (Block.code (root (join l r)))
    (JoinLedger.debit (localLedger (root l) (root r)))
    (JoinLedger.credit (localLedger (root l) (root r)))
    (treeBalance (left ∷ p) l) (treeBalance (right ∷ p) r)
    (JoinLedger.balance (localLedger (root l) (root r)))

traceBalance : ∀ t →
  sumEdges massAt (Hyper.visitedEdges (trace t)) +
  sumEdges debitAt (Hyper.visitedEdges (trace t)) ≡
  Block.code (root t) + sumEdges creditAt (Hyper.visitedEdges (trace t))
traceBalance = treeBalance []

-- Ordered leaf readback from the SAME trace. This preserves all deterministic
-- consumers of the coefficient sequence, including its original norm.
leaves : Tree → List Lab.Z5
leaves (leaf a) = a ∷ []
leaves (join l r) = leaves l ++ leaves r

readLeaves : List Edge → List Lab.Z5
readLeaves [] = []
readLeaves (leafEdge p a ∷ xs) = a ∷ readLeaves xs
readLeaves (joinEdge p a b ∷ xs) = readLeaves xs

readAppend : ∀ xs ys → readLeaves (xs ++ ys) ≡ readLeaves xs ++ readLeaves ys
readAppend [] ys = refl
readAppend (leafEdge p a ∷ xs) ys = cong (a ∷_) (readAppend xs ys)
readAppend (joinEdge p a b ∷ xs) ys = readAppend xs ys

readback : ∀ p t → readLeaves (edges p t) ≡ leaves t
readback p (leaf a) = refl
readback p (join l r) =
  trans (readAppend (edges (left ∷ p) l) (edges (right ∷ p) r))
    (cong₂ _++_ (readback (left ∷ p) l) (readback (right ∷ p) r))

traceConsumer : ∀ {A : Set} (f : List Lab.Z5 → A) t →
  f (readLeaves (Hyper.visitedEdges (trace t))) ≡ f (leaves t)
traceConsumer f t = cong f (readback [] t)

-- Actual two-coordinate residual carrier and canonical quotient.
errorTree : Lab.Error2 → Tree
errorTree e = join (leaf (Lab.e0 e)) (leaf (Lab.e1 e))

errorTrace : Lab.Error2 → Hyper.HyperfabricTrace Edge
errorTrace e = trace (errorTree e)

rootReadout : ∀ e → root (errorTree e) ≡ Block.modularMass e
rootReadout e = refl

reopenError : Lab.Z5 → Hyper.HyperfabricTrace Edge → Lab.Error2
reopenError s t with Hyper.visitedEdges t
... | joinEdge [] a b ∷ xs = Lab.error2 a b
... | _ = Lab.error2 Lab.z0 Lab.z0

errorFibre : Fibre.FibreRestrictionCore
errorFibre = Fibre.fibreRestrictionCore Lab.Error2 Lab.Z5
  (Hyper.HyperfabricTrace Edge) Block.modularMass
  (λ _ → Lab.Error2) (λ _ _ → Lab.Error2) true false

errorQuotient : PBQ.ProvenanceBearingQuotient errorFibre
errorQuotient = PBQ.provenanceBearingQuotient
  (Hyper.HyperfabricTrace Edge) errorTrace reopenError
  (λ { (Lab.error2 a b) → refl })

candidateTrace : Lab.Public2 → Lab.Secret2 → Hyper.HyperfabricTrace Edge
candidateTrace p s = errorTrace (Lab.candidateResidual p s)

candidateReopens : ∀ p s →
  PBQ.reopen errorQuotient (Block.modularMass (Lab.candidateResidual p s))
    (candidateTrace p s) ≡ Lab.candidateResidual p s
candidateReopens p s = PBQ.reopenExact errorQuotient (Lab.candidateResidual p s)

-- Equal modular endpoint but distinct carry histories.
sameRoot : root (errorTree Block.wrapLeft) ≡ root (errorTree Block.wrapRight)
sameRoot = refl

differentTrace : errorTrace Block.wrapLeft ≡ errorTrace Block.wrapRight → ⊥
differentTrace eq = Block.wrapMassDifferent
  (cong (λ t → sumEdges massAt (Hyper.visitedEdges t)) eq)
