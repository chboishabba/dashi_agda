module DASHI.Foundations.Paper9LiteralPrefixPlanExact where

-- Concrete finite witness checker for the original signed Chudnovsky leaves.
-- The native SPF atlas is a witness producer, not an axiom. The checker
-- requires decoded P and Q at each literal source leaf, and exact signed
-- local divisions at each join. Reuse the whole-tree theorem of 07626ce7.
-- No primality discovery assumption: soundness of the tree comparison
-- follows even for a proposed common atlas, if all checks succeed.
-- Kernel acceptance pending.

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Relation.Nullary.Decidable.Core using (yes; no)
import Data.Vec.Base as V
import Data.Integer as I
import Data.Integer.Properties as IP
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.HypergeometricBSplitIntegerMergeExact as S
import DASHI.Foundations.Paper9StablePrefixGaugeExact as G
import DASHI.Foundations.Paper9StablePrefixGaugeLiftExact as L
import DASHI.Foundations.Paper9StablePrefixTreeExact as T
import DASHI.Foundations.Paper9StablePrefixLiteralSourceExact as Source

signLike : I.ℤ → Nat → I.ℤ
signLike (I.+ p) m = I.+ m
signLike _ m = I.- (I.+ m)

module Literal {n : Nat} (bases : V.Vec Nat n) where
  open L.Atlas bases
  module A = T.AtlasTree bases
  module LS = Source.Source bases

  removedFactor : (p : T.Tree A.Leaf) → Nat
  removedFactor p = decode (A.removed p)

  demand : ∀ {m} → V.Vec G.Gauge m → V.Vec Nat m
  demand V.[] = V.[]
  demand (x V.∷ xs) = G.demandCount x V.∷ demand xs

  residualP residualQ : ∀ {m} → V.Vec G.Gauge m → V.Vec G.Gauge m → V.Vec Nat m
  residualP V.[] V.[] = V.[]
  residualP (x V.∷ xs) (y V.∷ ys) =
    (G.supplyCount x ∸ G.demandCount y) V.∷ residualP xs ys
  residualQ V.[] V.[] = V.[]
  residualQ (x V.∷ xs) (y V.∷ ys) =
    (G.demandCount y ∸ G.supplyCount x) V.∷ residualQ xs ys

  data Plan : Set where
    at : Nat → Chart → Plan
    fork : Plan → Plan → Plan

  literalLeaf : Nat → Chart → A.Leaf
  literalLeaf j g = A.leaf g (CH.sourceLeaf j)

  tree : Plan → T.Tree A.Leaf
  tree (at j g) = T.atom (literalLeaf j g)
  tree (fork l r) = T.fork (tree l) (tree r)

  LeafBound : Nat → Chart → Set
  LeafBound j g = Σ (LS.LeafReceipt j) (λ r → LS.chart r ≡ g)

  checkLeaf : (j : Nat) (g : Chart) → Maybe (LeafBound j g)
  checkLeaf j g with decode (LS.pExponents g) ≟ I.∣ CH.sourceP j ∣
                   | decode (LS.qExponents g) ≟ I.∣ CH.sourceQ j ∣
  ... | yes p | yes q = just (LS.receipt g p q , refl)
  ... | _ | _ = nothing

  data Bound : Plan → Set where
    boundLeaf : ∀ {j g} → LeafBound j g → Bound (at j g)
    boundFork : ∀ {l r} → Bound l → Bound r → Bound (fork l r)

  -- The quotient candidates are the literal residual exponent readouts,
  -- not arbitrary integers supplied by the native producer.
  checkCut : (a b : Chart) (x y : S.SplitNode) → Maybe (L.Cut (factor a b) x y)
  checkCut a b (S.node p q z t) (S.node u v c w)
    with p IP.≟ (I.+ (factor a b)) I.* signLike p (decode (residualP a b))
       | v IP.≟ (I.+ (factor a b)) I.* (I.+ (decode (residualQ a b)))
  ... | yes ep | yes eq =
    just (record
      { left = S.node (signLike p (decode (residualP a b))) q z t
      ; right = S.node u (I.+ (decode (residualQ a b))) c w
      ; leftExact = S.nodeExt ep refl refl refl
      ; rightExact = S.nodeExt refl eq refl refl
      })
  ... | _ | _ = nothing

  record Accepted (p : Plan) : Set where
    constructor accepted
    field
      root : S.SplitNode
      literal : Bound p
      cuts : A.Checked (tree p) root
  open Accepted public

  check : (p : Plan) → Maybe (Accepted p)
  check (at j g) with checkLeaf j g
  ... | nothing = nothing
  ... | just b = just (accepted (CH.sourceLeaf j) (boundLeaf b) (A.source (literalLeaf j g)))
  check (fork l r) with check l | check r
  ... | just a | just b with checkCut (A.GaugeFold.tree (tree l)) (A.GaugeFold.tree (tree r)) (root a) (root b)
  ...   | nothing = nothing
  ...   | just c = just (accepted (L.reduced c) (boundFork (literal a) (literal b)) (A.join (cuts a) (cuts b) c))
  check (fork l r) | _ | _ = nothing

  read : (p : Plan) → Maybe S.SplitNode
  read p with check p
  ... | nothing = nothing
  ... | just a = just (root a)

  -- Both actual accepted plans carry the literal leaf bindings. No
  -- comparison on the reduced root is an assumption of this theorem.
  same : ∀ {p q} → (a : Accepted p) (b : Accepted q) →
    T.leaves (tree p) ≡ T.leaves (tree q) → root a ≡ root b
  same a b eq = A.exactSameLeaves (cuts a) (cuts b) eq

  -- Kernel evaluation of read provides the success witnesses for a
  -- finite generated proof input. No unchecked success elimination.
  justInjective : ∀ {x y : S.SplitNode} → just x ≡ just y → x ≡ y
  justInjective refl = refl

  acceptedValue : (p : Plan) (x : S.SplitNode) → read p ≡ just x →
    Σ (Accepted p) (λ a → root a ≡ x)
  acceptedValue p x with check p
  ... | nothing = λ ()
  ... | just a = λ eq → a , justInjective eq

  readSame : ∀ p q x y →
    T.leaves (tree p) ≡ T.leaves (tree q) →
    read p ≡ just x → read q ≡ just y → x ≡ y
  readSame p q x y eq px qy with acceptedValue p x px | acceptedValue q y qy
  ... | a , ax | b , by = trans (sym ax) (trans (same a b eq) by)

  -- Finite cutoff binding, not an impossible all-j factorization
  -- in one fixed finite prime atlas. Original raw fold reused.
  indexTree : Plan → T.Tree Nat
  indexTree (at j g) = T.atom j
  indexTree (fork l r) = T.fork (indexTree l) (indexTree r)

  module IndexFold = T.Fold CH.sourceLeaf S.merge S.empty
    S.mergeAssociative T.rawLeft T.rawRight

  rawTree : ∀ p → A.RawFold.tree (tree p) ≡ IndexFold.tree (indexTree p)
  rawTree (at j g) = refl
  rawTree (fork l r) = cong₂ S.merge (rawTree l) (rawTree r)

  ordered : Nat → List Nat
  ordered zero = []
  ordered (suc j) = T.append (ordered j) (j ∷ [])

  orderedFold : ∀ j → IndexFold.word (ordered j) ≡ CH.sourcePrefix j
  orderedFold zero = refl
  orderedFold (suc j) =
    trans (IndexFold.appendLaw (ordered j) (j ∷ []))
      (cong₂ S.merge (orderedFold j) (T.rawRight (CH.sourceLeaf j)))

  rawPrefix : ∀ p j → T.leaves (indexTree p) ≡ ordered j →
    A.RawFold.tree (tree p) ≡ CH.sourcePrefix j
  rawPrefix p j eq =
    trans (rawTree p) (trans (IndexFold.treeWord (indexTree p))
      (trans (cong IndexFold.word eq) (orderedFold j)))

  literalReopening : ∀ p j → (a : Accepted p) →
    T.leaves (indexTree p) ≡ ordered j →
    CH.sourcePrefix j ≡ L.scale (I.+ (decode (A.removed (tree p)))) (root a)
  literalReopening p j a eq =
    trans (sym (rawPrefix p j eq)) (A.reopenTree (cuts a))
