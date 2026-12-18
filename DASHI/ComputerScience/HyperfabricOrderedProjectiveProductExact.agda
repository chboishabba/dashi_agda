module DASHI.ComputerScience.HyperfabricOrderedProjectiveProductExact where

-- Paper 9 COMP6o: ordered triangular product with local cross-factor
-- cancellation. Classical binary splitting/projective scaling; reuse
-- DASHI scoped graph and materialized fold. Signed coordinates use pairs
-- of natural channels so neither sign nor arithmetic balance is erased.
-- This is a supplied-factor verification theorem, not factor discovery.
open import DASHI.Core.Prelude
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
import Data.Vec.Base as V
import DASHI.Crypto.FiniteMLWEVectorLabExact as Lab
import DASHI.Crypto.ModularHyperfabricBranchingDAGExact as G
import DASHI.Crypto.ModularHyperfabricMemoizedConsumerExact as M

record Triple : Set where
  constructor triple
  field pp pn q tp tn : Nat
open Triple public

-- Interpret P=pp-pn, T=tp-tn, Q=q. The pair chart is not canonical:
-- equal signed integers need not have equal channel decompositions.
merge : Triple → Triple → Triple
merge (triple a b c d e) (triple f g h i j) =
  triple (a * f + b * g) (a * g + b * f) (c * h)
    (d * h + (a * i + b * j)) (e * h + (a * j + b * i))

scale : Nat → Triple → Triple
scale k (triple a b c d e) = triple (k * a) (k * b) (k * c) (k * d) (k * e)

inflateLeft inflateRight : Nat → Triple → Triple
inflateLeft k (triple a b c d e) = triple (k * a) (k * b) c d e
inflateRight k (triple a b c d e) = triple a b (k * c) d e

leftScale : ∀ k x y → (k * x) * y ≡ k * (x * y)
leftScale = *-assoc

rightScale : ∀ k x y → x * (k * y) ≡ k * (x * y)
rightScale k x y = trans (*-comm x (k * y))
  (trans (*-assoc k y x) (cong (k *_) (*-comm y x)))

bothScale : ∀ k l x y → (k * x) * (l * y) ≡ (k * l) * (x * y)
bothScale k l x y = trans (*-assoc k x (l * y))
  (trans (cong (k *_) (rightScale l x y))
    (sym (*-assoc k l (x * y))))

scaledAdd : ∀ k x y → k * x + k * y ≡ k * (x + y)
scaledAdd k x y = sym (*-distribˡ-+ k x y)

scaleCompose : ∀ k l t → scale k (scale l t) ≡ scale (k * l) t
scaleCompose k l (triple a b c d e)
  rewrite sym (*-assoc k l a) | sym (*-assoc k l b)
        | sym (*-assoc k l c) | sym (*-assoc k l d)
        | sym (*-assoc k l e) = refl

-- Exact ordered cross-factor identity. The factor occurs in left P and
-- right Q only, so every output channel acquires exactly ONE copy of k.
crossExact : ∀ k l r → merge (inflateLeft k l) (inflateRight k r) ≡
  scale k (merge l r)
crossExact k (triple a b c d e) (triple f g h i j)
  rewrite leftScale k a f | leftScale k b g | scaledAdd k (a * f) (b * g)
        | leftScale k a g | leftScale k b f | scaledAdd k (a * g) (b * f)
        | rightScale k c h
        | rightScale k d h | leftScale k a i | leftScale k b j
        | scaledAdd k (a * i) (b * j)
        | scaledAdd k (d * h) (a * i + b * j)
        | rightScale k e h | leftScale k a j | leftScale k b i
        | scaledAdd k (a * j) (b * i)
        | scaledAdd k (e * h) (a * j + b * i) = refl

-- Child scales multiply even when the two incidences refer to one node.
mergeScale : ∀ k l x y → merge (scale k x) (scale l y) ≡
  scale (k * l) (merge x y)
mergeScale k l (triple a b c d e) (triple f g h i j)
  rewrite bothScale k l a f | bothScale k l b g
        | scaledAdd (k * l) (a * f) (b * g)
        | bothScale k l a g | bothScale k l b f
        | scaledAdd (k * l) (a * g) (b * f)
        | bothScale k l c h
        | bothScale k l d h | bothScale k l a i | bothScale k l b j
        | scaledAdd (k * l) (a * i) (b * j)
        | scaledAdd (k * l) (d * h) (a * i + b * j)
        | bothScale k l e h | bothScale k l a j | bothScale k l b i
        | scaledAdd (k * l) (a * j) (b * i)
        | scaledAdd (k * l) (e * h) (a * j + b * i) = refl

record Cross (l r : Triple) : Set where
  constructor cross
  field
    factor : Nat
    positive : 1 ≤ factor
    leftReduced rightReduced : Triple
    leftExact : l ≡ inflateLeft factor leftReduced
    rightExact : r ≡ inflateRight factor rightReduced
open Cross public

reduced : ∀ {l r} → Cross l r → Triple
reduced c = merge (leftReduced c) (rightReduced c)

reopenCross : ∀ {l r} (c : Cross l r) → merge l r ≡ scale (factor c) (reduced c)
reopenCross c = trans (cong₂ merge (leftExact c) (rightExact c))
  (crossExact (factor c) (leftReduced c) (rightReduced c))

record Entry (fine : Triple) : Set where
  constructor entry
  field
    compact : Triple
    weight : Nat
    positiveWeight : 1 ≤ weight
    exact : fine ≡ scale weight compact
open Entry public

scaleOne : ∀ t → scale 1 t ≡ t
scaleOne (triple a b c d e)
  rewrite *-identityˡ a | *-identityˡ b | *-identityˡ c
        | *-identityˡ d | *-identityˡ e = refl

unitEntry : ∀ t → Entry t
unitEntry t = entry t 1 ≤-refl (sym (scaleOne t))

combine : ∀ {x y} (l : Entry x) (r : Entry y) →
  Cross (compact l) (compact r) → Entry (merge x y)
combine l r c = entry (reduced c) ((weight l * weight r) * factor c)
  (*-mono-≤ (*-mono-≤ (positiveWeight l) (positiveWeight r)) (positive c))
  (trans (cong₂ merge (exact l) (exact r))
    (trans (mergeScale (weight l) (weight r) (compact l) (compact r))
      (trans (cong (scale (weight l * weight r)) (reopenCross c))
        (scaleCompose (weight l * weight r) (factor c) (reduced c)))))

-- Actual existing scoped graph; each atom is interpreted by a fixed
-- supplied source map. There is no second graph or free factor oracle.
module GraphProduct (source : Lab.Z5 → Triple) where
  module Fine = M.Fold Triple source merge

  record Checked {n : Nat} (g : G.Graph n) : Set where
    field
      compactTable : V.Vec Triple n
      scaleTable : V.Vec Nat n
      positiveAt : ∀ i → 1 ≤ V.lookup scaleTable i
      exactAt : ∀ i → Fine.read g i ≡
        scale (V.lookup scaleTable i) (V.lookup compactTable i)
  open Checked public

  at : ∀ {n} {g : G.Graph n} → Checked g → (i : Fin n) → Entry (Fine.read g i)
  at c i = entry (V.lookup (compactTable c) i) (V.lookup (scaleTable c) i)
    (positiveAt c i) (exactAt c i)

  start : Checked G.empty
  start = record { compactTable = V.[] ; scaleTable = V.[]
    ; positiveAt = λ () ; exactAt = λ () }

  push : ∀ {n} {g : G.Graph n} (old : Checked g) (cell : G.Cell n) →
    Entry (Fine.read (G.extend g cell) fzero) → Checked (G.extend g cell)
  push old cell e = record
    { compactTable = compact e V.∷ compactTable old
    ; scaleTable = weight e V.∷ scaleTable old
    ; positiveAt = λ { fzero → positiveWeight e ; (fsuc i) → positiveAt old i }
    ; exactAt = λ { fzero → exact e ; (fsuc i) → exactAt old i } }

  atom : ∀ {n} {g : G.Graph n} → Checked g → (a : Lab.Z5) →
    Checked (G.extend g (G.atom a))
  atom old a = push old (G.atom a) (unitEntry (source a))

  fork : ∀ {n} {g : G.Graph n} (old : Checked g) (a b : Fin n) →
    Cross (compact (at old a)) (compact (at old b)) →
    Checked (G.extend g (G.fork a b))
  fork old a b c = push old (G.fork a b) (combine (at old a) (at old b) c)

  -- Full readback against occurrence-recursive reference, not equality
  -- of one projective coordinate or the final rational consumer alone.
  reopenAt : ∀ {n} {g : G.Graph n} (c : Checked g) i →
    Fine.treeFold (G.eval g i) ≡ scale (weight (at c i)) (compact (at c i))
  reopenAt {g = g} c i = trans (sym (Fine.exact g i)) (exactAt c i)

-- Reversal control: triangular multiplication is ordered.
leftExample rightExample : Triple
leftExample = triple 2 0 3 1 0
rightExample = triple 5 0 7 4 0

noncommuting : merge leftExample rightExample ≡ merge rightExample leftExample → ⊥
noncommuting ()
