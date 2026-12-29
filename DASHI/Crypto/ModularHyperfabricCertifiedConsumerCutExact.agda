module DASHI.Crypto.ModularHyperfabricCertifiedConsumerCutExact where

-- Conditional, consumer-relative cut soundness on the SAME operation graph.
-- #1548 Section88 weighted residual/signed terminal folds motivate this weld.
-- Classical interval arithmetic, weighted automata and DAG evaluation are
-- prior art. This is not a graph-discovery theorem, SAT/MCSP solver or decoder.
open import DASHI.Core.Prelude
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
import Data.Vec.Base as V
import DASHI.Crypto.FiniteMLWEVectorLabExact as Lab
import DASHI.Crypto.ModularHyperfabricBranchingDAGExact as G
import DASHI.Crypto.ModularHyperfabricOperationIncidenceExact as O

module Cut (A B : Set) (Rel : A → B → Set)
  (leafA : Lab.Z5 → A) (leafB : Lab.Z5 → B)
  (opA : O.Operation → A → A → A) (opB : O.Operation → B → B → B)
  (leafSound : ∀ a → Rel (leafA a) (leafB a))
  (opSound : ∀ op {a b x y} → Rel a x → Rel b y →
    Rel (opA op a b) (opB op x y)) where

  module E = O.Eval A leafA opA

  -- Every frontier value is independently required to bound the actual
  -- fine semantics at that exact scoped node. There is no free proof of
  -- this premise and no inference that all graphs have affordable cuts.
  data Plan : ∀ {n} {g : G.Graph n} → O.Labels g → Set where
    empty : Plan O.emptyTags
    keepAtom : ∀ {n} {g : G.Graph n} {a : Lab.Z5} {ts : O.Labels g} →
      Plan ts → Plan (O.atomTag {a = a} ts)
    keepFork : ∀ {n} {g : G.Graph n} {a b : Fin n} {ts : O.Labels g}
      {op : O.Operation} → Plan ts → Plan (O.forkTag {a = a} {b = b} ts op)
    stopFork : ∀ {n} {g : G.Graph n} {a b : Fin n} {ts : O.Labels g}
      {op : O.Operation} → Plan ts → (x : B) →
      Rel (E.reference (O.forkTag {a = a} {b = b} ts op) fzero) x →
      Plan (O.forkTag {a = a} {b = b} ts op)

  -- Demand-driven logical read. A stopped node is not expanded; old nodes
  -- can still be read if another requested root reaches them. This recursive
  -- read is a semantics, not a constant-time native graph lookup claim.
  query : ∀ {n} {g : G.Graph n} {ts : O.Labels g} → Plan ts → Fin n → B
  query empty ()
  query (keepAtom {a = a} p) fzero = leafB a
  query (keepAtom p) (fsuc i) = query p i
  query (keepFork {a = a} {b = b} {op = op} p) fzero =
    opB op (query p a) (query p b)
  query (keepFork p) (fsuc i) = query p i
  query (stopFork p x witness) fzero = x
  query (stopFork p x witness) (fsuc i) = query p i

  querySound : ∀ {n} {g : G.Graph n} {ts : O.Labels g}
    (p : Plan ts) i → Rel (E.reference ts i) (query p i)
  querySound empty ()
  querySound (keepAtom {a = a} p) fzero = leafSound a
  querySound (keepAtom p) (fsuc i) = querySound p i
  querySound (keepFork {a = a} {b = b} {op = op} p) fzero =
    opSound op (querySound p a) (querySound p b)
  querySound (keepFork p) (fsuc i) = querySound p i
  querySound (stopFork p x witness) fzero = witness
  querySound (stopFork p x witness) (fsuc i) = querySound p i

  -- Materialized bound table on an admitted graph. It still scans the
  -- stored prefix; a stopped fork has no child-combine computation.
  table : ∀ {n} {g : G.Graph n} {ts : O.Labels g} → Plan ts → V.Vec B n
  table empty = V.[]
  table (keepAtom {a = a} p) = leafB a V.∷ table p
  table (keepFork {a = a} {b = b} {op = op} p) =
    let old = table p in opB op (V.lookup old a) (V.lookup old b) V.∷ old
  table (stopFork p x witness) = x V.∷ table p

  tableQuery : ∀ {n} {g : G.Graph n} {ts : O.Labels g}
    (p : Plan ts) i → V.lookup (table p) i ≡ query p i
  tableQuery empty ()
  tableQuery (keepAtom p) fzero = refl
  tableQuery (keepAtom p) (fsuc i) = tableQuery p i
  tableQuery (keepFork {a = a} {b = b} {op = op} p) fzero =
    cong₂ (opB op) (tableQuery p a) (tableQuery p b)
  tableQuery (keepFork p) (fsuc i) = tableQuery p i
  tableQuery (stopFork p x witness) fzero = refl
  tableQuery (stopFork p x witness) (fsuc i) = tableQuery p i

  tableSound : ∀ {n} {g : G.Graph n} {ts : O.Labels g}
    (p : Plan ts) i → Rel (E.read ts i) (V.lookup (table p) i)
  tableSound {ts = ts} p i rewrite E.exact ts i | tableQuery p i =
    querySound p i

  rootSound : ∀ {n} {g : G.Graph n} {ts : O.Labels g} {I : Set}
    (p : Plan ts) (roots : I → Fin n) i →
    Rel (E.readRoots ts roots i) (V.lookup (table p) (roots i))
  rootSound p roots i = tableSound p (roots i)

record Interval : Set where
  constructor interval
  field lower upper : Nat
open Interval public

Contains : Nat → Interval → Set
Contains x b = (lower b ≤ x) × (x ≤ upper b)

point : Nat → Interval
point x = interval x x

pointSound : ∀ x → Contains x (point x)
pointSound x = ≤-refl , ≤-refl

addI mulI : Interval → Interval → Interval
addI a b = interval (lower a + lower b) (upper a + upper b)
mulI a b = interval (lower a * lower b) (upper a * upper b)

addSound : ∀ {a b x y} → Contains a x → Contains b y →
  Contains (a + b) (addI x y)
addSound (al , au) (bl , bu) = +-mono-≤ al bl , +-mono-≤ au bu

mulSound : ∀ {a b x y} → Contains a x → Contains b y →
  Contains (a * b) (mulI x y)
mulSound (al , au) (bl , bu) = *-mono-≤ al bl , *-mono-≤ au bu

-- Signed multiplicity is a pair of nonnegative counts. Reflection swaps
-- channels; net cancellation never erases either component.
Mass : Set
Mass = Nat × Nat

Bounds : Set
Bounds = Interval × Interval

covers : Mass → Bounds → Set
covers m b = Contains (proj₁ m) (proj₁ b) × Contains (proj₂ m) (proj₂ b)

pointMass : Mass → Bounds
pointMass (p , n) = point p , point n

pointMassSound : ∀ m → covers m (pointMass m)
pointMassSound (p , n) = pointSound p , pointSound n

massAdd massMul : Mass → Mass → Mass
massAdd (p , n) (q , m) = p + q , n + m
massMul (p , n) (q , m) = p * q + n * m , p * m + n * q

boundsAdd boundsMul : Bounds → Bounds → Bounds
boundsAdd (p , n) (q , m) = addI p q , addI n m
boundsMul (p , n) (q , m) =
  addI (mulI p q) (mulI n m) , addI (mulI p m) (mulI n q)

swap : ∀ {X : Set} → X × X → X × X
swap (p , n) = n , p

massOp : O.Operation → Mass → Mass → Mass
massOp O.plus = massAdd
massOp O.times = massMul
massOp O.reflectedTimes = λ a b → swap (massMul a b)

boundsOp : O.Operation → Bounds → Bounds → Bounds
boundsOp O.plus = boundsAdd
boundsOp O.times = boundsMul
boundsOp O.reflectedTimes = λ a b → swap (boundsMul a b)

massAddSound : ∀ {a b x y} → covers a x → covers b y →
  covers (massAdd a b) (boundsAdd x y)
massAddSound {a = p , n} {b = q , m} {x = pl , nl} {y = ql , ml}
  (ap , an) (bp , bn) = addSound ap bp , addSound an bn

massMulSound : ∀ {a b x y} → covers a x → covers b y →
  covers (massMul a b) (boundsMul x y)
massMulSound {a = p , n} {b = q , m} {x = pl , nl} {y = ql , ml}
  (ap , an) (bp , bn) =
  addSound (mulSound ap bp) (mulSound an bn) ,
  addSound (mulSound ap bn) (mulSound an bp)

massOpSound : ∀ op {a b x y} → covers a x → covers b y →
  covers (massOp op a b) (boundsOp op x y)
massOpSound O.plus = massAddSound
massOpSound O.times = massMulSound
massOpSound O.reflectedTimes {a = a} {b = b} {x = x} {y = y} ax by
  with massMulSound {a = a} {b = b} {x = x} {y = y} ax by
... | p , n = n , p

-- Cross-added signed interval: pLo-nHi <= p-n <= pHi-nLo.
-- No truncated subtraction, and both component bounds remain accessible.
netLower : ∀ {p n : Nat} {b : Bounds} → covers (p , n) b →
  lower (proj₁ b) + n ≤ p + upper (proj₂ b)
netLower ((pl , pu) , (nl , nu)) = +-mono-≤ pl nu

netUpper : ∀ {p n : Nat} {b : Bounds} → covers (p , n) b →
  p + lower (proj₂ b) ≤ upper (proj₁ b) + n
netUpper ((pl , pu) , (nl , nu)) = +-mono-≤ pu nl

module SignedCut (source : Lab.Z5 → Mass) where
  module C = Cut Mass Bounds covers source (λ a → pointMass (source a))
    massOp boundsOp (λ a → pointMassSound (source a)) massOpSound
