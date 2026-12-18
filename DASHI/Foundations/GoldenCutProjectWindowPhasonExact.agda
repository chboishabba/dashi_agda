module DASHI.Foundations.GoldenCutProjectWindowPhasonExact where

-- Canonical window: internal projection of [-1/2,1/2]^6.
-- In 3D a full-dimensional zonotope's facet normals are among the
-- cross products of pairs of its generators (classical zonotope theorem).
-- We implement all 15 support inequalities with exact Z[phi] arithmetic,
-- without numerical tolerances or a spherical substitute for the window.
-- The shift is stored in doubled internal units; boundary points included.
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; _<_) renaming (suc to sucℕ; _*_ to _*ℕ_)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_; -_)
import DASHI.Foundations.IcosahedralSO3RestrictionJ0To35Exact as G
import DASHI.Foundations.GoldenIcosahedralAxisActionExact as A
import DASHI.Foundations.GoldenIcosahedralCutProjectActionExact as C
open A using (P; V3; vec; l0; l1; l2; l3; l4; l5)

not : Bool → Bool
not true = false
not false = true

and : Bool → Bool → Bool
and true b = b
and false b = false

-- Exact sign of a+b phi: sign(2a+b+b sqrt(5)).
-- For opposite signs compare squared nonnegative magnitudes.
-- Irrationality rules out equality except the zero field element.
nonnegative : P → Bool
nonnegative (G.phi-int a b) with (+ 2) * a + b | b
... | + m | + n = true
... | -[1+ m ] | -[1+ n ] = false
... | + m | -[1+ n ] = not (m *ℕ m < 5 *ℕ (sucℕ n *ℕ sucℕ n))
... | -[1+ m ] | + n = not (5 *ℕ (n *ℕ n) < sucℕ m *ℕ sucℕ m)

absP : P → P
absP p with nonnegative p
... | true = p
... | false = A.negP p

cross : V3 → V3 → V3
cross (vec a b c) (vec d e f) =
  vec (A.addP (A.mulP b f) (A.negP (A.mulP c e)))
      (A.addP (A.mulP c d) (A.negP (A.mulP a f)))
      (A.addP (A.mulP a e) (A.negP (A.mulP b d)))

zeroV : V3
zeroV = vec G.phiZero G.phiZero G.phiZero

record Lattice6 : Set where
  constructor lattice
  field
    n0 n1 n2 n3 n4 n5 : ℤ
open Lattice6

project : (A.Line → V3) → Lattice6 → V3
project f (lattice a b c d e g) =
  C.addV (A.scaleV a (f l0))
    (C.addV (A.scaleV b (f l1))
      (C.addV (A.scaleV c (f l2))
        (C.addV (A.scaleV d (f l3))
          (C.addV (A.scaleV e (f l4)) (A.scaleV g (f l5))))))

physical : Lattice6 → V3
physical = project A.axis

internal : Lattice6 → V3
internal = project C.internal

support : V3 → P
support n =
  A.addP (absP (A.dot n (C.internal l0)))
    (A.addP (absP (A.dot n (C.internal l1)))
      (A.addP (absP (A.dot n (C.internal l2)))
        (A.addP (absP (A.dot n (C.internal l3)))
          (A.addP (absP (A.dot n (C.internal l4)))
                  (absP (A.dot n (C.internal l5)))))))

facet : V3 → A.Line → A.Line → Bool
facet doubled i j =
  nonnegative (A.addP (support n) (A.negP (absP (A.dot n doubled))))
  where
  n : V3
  n = cross (C.internal i) (C.internal j)

allFacets : V3 → Bool
allFacets p =
and (facet p l0 l1) (and (facet p l0 l2) (and (facet p l0 l3) (and (facet p l0 l4) (and (facet p l0 l5) (and (facet p l1 l2) (and (facet p l1 l3) (and (facet p l1 l4) (and (facet p l1 l5) (and (facet p l2 l3) (and (facet p l2 l4) (and (facet p l2 l5) (and (facet p l3 l4) (and (facet p l3 l5) (and (facet p l4 l5) (true)))))))))))))))

accepted : V3 → Lattice6 → Bool
accepted shift n = allFacets (A.subV (A.scaleV (+ 2) (internal n)) shift)

origin : Lattice6
origin = lattice (+ 0) (+ 0) (+ 0) (+ 0) (+ 0) (+ 0)

originAdmitted : accepted zeroV origin ≡ true
originAdmitted = refl

-- Actual finite lattice displacement; no physical/internal dimension
-- identification. The phason moves the window, not the physical point.
data Crossing : Set where
  enters leaves staysIn staysOut : Crossing

classify : Bool → Bool → Crossing
classify false true = enters
classify true false = leaves
classify true true = staysIn
classify false false = staysOut

record PhasonStep : Set where
  constructor shiftBy
  field
    before delta : V3
open PhasonStep

after : PhasonStep → V3
after s = C.addV (before s) (delta s)

event : PhasonStep → Lattice6 → Crossing
event s n = classify (accepted (before s) n) (accepted (after s) n)

reverseEvent : Crossing → Crossing
reverseEvent enters = leaves
reverseEvent leaves = enters
reverseEvent staysIn = staysIn
reverseEvent staysOut = staysOut

reverseClassify : (a b : Bool) → classify b a ≡ reverseEvent (classify a b)
reverseClassify false false = refl
reverseClassify false true = refl
reverseClassify true false = refl
reverseClassify true true = refl

-- Replay from the actual retained endpoints, with reverse crossings.
record WindowJournal : Set where
  constructor journal
  field
    old new : V3
open WindowJournal

recordStep : PhasonStep → WindowJournal
recordStep s = journal (before s) (after s)

reopen : WindowJournal → V3
reopen = old

reopenExact : (s : PhasonStep) → reopen (recordStep s) ≡ before s
reopenExact s = refl

reverseCrossing : (s : PhasonStep) (n : Lattice6) →
  classify (accepted (new (recordStep s)) n) (accepted (old (recordStep s)) n) ≡
  reverseEvent (event s n)
reverseCrossing s n = reverseClassify (accepted (before s) n) (accepted (after s) n)

-- Explicit entering/leaving witness obtained by translating a window
-- far along its own first internal generator.
farShift : V3
farShift = A.scaleV (+ 20) (C.internal l0)

originLeaves : event (shiftBy zeroV farShift) origin ≡ leaves
originLeaves = refl
