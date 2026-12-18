module DASHI.Foundations.GoldenPairedLatticeStrainRigidityExact where

-- Selected paired-direction harmonic interaction on the original six
-- superspace axes. Not a claim that a physical atomic potential has
-- these spring weights, or that every lattice pair survives the window.
-- Doubled symmetric superspace strain S:
-- S_ij=2 a_i^T E a_j + b_i^T W a_j + b_j^T W a_i.
-- For symmetric E the full 36-entry squared norm supplies a positive
-- 15-dimensional constitutive regularizer. All Gram entries below
-- consume the actual original physical/internal axes.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (+_)
import DASHI.Foundations.IcosahedralSO3RestrictionJ0To35Exact as G
import DASHI.Foundations.GoldenIcosahedralAxisActionExact as A
import DASHI.Foundations.GoldenIcosahedralCutProjectActionExact as C
import DASHI.Foundations.GoldenPhononPhasonBondGeometryExact as B
import DASHI.Foundations.GoldenPhasonProjectionAndSpringCancellationExact as F
import DASHI.Foundations.GoldenWindowPairedBondWitnessExact as V
import DASHI.Foundations.GoldenCutProjectWindowPhasonExact as W
open import Relation.Binary.PropositionalEquality using (cong₂)
open A using (P; V3; M3; Line; l0; l1; l2; l3; l4; l5)

data Mode : Set where
  exx eyy ezz exy exz eyz wxx wxy wxz wyx wyy wyz wzx wzy wzz : Mode

eBasis : Mode → M3
eBasis exx = F.basis F.xx
eBasis eyy = F.basis F.yy
eBasis ezz = F.basis F.zz
eBasis exy = C.addM (F.basis F.xy) (F.basis F.yx)
eBasis exz = C.addM (F.basis F.xz) (F.basis F.zx)
eBasis eyz = C.addM (F.basis F.yz) (F.basis F.zy)
eBasis _ = B.zeroM

wBasis : Mode → M3
wBasis wxx = F.basis F.xx
wBasis wxy = F.basis F.xy
wBasis wxz = F.basis F.xz
wBasis wyx = F.basis F.yx
wBasis wyy = F.basis F.yy
wBasis wyz = F.basis F.yz
wBasis wzx = F.basis F.zx
wBasis wzy = F.basis F.zy
wBasis wzz = F.basis F.zz
wBasis _ = B.zeroM

physicalPair : M3 → Line → Line → P
physicalPair e i j = A.dot (A.axis i) (A.apply e (A.axis j))

mixedPair : M3 → Line → Line → P
mixedPair w i j = A.dot (C.internal i) (A.apply w (A.axis j))

strain : M3 → M3 → Line → Line → P
strain e w i j = A.addP (A.scale (+ 2) (physicalPair e i j))
  (A.addP (mixedPair w i j) (mixedPair w j i))

basisStrain : Mode → Line → Line → P
basisStrain m = strain (eBasis m) (wBasis m)

gram : Mode → Mode → P
gram m n = B.sumMark (λ i → B.sumMark (λ j →
  A.mulP (basisStrain m i j) (basisStrain n i j)))

alpha : P
alpha = A.scale (+ 2) A.normSquared

beta : P
beta = A.conjugate alpha

alphaBeta : A.mulP alpha beta ≡ G.phi-int (+ 20) (+ 0)
alphaBeta = refl

physicalDiagonal physicalOff internalDiagonal : P
physicalDiagonal = A.scale (+ 4) (A.mulP alpha alpha)
physicalOff = A.scale (+ 8) (A.mulP alpha alpha)
internalDiagonal = G.phi-int (+ 40) (+ 0)

expected : Mode → Mode → P
expected exx exx = physicalDiagonal
expected eyy eyy = physicalDiagonal
expected ezz ezz = physicalDiagonal
expected exy exy = physicalOff
expected exz exz = physicalOff
expected eyz eyz = physicalOff
expected wxx wxx = internalDiagonal
expected wxy wxy = internalDiagonal
expected wxz wxz = internalDiagonal
expected wyx wyx = internalDiagonal
expected wyy wyy = internalDiagonal
expected wyz wyz = internalDiagonal
expected wzx wzx = internalDiagonal
expected wzy wzy = internalDiagonal
expected wzz wzz = internalDiagonal
expected _ _ = B.z

-- Matrix certificate for all 15x15 entries. Hence, after real
-- evaluation, ||S||_F²=4 alpha²||E||_F²+40||W||_F².
-- The complete phason block, including the prior four blind modes,
-- has a positive coefficient. This uses independent paired directions,
-- not an invented stiffness applied only to the blind projector.
gramExact : (m n : Mode) → gram m n ≡ expected m n
gramExact exx exx = refl
gramExact exx eyy = refl
gramExact exx ezz = refl
gramExact exx exy = refl
gramExact exx exz = refl
gramExact exx eyz = refl
gramExact exx wxx = refl
gramExact exx wxy = refl
gramExact exx wxz = refl
gramExact exx wyx = refl
gramExact exx wyy = refl
gramExact exx wyz = refl
gramExact exx wzx = refl
gramExact exx wzy = refl
gramExact exx wzz = refl
gramExact eyy exx = refl
gramExact eyy eyy = refl
gramExact eyy ezz = refl
gramExact eyy exy = refl
gramExact eyy exz = refl
gramExact eyy eyz = refl
gramExact eyy wxx = refl
gramExact eyy wxy = refl
gramExact eyy wxz = refl
gramExact eyy wyx = refl
gramExact eyy wyy = refl
gramExact eyy wyz = refl
gramExact eyy wzx = refl
gramExact eyy wzy = refl
gramExact eyy wzz = refl
gramExact ezz exx = refl
gramExact ezz eyy = refl
gramExact ezz ezz = refl
gramExact ezz exy = refl
gramExact ezz exz = refl
gramExact ezz eyz = refl
gramExact ezz wxx = refl
gramExact ezz wxy = refl
gramExact ezz wxz = refl
gramExact ezz wyx = refl
gramExact ezz wyy = refl
gramExact ezz wyz = refl
gramExact ezz wzx = refl
gramExact ezz wzy = refl
gramExact ezz wzz = refl
gramExact exy exx = refl
gramExact exy eyy = refl
gramExact exy ezz = refl
gramExact exy exy = refl
gramExact exy exz = refl
gramExact exy eyz = refl
gramExact exy wxx = refl
gramExact exy wxy = refl
gramExact exy wxz = refl
gramExact exy wyx = refl
gramExact exy wyy = refl
gramExact exy wyz = refl
gramExact exy wzx = refl
gramExact exy wzy = refl
gramExact exy wzz = refl
gramExact exz exx = refl
gramExact exz eyy = refl
gramExact exz ezz = refl
gramExact exz exy = refl
gramExact exz exz = refl
gramExact exz eyz = refl
gramExact exz wxx = refl
gramExact exz wxy = refl
gramExact exz wxz = refl
gramExact exz wyx = refl
gramExact exz wyy = refl
gramExact exz wyz = refl
gramExact exz wzx = refl
gramExact exz wzy = refl
gramExact exz wzz = refl
gramExact eyz exx = refl
gramExact eyz eyy = refl
gramExact eyz ezz = refl
gramExact eyz exy = refl
gramExact eyz exz = refl
gramExact eyz eyz = refl
gramExact eyz wxx = refl
gramExact eyz wxy = refl
gramExact eyz wxz = refl
gramExact eyz wyx = refl
gramExact eyz wyy = refl
gramExact eyz wyz = refl
gramExact eyz wzx = refl
gramExact eyz wzy = refl
gramExact eyz wzz = refl
gramExact wxx exx = refl
gramExact wxx eyy = refl
gramExact wxx ezz = refl
gramExact wxx exy = refl
gramExact wxx exz = refl
gramExact wxx eyz = refl
gramExact wxx wxx = refl
gramExact wxx wxy = refl
gramExact wxx wxz = refl
gramExact wxx wyx = refl
gramExact wxx wyy = refl
gramExact wxx wyz = refl
gramExact wxx wzx = refl
gramExact wxx wzy = refl
gramExact wxx wzz = refl
gramExact wxy exx = refl
gramExact wxy eyy = refl
gramExact wxy ezz = refl
gramExact wxy exy = refl
gramExact wxy exz = refl
gramExact wxy eyz = refl
gramExact wxy wxx = refl
gramExact wxy wxy = refl
gramExact wxy wxz = refl
gramExact wxy wyx = refl
gramExact wxy wyy = refl
gramExact wxy wyz = refl
gramExact wxy wzx = refl
gramExact wxy wzy = refl
gramExact wxy wzz = refl
gramExact wxz exx = refl
gramExact wxz eyy = refl
gramExact wxz ezz = refl
gramExact wxz exy = refl
gramExact wxz exz = refl
gramExact wxz eyz = refl
gramExact wxz wxx = refl
gramExact wxz wxy = refl
gramExact wxz wxz = refl
gramExact wxz wyx = refl
gramExact wxz wyy = refl
gramExact wxz wyz = refl
gramExact wxz wzx = refl
gramExact wxz wzy = refl
gramExact wxz wzz = refl
gramExact wyx exx = refl
gramExact wyx eyy = refl
gramExact wyx ezz = refl
gramExact wyx exy = refl
gramExact wyx exz = refl
gramExact wyx eyz = refl
gramExact wyx wxx = refl
gramExact wyx wxy = refl
gramExact wyx wxz = refl
gramExact wyx wyx = refl
gramExact wyx wyy = refl
gramExact wyx wyz = refl
gramExact wyx wzx = refl
gramExact wyx wzy = refl
gramExact wyx wzz = refl
gramExact wyy exx = refl
gramExact wyy eyy = refl
gramExact wyy ezz = refl
gramExact wyy exy = refl
gramExact wyy exz = refl
gramExact wyy eyz = refl
gramExact wyy wxx = refl
gramExact wyy wxy = refl
gramExact wyy wxz = refl
gramExact wyy wyx = refl
gramExact wyy wyy = refl
gramExact wyy wyz = refl
gramExact wyy wzx = refl
gramExact wyy wzy = refl
gramExact wyy wzz = refl
gramExact wyz exx = refl
gramExact wyz eyy = refl
gramExact wyz ezz = refl
gramExact wyz exy = refl
gramExact wyz exz = refl
gramExact wyz eyz = refl
gramExact wyz wxx = refl
gramExact wyz wxy = refl
gramExact wyz wxz = refl
gramExact wyz wyx = refl
gramExact wyz wyy = refl
gramExact wyz wyz = refl
gramExact wyz wzx = refl
gramExact wyz wzy = refl
gramExact wyz wzz = refl
gramExact wzx exx = refl
gramExact wzx eyy = refl
gramExact wzx ezz = refl
gramExact wzx exy = refl
gramExact wzx exz = refl
gramExact wzx eyz = refl
gramExact wzx wxx = refl
gramExact wzx wxy = refl
gramExact wzx wxz = refl
gramExact wzx wyx = refl
gramExact wzx wyy = refl
gramExact wzx wyz = refl
gramExact wzx wzx = refl
gramExact wzx wzy = refl
gramExact wzx wzz = refl
gramExact wzy exx = refl
gramExact wzy eyy = refl
gramExact wzy ezz = refl
gramExact wzy exy = refl
gramExact wzy exz = refl
gramExact wzy eyz = refl
gramExact wzy wxx = refl
gramExact wzy wxy = refl
gramExact wzy wxz = refl
gramExact wzy wyx = refl
gramExact wzy wyy = refl
gramExact wzy wyz = refl
gramExact wzy wzx = refl
gramExact wzy wzy = refl
gramExact wzy wzz = refl
gramExact wzz exx = refl
gramExact wzz eyy = refl
gramExact wzz ezz = refl
gramExact wzz exy = refl
gramExact wzz exz = refl
gramExact wzz eyz = refl
gramExact wzz wxx = refl
gramExact wzz wxy = refl
gramExact wzz wxz = refl
gramExact wzz wyx = refl
gramExact wzz wyy = refl
gramExact wzz wyz = refl
gramExact wzz wzx = refl
gramExact wzz wzy = refl
gramExact wzz wzz = refl

-- Recover the doubled strain from actual directional extension
-- marks on the original lattice vectors e_i +/- e_j. The inputs
-- are the projected physical and internal displacements.
extension : M3 → M3 → V3 → V3 → P
extension e w a b = A.addP (A.dot a (A.apply e a)) (A.dot b (A.apply w a))

pairPlus pairMinus : Mode → Line → Line → P
pairPlus m i j = extension (eBasis m) (wBasis m)
  (C.addV (A.axis i) (A.axis j)) (C.addV (C.internal i) (C.internal j))
pairMinus m i j = extension (eBasis m) (wBasis m)
  (A.subV (A.axis i) (A.axis j)) (A.subV (C.internal i) (C.internal j))

-- Difference of the two literal paired extension marks = 2 S_ij.
-- Basis-level identities give the whole linear response. For i=j
-- the negative displacement is zero, so this includes the diagonal.
pairDifference : (m : Mode) (i j : Line) →
  A.addP (pairPlus m i j) (A.negP (pairMinus m i j)) ≡
  A.scale (+ 2) (basisStrain m i j)
pairDifference exx l0 l0 = refl
pairDifference exx l0 l1 = refl
pairDifference exx l0 l2 = refl
pairDifference exx l0 l3 = refl
pairDifference exx l0 l4 = refl
pairDifference exx l0 l5 = refl
pairDifference exx l1 l0 = refl
pairDifference exx l1 l1 = refl
pairDifference exx l1 l2 = refl
pairDifference exx l1 l3 = refl
pairDifference exx l1 l4 = refl
pairDifference exx l1 l5 = refl
pairDifference exx l2 l0 = refl
pairDifference exx l2 l1 = refl
pairDifference exx l2 l2 = refl
pairDifference exx l2 l3 = refl
pairDifference exx l2 l4 = refl
pairDifference exx l2 l5 = refl
pairDifference exx l3 l0 = refl
pairDifference exx l3 l1 = refl
pairDifference exx l3 l2 = refl
pairDifference exx l3 l3 = refl
pairDifference exx l3 l4 = refl
pairDifference exx l3 l5 = refl
pairDifference exx l4 l0 = refl
pairDifference exx l4 l1 = refl
pairDifference exx l4 l2 = refl
pairDifference exx l4 l3 = refl
pairDifference exx l4 l4 = refl
pairDifference exx l4 l5 = refl
pairDifference exx l5 l0 = refl
pairDifference exx l5 l1 = refl
pairDifference exx l5 l2 = refl
pairDifference exx l5 l3 = refl
pairDifference exx l5 l4 = refl
pairDifference exx l5 l5 = refl
pairDifference eyy l0 l0 = refl
pairDifference eyy l0 l1 = refl
pairDifference eyy l0 l2 = refl
pairDifference eyy l0 l3 = refl
pairDifference eyy l0 l4 = refl
pairDifference eyy l0 l5 = refl
pairDifference eyy l1 l0 = refl
pairDifference eyy l1 l1 = refl
pairDifference eyy l1 l2 = refl
pairDifference eyy l1 l3 = refl
pairDifference eyy l1 l4 = refl
pairDifference eyy l1 l5 = refl
pairDifference eyy l2 l0 = refl
pairDifference eyy l2 l1 = refl
pairDifference eyy l2 l2 = refl
pairDifference eyy l2 l3 = refl
pairDifference eyy l2 l4 = refl
pairDifference eyy l2 l5 = refl
pairDifference eyy l3 l0 = refl
pairDifference eyy l3 l1 = refl
pairDifference eyy l3 l2 = refl
pairDifference eyy l3 l3 = refl
pairDifference eyy l3 l4 = refl
pairDifference eyy l3 l5 = refl
pairDifference eyy l4 l0 = refl
pairDifference eyy l4 l1 = refl
pairDifference eyy l4 l2 = refl
pairDifference eyy l4 l3 = refl
pairDifference eyy l4 l4 = refl
pairDifference eyy l4 l5 = refl
pairDifference eyy l5 l0 = refl
pairDifference eyy l5 l1 = refl
pairDifference eyy l5 l2 = refl
pairDifference eyy l5 l3 = refl
pairDifference eyy l5 l4 = refl
pairDifference eyy l5 l5 = refl
pairDifference ezz l0 l0 = refl
pairDifference ezz l0 l1 = refl
pairDifference ezz l0 l2 = refl
pairDifference ezz l0 l3 = refl
pairDifference ezz l0 l4 = refl
pairDifference ezz l0 l5 = refl
pairDifference ezz l1 l0 = refl
pairDifference ezz l1 l1 = refl
pairDifference ezz l1 l2 = refl
pairDifference ezz l1 l3 = refl
pairDifference ezz l1 l4 = refl
pairDifference ezz l1 l5 = refl
pairDifference ezz l2 l0 = refl
pairDifference ezz l2 l1 = refl
pairDifference ezz l2 l2 = refl
pairDifference ezz l2 l3 = refl
pairDifference ezz l2 l4 = refl
pairDifference ezz l2 l5 = refl
pairDifference ezz l3 l0 = refl
pairDifference ezz l3 l1 = refl
pairDifference ezz l3 l2 = refl
pairDifference ezz l3 l3 = refl
pairDifference ezz l3 l4 = refl
pairDifference ezz l3 l5 = refl
pairDifference ezz l4 l0 = refl
pairDifference ezz l4 l1 = refl
pairDifference ezz l4 l2 = refl
pairDifference ezz l4 l3 = refl
pairDifference ezz l4 l4 = refl
pairDifference ezz l4 l5 = refl
pairDifference ezz l5 l0 = refl
pairDifference ezz l5 l1 = refl
pairDifference ezz l5 l2 = refl
pairDifference ezz l5 l3 = refl
pairDifference ezz l5 l4 = refl
pairDifference ezz l5 l5 = refl
pairDifference exy l0 l0 = refl
pairDifference exy l0 l1 = refl
pairDifference exy l0 l2 = refl
pairDifference exy l0 l3 = refl
pairDifference exy l0 l4 = refl
pairDifference exy l0 l5 = refl
pairDifference exy l1 l0 = refl
pairDifference exy l1 l1 = refl
pairDifference exy l1 l2 = refl
pairDifference exy l1 l3 = refl
pairDifference exy l1 l4 = refl
pairDifference exy l1 l5 = refl
pairDifference exy l2 l0 = refl
pairDifference exy l2 l1 = refl
pairDifference exy l2 l2 = refl
pairDifference exy l2 l3 = refl
pairDifference exy l2 l4 = refl
pairDifference exy l2 l5 = refl
pairDifference exy l3 l0 = refl
pairDifference exy l3 l1 = refl
pairDifference exy l3 l2 = refl
pairDifference exy l3 l3 = refl
pairDifference exy l3 l4 = refl
pairDifference exy l3 l5 = refl
pairDifference exy l4 l0 = refl
pairDifference exy l4 l1 = refl
pairDifference exy l4 l2 = refl
pairDifference exy l4 l3 = refl
pairDifference exy l4 l4 = refl
pairDifference exy l4 l5 = refl
pairDifference exy l5 l0 = refl
pairDifference exy l5 l1 = refl
pairDifference exy l5 l2 = refl
pairDifference exy l5 l3 = refl
pairDifference exy l5 l4 = refl
pairDifference exy l5 l5 = refl
pairDifference exz l0 l0 = refl
pairDifference exz l0 l1 = refl
pairDifference exz l0 l2 = refl
pairDifference exz l0 l3 = refl
pairDifference exz l0 l4 = refl
pairDifference exz l0 l5 = refl
pairDifference exz l1 l0 = refl
pairDifference exz l1 l1 = refl
pairDifference exz l1 l2 = refl
pairDifference exz l1 l3 = refl
pairDifference exz l1 l4 = refl
pairDifference exz l1 l5 = refl
pairDifference exz l2 l0 = refl
pairDifference exz l2 l1 = refl
pairDifference exz l2 l2 = refl
pairDifference exz l2 l3 = refl
pairDifference exz l2 l4 = refl
pairDifference exz l2 l5 = refl
pairDifference exz l3 l0 = refl
pairDifference exz l3 l1 = refl
pairDifference exz l3 l2 = refl
pairDifference exz l3 l3 = refl
pairDifference exz l3 l4 = refl
pairDifference exz l3 l5 = refl
pairDifference exz l4 l0 = refl
pairDifference exz l4 l1 = refl
pairDifference exz l4 l2 = refl
pairDifference exz l4 l3 = refl
pairDifference exz l4 l4 = refl
pairDifference exz l4 l5 = refl
pairDifference exz l5 l0 = refl
pairDifference exz l5 l1 = refl
pairDifference exz l5 l2 = refl
pairDifference exz l5 l3 = refl
pairDifference exz l5 l4 = refl
pairDifference exz l5 l5 = refl
pairDifference eyz l0 l0 = refl
pairDifference eyz l0 l1 = refl
pairDifference eyz l0 l2 = refl
pairDifference eyz l0 l3 = refl
pairDifference eyz l0 l4 = refl
pairDifference eyz l0 l5 = refl
pairDifference eyz l1 l0 = refl
pairDifference eyz l1 l1 = refl
pairDifference eyz l1 l2 = refl
pairDifference eyz l1 l3 = refl
pairDifference eyz l1 l4 = refl
pairDifference eyz l1 l5 = refl
pairDifference eyz l2 l0 = refl
pairDifference eyz l2 l1 = refl
pairDifference eyz l2 l2 = refl
pairDifference eyz l2 l3 = refl
pairDifference eyz l2 l4 = refl
pairDifference eyz l2 l5 = refl
pairDifference eyz l3 l0 = refl
pairDifference eyz l3 l1 = refl
pairDifference eyz l3 l2 = refl
pairDifference eyz l3 l3 = refl
pairDifference eyz l3 l4 = refl
pairDifference eyz l3 l5 = refl
pairDifference eyz l4 l0 = refl
pairDifference eyz l4 l1 = refl
pairDifference eyz l4 l2 = refl
pairDifference eyz l4 l3 = refl
pairDifference eyz l4 l4 = refl
pairDifference eyz l4 l5 = refl
pairDifference eyz l5 l0 = refl
pairDifference eyz l5 l1 = refl
pairDifference eyz l5 l2 = refl
pairDifference eyz l5 l3 = refl
pairDifference eyz l5 l4 = refl
pairDifference eyz l5 l5 = refl
pairDifference wxx l0 l0 = refl
pairDifference wxx l0 l1 = refl
pairDifference wxx l0 l2 = refl
pairDifference wxx l0 l3 = refl
pairDifference wxx l0 l4 = refl
pairDifference wxx l0 l5 = refl
pairDifference wxx l1 l0 = refl
pairDifference wxx l1 l1 = refl
pairDifference wxx l1 l2 = refl
pairDifference wxx l1 l3 = refl
pairDifference wxx l1 l4 = refl
pairDifference wxx l1 l5 = refl
pairDifference wxx l2 l0 = refl
pairDifference wxx l2 l1 = refl
pairDifference wxx l2 l2 = refl
pairDifference wxx l2 l3 = refl
pairDifference wxx l2 l4 = refl
pairDifference wxx l2 l5 = refl
pairDifference wxx l3 l0 = refl
pairDifference wxx l3 l1 = refl
pairDifference wxx l3 l2 = refl
pairDifference wxx l3 l3 = refl
pairDifference wxx l3 l4 = refl
pairDifference wxx l3 l5 = refl
pairDifference wxx l4 l0 = refl
pairDifference wxx l4 l1 = refl
pairDifference wxx l4 l2 = refl
pairDifference wxx l4 l3 = refl
pairDifference wxx l4 l4 = refl
pairDifference wxx l4 l5 = refl
pairDifference wxx l5 l0 = refl
pairDifference wxx l5 l1 = refl
pairDifference wxx l5 l2 = refl
pairDifference wxx l5 l3 = refl
pairDifference wxx l5 l4 = refl
pairDifference wxx l5 l5 = refl
pairDifference wxy l0 l0 = refl
pairDifference wxy l0 l1 = refl
pairDifference wxy l0 l2 = refl
pairDifference wxy l0 l3 = refl
pairDifference wxy l0 l4 = refl
pairDifference wxy l0 l5 = refl
pairDifference wxy l1 l0 = refl
pairDifference wxy l1 l1 = refl
pairDifference wxy l1 l2 = refl
pairDifference wxy l1 l3 = refl
pairDifference wxy l1 l4 = refl
pairDifference wxy l1 l5 = refl
pairDifference wxy l2 l0 = refl
pairDifference wxy l2 l1 = refl
pairDifference wxy l2 l2 = refl
pairDifference wxy l2 l3 = refl
pairDifference wxy l2 l4 = refl
pairDifference wxy l2 l5 = refl
pairDifference wxy l3 l0 = refl
pairDifference wxy l3 l1 = refl
pairDifference wxy l3 l2 = refl
pairDifference wxy l3 l3 = refl
pairDifference wxy l3 l4 = refl
pairDifference wxy l3 l5 = refl
pairDifference wxy l4 l0 = refl
pairDifference wxy l4 l1 = refl
pairDifference wxy l4 l2 = refl
pairDifference wxy l4 l3 = refl
pairDifference wxy l4 l4 = refl
pairDifference wxy l4 l5 = refl
pairDifference wxy l5 l0 = refl
pairDifference wxy l5 l1 = refl
pairDifference wxy l5 l2 = refl
pairDifference wxy l5 l3 = refl
pairDifference wxy l5 l4 = refl
pairDifference wxy l5 l5 = refl
pairDifference wxz l0 l0 = refl
pairDifference wxz l0 l1 = refl
pairDifference wxz l0 l2 = refl
pairDifference wxz l0 l3 = refl
pairDifference wxz l0 l4 = refl
pairDifference wxz l0 l5 = refl
pairDifference wxz l1 l0 = refl
pairDifference wxz l1 l1 = refl
pairDifference wxz l1 l2 = refl
pairDifference wxz l1 l3 = refl
pairDifference wxz l1 l4 = refl
pairDifference wxz l1 l5 = refl
pairDifference wxz l2 l0 = refl
pairDifference wxz l2 l1 = refl
pairDifference wxz l2 l2 = refl
pairDifference wxz l2 l3 = refl
pairDifference wxz l2 l4 = refl
pairDifference wxz l2 l5 = refl
pairDifference wxz l3 l0 = refl
pairDifference wxz l3 l1 = refl
pairDifference wxz l3 l2 = refl
pairDifference wxz l3 l3 = refl
pairDifference wxz l3 l4 = refl
pairDifference wxz l3 l5 = refl
pairDifference wxz l4 l0 = refl
pairDifference wxz l4 l1 = refl
pairDifference wxz l4 l2 = refl
pairDifference wxz l4 l3 = refl
pairDifference wxz l4 l4 = refl
pairDifference wxz l4 l5 = refl
pairDifference wxz l5 l0 = refl
pairDifference wxz l5 l1 = refl
pairDifference wxz l5 l2 = refl
pairDifference wxz l5 l3 = refl
pairDifference wxz l5 l4 = refl
pairDifference wxz l5 l5 = refl
pairDifference wyx l0 l0 = refl
pairDifference wyx l0 l1 = refl
pairDifference wyx l0 l2 = refl
pairDifference wyx l0 l3 = refl
pairDifference wyx l0 l4 = refl
pairDifference wyx l0 l5 = refl
pairDifference wyx l1 l0 = refl
pairDifference wyx l1 l1 = refl
pairDifference wyx l1 l2 = refl
pairDifference wyx l1 l3 = refl
pairDifference wyx l1 l4 = refl
pairDifference wyx l1 l5 = refl
pairDifference wyx l2 l0 = refl
pairDifference wyx l2 l1 = refl
pairDifference wyx l2 l2 = refl
pairDifference wyx l2 l3 = refl
pairDifference wyx l2 l4 = refl
pairDifference wyx l2 l5 = refl
pairDifference wyx l3 l0 = refl
pairDifference wyx l3 l1 = refl
pairDifference wyx l3 l2 = refl
pairDifference wyx l3 l3 = refl
pairDifference wyx l3 l4 = refl
pairDifference wyx l3 l5 = refl
pairDifference wyx l4 l0 = refl
pairDifference wyx l4 l1 = refl
pairDifference wyx l4 l2 = refl
pairDifference wyx l4 l3 = refl
pairDifference wyx l4 l4 = refl
pairDifference wyx l4 l5 = refl
pairDifference wyx l5 l0 = refl
pairDifference wyx l5 l1 = refl
pairDifference wyx l5 l2 = refl
pairDifference wyx l5 l3 = refl
pairDifference wyx l5 l4 = refl
pairDifference wyx l5 l5 = refl
pairDifference wyy l0 l0 = refl
pairDifference wyy l0 l1 = refl
pairDifference wyy l0 l2 = refl
pairDifference wyy l0 l3 = refl
pairDifference wyy l0 l4 = refl
pairDifference wyy l0 l5 = refl
pairDifference wyy l1 l0 = refl
pairDifference wyy l1 l1 = refl
pairDifference wyy l1 l2 = refl
pairDifference wyy l1 l3 = refl
pairDifference wyy l1 l4 = refl
pairDifference wyy l1 l5 = refl
pairDifference wyy l2 l0 = refl
pairDifference wyy l2 l1 = refl
pairDifference wyy l2 l2 = refl
pairDifference wyy l2 l3 = refl
pairDifference wyy l2 l4 = refl
pairDifference wyy l2 l5 = refl
pairDifference wyy l3 l0 = refl
pairDifference wyy l3 l1 = refl
pairDifference wyy l3 l2 = refl
pairDifference wyy l3 l3 = refl
pairDifference wyy l3 l4 = refl
pairDifference wyy l3 l5 = refl
pairDifference wyy l4 l0 = refl
pairDifference wyy l4 l1 = refl
pairDifference wyy l4 l2 = refl
pairDifference wyy l4 l3 = refl
pairDifference wyy l4 l4 = refl
pairDifference wyy l4 l5 = refl
pairDifference wyy l5 l0 = refl
pairDifference wyy l5 l1 = refl
pairDifference wyy l5 l2 = refl
pairDifference wyy l5 l3 = refl
pairDifference wyy l5 l4 = refl
pairDifference wyy l5 l5 = refl
pairDifference wyz l0 l0 = refl
pairDifference wyz l0 l1 = refl
pairDifference wyz l0 l2 = refl
pairDifference wyz l0 l3 = refl
pairDifference wyz l0 l4 = refl
pairDifference wyz l0 l5 = refl
pairDifference wyz l1 l0 = refl
pairDifference wyz l1 l1 = refl
pairDifference wyz l1 l2 = refl
pairDifference wyz l1 l3 = refl
pairDifference wyz l1 l4 = refl
pairDifference wyz l1 l5 = refl
pairDifference wyz l2 l0 = refl
pairDifference wyz l2 l1 = refl
pairDifference wyz l2 l2 = refl
pairDifference wyz l2 l3 = refl
pairDifference wyz l2 l4 = refl
pairDifference wyz l2 l5 = refl
pairDifference wyz l3 l0 = refl
pairDifference wyz l3 l1 = refl
pairDifference wyz l3 l2 = refl
pairDifference wyz l3 l3 = refl
pairDifference wyz l3 l4 = refl
pairDifference wyz l3 l5 = refl
pairDifference wyz l4 l0 = refl
pairDifference wyz l4 l1 = refl
pairDifference wyz l4 l2 = refl
pairDifference wyz l4 l3 = refl
pairDifference wyz l4 l4 = refl
pairDifference wyz l4 l5 = refl
pairDifference wyz l5 l0 = refl
pairDifference wyz l5 l1 = refl
pairDifference wyz l5 l2 = refl
pairDifference wyz l5 l3 = refl
pairDifference wyz l5 l4 = refl
pairDifference wyz l5 l5 = refl
pairDifference wzx l0 l0 = refl
pairDifference wzx l0 l1 = refl
pairDifference wzx l0 l2 = refl
pairDifference wzx l0 l3 = refl
pairDifference wzx l0 l4 = refl
pairDifference wzx l0 l5 = refl
pairDifference wzx l1 l0 = refl
pairDifference wzx l1 l1 = refl
pairDifference wzx l1 l2 = refl
pairDifference wzx l1 l3 = refl
pairDifference wzx l1 l4 = refl
pairDifference wzx l1 l5 = refl
pairDifference wzx l2 l0 = refl
pairDifference wzx l2 l1 = refl
pairDifference wzx l2 l2 = refl
pairDifference wzx l2 l3 = refl
pairDifference wzx l2 l4 = refl
pairDifference wzx l2 l5 = refl
pairDifference wzx l3 l0 = refl
pairDifference wzx l3 l1 = refl
pairDifference wzx l3 l2 = refl
pairDifference wzx l3 l3 = refl
pairDifference wzx l3 l4 = refl
pairDifference wzx l3 l5 = refl
pairDifference wzx l4 l0 = refl
pairDifference wzx l4 l1 = refl
pairDifference wzx l4 l2 = refl
pairDifference wzx l4 l3 = refl
pairDifference wzx l4 l4 = refl
pairDifference wzx l4 l5 = refl
pairDifference wzx l5 l0 = refl
pairDifference wzx l5 l1 = refl
pairDifference wzx l5 l2 = refl
pairDifference wzx l5 l3 = refl
pairDifference wzx l5 l4 = refl
pairDifference wzx l5 l5 = refl
pairDifference wzy l0 l0 = refl
pairDifference wzy l0 l1 = refl
pairDifference wzy l0 l2 = refl
pairDifference wzy l0 l3 = refl
pairDifference wzy l0 l4 = refl
pairDifference wzy l0 l5 = refl
pairDifference wzy l1 l0 = refl
pairDifference wzy l1 l1 = refl
pairDifference wzy l1 l2 = refl
pairDifference wzy l1 l3 = refl
pairDifference wzy l1 l4 = refl
pairDifference wzy l1 l5 = refl
pairDifference wzy l2 l0 = refl
pairDifference wzy l2 l1 = refl
pairDifference wzy l2 l2 = refl
pairDifference wzy l2 l3 = refl
pairDifference wzy l2 l4 = refl
pairDifference wzy l2 l5 = refl
pairDifference wzy l3 l0 = refl
pairDifference wzy l3 l1 = refl
pairDifference wzy l3 l2 = refl
pairDifference wzy l3 l3 = refl
pairDifference wzy l3 l4 = refl
pairDifference wzy l3 l5 = refl
pairDifference wzy l4 l0 = refl
pairDifference wzy l4 l1 = refl
pairDifference wzy l4 l2 = refl
pairDifference wzy l4 l3 = refl
pairDifference wzy l4 l4 = refl
pairDifference wzy l4 l5 = refl
pairDifference wzy l5 l0 = refl
pairDifference wzy l5 l1 = refl
pairDifference wzy l5 l2 = refl
pairDifference wzy l5 l3 = refl
pairDifference wzy l5 l4 = refl
pairDifference wzy l5 l5 = refl
pairDifference wzz l0 l0 = refl
pairDifference wzz l0 l1 = refl
pairDifference wzz l0 l2 = refl
pairDifference wzz l0 l3 = refl
pairDifference wzz l0 l4 = refl
pairDifference wzz l0 l5 = refl
pairDifference wzz l1 l0 = refl
pairDifference wzz l1 l1 = refl
pairDifference wzz l1 l2 = refl
pairDifference wzz l1 l3 = refl
pairDifference wzz l1 l4 = refl
pairDifference wzz l1 l5 = refl
pairDifference wzz l2 l0 = refl
pairDifference wzz l2 l1 = refl
pairDifference wzz l2 l2 = refl
pairDifference wzz l2 l3 = refl
pairDifference wzz l2 l4 = refl
pairDifference wzz l2 l5 = refl
pairDifference wzz l3 l0 = refl
pairDifference wzz l3 l1 = refl
pairDifference wzz l3 l2 = refl
pairDifference wzz l3 l3 = refl
pairDifference wzz l3 l4 = refl
pairDifference wzz l3 l5 = refl
pairDifference wzz l4 l0 = refl
pairDifference wzz l4 l1 = refl
pairDifference wzz l4 l2 = refl
pairDifference wzz l4 l3 = refl
pairDifference wzz l4 l4 = refl
pairDifference wzz l4 l5 = refl
pairDifference wzz l5 l0 = refl
pairDifference wzz l5 l1 = refl
pairDifference wzz l5 l2 = refl
pairDifference wzz l5 l3 = refl
pairDifference wzz l5 l4 = refl
pairDifference wzz l5 l5 = refl

-- A selected equal-weight interaction of paired extensions is
-- the Frobenius regularizer, with the overall factor four retained.
pairedEnergy : Mode → P
pairedEnergy m = B.sumMark (λ i → B.sumMark (λ j →
  let d = A.addP (pairPlus m i j) (A.negP (pairMinus m i j)) in A.mulP d d))

pairedEnergyExact : (m : Mode) → pairedEnergy m ≡ A.scale (+ 4) (expected m m)
pairedEnergyExact exx = refl
pairedEnergyExact eyy = refl
pairedEnergyExact ezz = refl
pairedEnergyExact exy = refl
pairedEnergyExact exz = refl
pairedEnergyExact eyz = refl
pairedEnergyExact wxx = refl
pairedEnergyExact wxy = refl
pairedEnergyExact wxz = refl
pairedEnergyExact wyx = refl
pairedEnergyExact wyy = refl
pairedEnergyExact wyz = refl
pairedEnergyExact wzx = refl
pairedEnergyExact wzy = refl
pairedEnergyExact wzz = refl

-- These are harmonic strain observables on the parent lattice, not
-- a window-filtered bond inventory. The actual occupancy, coefficients
-- and independent interaction potential remain a physical source cut.


-- The selected strain observations now have literal endpoint
-- realizations in the SAME fixed acceptance window.
actualExtension : Mode → V.Sign → Line → Line → P
actualExtension m s i j =
  extension (eBasis m) (wBasis m)
    (A.subV (W.physical (V.end (V.witness s i j))) (W.physical (V.start (V.witness s i j))))
    (A.subV (W.internal (V.end (V.witness s i j))) (W.internal (V.start (V.witness s i j))))

actualPlus : (m : Mode) (i j : Line) → actualExtension m V.sum i j ≡ pairPlus m i j
actualPlus m i j = cong₂ (extension (eBasis m) (wBasis m))
  (V.physicalDisplacement V.sum i j) (V.internalDisplacement V.sum i j)

actualMinus : (m : Mode) (i j : Line) → actualExtension m V.difference i j ≡ pairMinus m i j
actualMinus m i j = cong₂ (extension (eBasis m) (wBasis m))
  (V.physicalDisplacement V.difference i j) (V.internalDisplacement V.difference i j)
