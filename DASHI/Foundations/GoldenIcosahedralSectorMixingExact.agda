module DASHI.Foundations.GoldenIcosahedralSectorMixingExact where

-- A5 action on the five-dimensional traceless tensor sector is not the
-- direct sum of two and three invariant A5 representations. The 2+3
-- decomposition of the coordinate frame refers to the cubic chart.
-- Use the original golden matrix R2 = 2R, not an independent rotation.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (+_; -[1+_])
open import Data.Empty using (⊥)
import DASHI.Foundations.IcosahedralSO3RestrictionJ0To35Exact as G
import DASHI.Foundations.GoldenIcosahedralAxisActionExact as A
open A using (M3; P; vec; matrix)

diagonalProbe : M3
diagonalProbe =
  matrix (vec G.phiOne G.phiZero G.phiZero)
    (vec G.phiZero (G.phi-int (-[1+ 0 ]) (+ 0)) G.phiZero)
    (vec G.phiZero G.phiZero G.phiZero)

xy : M3 → P
xy (matrix (vec _ v _) _ _) = v

isTraceless : A.trace diagonalProbe ≡ G.phiZero
isTraceless = refl

startsDiagonal : xy diagonalProbe ≡ G.phiZero
startsDiagonal = refl

rotated : M3
rotated = A.product A.R2 (A.product diagonalProbe (A.transpose A.R2))

rotatedXY : xy rotated ≡ G.phi-int (-[1+ 1 ]) (+ 1)
rotatedXY = refl

rotatedNonzero : xy rotated ≡ G.phiZero → ⊥
rotatedNonzero ()

-- Trace remains zero, despite mixing the cubic diagonal and
-- off-diagonal sectors. The factor four is the stored numerator.
traceStillZero : A.trace rotated ≡ G.phiZero
traceStillZero = refl

-- If a candidate exact symmetry law asserted that every diagonal
-- traceless tensor stayed diagonal under this actual generator, this
-- single original-matrix witness would refute it.
diagonalSectorNotInvariant :
  ((q : M3) → A.trace q ≡ G.phiZero → xy q ≡ G.phiZero →
    xy (A.product A.R2 (A.product q (A.transpose A.R2))) ≡ G.phiZero) → ⊥
diagonalSectorNotInvariant invariant =
  rotatedNonzero (invariant diagonalProbe isTraceless startsDiagonal)
