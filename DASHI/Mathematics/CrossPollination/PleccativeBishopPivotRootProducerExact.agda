module DASHI.Mathematics.CrossPollination.PleccativeBishopPivotRootProducerExact where

-- JMD/DASHI. Actual rational approximation sequence for a nonnegative
-- Bishop pivot, using the original Nat floor-square-root producer.
-- The remaining formal regularity/square proof is the explicit finite
-- rational estimate in roadmap AF, not a new root axiom.

open import Agda.Builtin.Nat using (Nat; zero; suc; _*_)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Nat.DivMod as Div
import Data.Rational.Unnormalised as Q
import Real as R
import DASHI.Mathematics.NumberTheory.FiniteNatFloorSquareRootExact as Floor

nonnegativeNumerator : ℤ → Nat
nonnegativeNumerator (+ n) = n
nonnegativeNumerator (-[1+ n ]) = zero

-- floor(sqrt(max(0,q))*mesh), calculated by an integer floor
-- quotient before the already-owned floorSquareRoot.
scaledFloor : Q.ℚᵘ → Nat → Nat
scaledFloor q mesh with Q.↧ₙ q
... | zero = zero
... | suc k = Floor.floorSquareRoot
  (Div._/_ (nonnegativeNumerator (Q.↥ q) * mesh * mesh) (suc k))

-- At positive precision n, use actual Real.seq at 64*n*n.
-- q is within 1/(64*n*n) of the pivot; mesh=8*n.
-- Error <= 1/(4*n), including clipped near-zero samples.
rootApprox : R.ℝ → Nat → Q.ℚᵘ
rootApprox d zero = Q.0ℚᵘ
rootApprox d (suc n) =
  let m = 8 * suc n
      p = 64 * suc n * suc n
  in Q._/_ (+ scaledFloor (R.seq d p) m) (8 * suc n)

-- The zero denominator branch is defensive only: the original
-- unnormalised rational carrier has a positive denominator.
-- Do not assert regularity by definition. The original
-- BishopRegularRationalApproximationExact.realizeRegularApproximation
-- is the required constructor once the finite cross-bound is lowered.
