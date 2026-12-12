module DASHI.Mathematics.Complexity.MatrixActionDeferredProductExact where

-- Paper9 endpoint lifetime and ordered composition donor. The existing
-- coordinate theorem already discharges this optimization: when the
-- actual consumer asks for an action, do not materialize the product.
open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational using (ℚ)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicTreeGaugeCanonicalFreeBasisExact as F
import DASHI.Physics.YangMills.BalabanClayGate4FiniteCoordinateMatrixEquivalenceExact as M
import DASHI.Physics.YangMills.BalabanClayGate4FiniteCoordinateMatrixCompositionExact as C
import DASHI.Mathematics.Complexity.FiniteCoordinateLPDualGapExact as Q
import DASHI.Mathematics.Complexity.RecursiveStrassenCoordinateExact as R
import DASHI.Mathematics.Complexity.StrassenEndpointBlockExact as S
open import Agda.Builtin.Nat using (Nat)

action : ∀ {n} → M.FiniteMatrix ℚ n → F.Vec ℚ n → F.Vec ℚ n
action = M.matrixAction Q.algebra

deferredAction : ∀ {n} → M.FiniteMatrix ℚ n → M.FiniteMatrix ℚ n →
  F.Vec ℚ n → F.Vec ℚ n
deferredAction a b v = action a (action b v)

deferredCorrect : ∀ {n} (a b : M.FiniteMatrix ℚ n) v →
  deferredAction a b v ≡ action (C.multiplyMatrix Q.laws a b) v
deferredCorrect a b v = sym (C.matrixProductActsAsComposition Q.laws a b v)

strassenActionCorrect : ∀ k (a b : R.Mat (R.size k)) v →
  deferredAction a b v ≡ action (R.rankSeven k a b) v
strassenActionCorrect k a b v =
  trans (deferredCorrect a b v)
    (cong (λ m → action m v) (sym (S.rankSevenCorrect k a b)))

-- The original matrix is still recoverable if explicitly requested.
-- These action equalities do not imply every consumer can drop all
-- matrix entries; native execution, memory and cost require receipts.
