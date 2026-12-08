module DASHI.Mathematics.CrossPollination.PleccativeBishopPivotRootProducerExact where

-- JMD/DASHI. Actual rational approximation sequence for a nonnegative
-- Bishop pivot, using the original Nat floor-square-root producer.
-- The remaining formal regularity/square proof is the explicit finite
-- rational estimate in roadmap AF, not a new root axiom.

open import Agda.Builtin.Nat using (Nat; zero; suc; _*_; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer.Base as Z using (ℤ; +_; -[1+_]; +≤+)
open import Data.Nat.Base as N using (NonZero; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import Relation.Binary.PropositionalEquality using (subst; sym)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
import Data.Rational.Unnormalised.Properties as QP
import DASHI.Mathematics.NumberTheory.FiniteNatSuccessorFractionExact as Successor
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
scaledFloor (Q.mkℚᵘ n d) mesh = Floor.floorSquareRoot
  (Div._/_ (nonnegativeNumerator n * mesh * mesh) (suc d))

-- At positive precision n, use actual Real.seq at 64*n*n.
-- q is within 1/(64*n*n) of the pivot; mesh=8*n.
-- Error <= 1/(4*n), including clipped near-zero samples.
rootApprox : R.ℝ → Nat → Q.ℚᵘ
rootApprox d zero = Q.0ℚᵘ
rootApprox d (suc n) =
  let m = 8 * suc n
      p = m * m
  in Q._/_ (+ scaledFloor (R.seq d p) m) (8 * suc n)

-- Do not assert regularity by definition. The original
-- BishopRegularRationalApproximationExact.realizeRegularApproximation
-- is the required constructor once the finite cross-bound is lowered.


-- Strict next-square leaf recovered from the original maximal search,
-- rather than assuming its weaker non-strict upper certificate is strict.
strictNext : ∀ t → t N.< suc (Floor.floorSquareRoot t) * suc (Floor.floorSquareRoot t)
strictNext t = NP.≰⇒> (λ nextFits → NP.1+n≰n
  (Floor.floorSquareRootUpToMaximal
    {target = t} {bound = suc t}
    {candidate = suc (Floor.floorSquareRoot t)}
    (s≤s (Floor.floorSquareRootLeTarget t)) nextFits))

divUpperNormal : ∀ q d → d + q * d ≡ suc q * d
divUpperNormal q d = refl

divUpper : ∀ t d → t N.< suc (Div._/_ t (suc d)) * suc d
divUpper t d =
  subst (λ x → x N.< suc (Div._/_ t (suc d)) * suc d)
    (sym (Div.m≡m%n+[m/n]*n t (suc d)))
    (NP.+-monoˡ-< (Div._/_ t (suc d) * suc d) (Div.m%n<n t (suc d)))

-- Literal quotient target k²*den <= numerator*mesh² <
-- (k+1)²*den. Both directions are integer certificates.
floorNatBounds : ∀ p d m →
  let t = p * m * m
      q = Div._/_ t (suc d)
      k = Floor.floorSquareRoot q
  in (k * k * suc d N.≤ t) × (t N.< suc k * suc k * suc d)
floorNatBounds p d m =
  let t = p * m * m
      q = Div._/_ t (suc d)
      k = Floor.floorSquareRoot q
  in NP.≤-trans (NP.*-monoʳ-≤ (suc d) (Floor.floorSquareRootSquareBelow q))
       (Div.m/n*n≤m t (suc d))
     ,
     NP.<-≤-trans (divUpper t d) (NP.*-monoʳ-≤ (suc d) (strictNext q))

clip : Q.ℚᵘ → Q.ℚᵘ
clip (Q.mkℚᵘ n d) = Q.mkℚᵘ (+ nonnegativeNumerator n) d

floorQ : (q : Q.ℚᵘ) (m : Nat) → .{{_ : NonZero m}} → Q.ℚᵘ
floorQ q m = Q._/_ (+ scaledFloor q m) m

floorNN : ∀ q m → .{{_ : NonZero m}} → Q._≤_ Q.0ℚᵘ (floorQ q m)
floorNN q m = Q.*≤* (+≤+ z≤n)

floorLower : ∀ q m → .{{_ : NonZero m}} → Q._≤_ (Q._*_ (floorQ q m) (floorQ q m)) (clip q)
floorLower (Q.mkℚᵘ n d) m = Q.*≤* (+≤+ (proj₁ (floorNatBounds (nonnegativeNumerator n) d m)))

floorUpper : ∀ q m → .{{_ : NonZero m}} →
  Q._≤_ (clip q) (Q._*_ (Q._+_ (floorQ q m) (+ 1 Q./ m)) (Q._+_ (floorQ q m) (+ 1 Q./ m)))
floorUpper (Q.mkℚᵘ n d) m =
  let e = Successor.successorFractionEquivalent (scaledFloor (Q.mkℚᵘ n d) m) m
  in QP.≤-respʳ-≃ (QP.*-cong e e)
    (Q.*≤* (+≤+ (NP.<⇒≤ (proj₂ (floorNatBounds (nonnegativeNumerator n) d m)))))

-- This is the actual rational floor bracket for arbitrary input
-- samples, including negative samples clipped to zero.
