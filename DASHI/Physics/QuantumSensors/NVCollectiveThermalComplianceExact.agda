module DASHI.Physics.QuantumSensors.NVCollectiveThermalComplianceExact where

-- Classical finite-dimensional Duhamel susceptibility of the original
-- Cartesian axial spin-one source, with Q the existing NV Tensor5.
-- x=beta D, w=exp(-x), Z=1+2w. Rational algebra is independent of
-- the analytic exponential. This module implements the coefficient
-- algebra; the Duhamel integral and real exponential are not axiomatized.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer using (+_)
import Data.Rational as Rat
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Physics.QuantumSensors.NVQuadraticThermalActionExact as T

half six five twentyFive : ℚ
half = (+ 1) Rat./ 2
six = (+ 6) Rat./ 1
five = (+ 5) Rat./ 1
twentyFive = (+ 25) Rat./ 1

partition : ℚ → ℚ
partition w = 1ℚ + H.two * w

-- D*[g]Z = -x(1-w)q.
first : ℚ → ℚ → ℚ → ℚ
first x w q = - (x * (1ℚ - w) * q)

-- D²*[g²]Z: degenerate and nondegenerate spectral blocks.
-- n unit: q=n^T Q n, r=n^T Q² n, k=Tr(Q²).
second : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ
second x w k r q =
  half * H.square x * ((1ℚ + w) * H.square q + w * (k - H.two * r)) +
  x * (1ℚ - w) * (r - H.square q)

-- 2 D Z² [g²]F multiplied by x, avoiding both reciprocal premises.
raw : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ
raw x w k r q =
  H.square (first x w q) - H.two * partition w * second x w k r q

constantCoeff : ℚ → ℚ → ℚ
constantCoeff x w = - (x * w * partition w)

secondMomentCoeff : ℚ → ℚ → ℚ
secondMomentCoeff x w =
  H.two * x * w * partition w - H.two * (1ℚ - w) * partition w

fourthMomentCoeff : ℚ → ℚ → ℚ
fourthMomentCoeff x w =
  H.two * (1ℚ - w) * partition w - x * w * (five + w)

clearedSusceptibility : (x w k r q : ℚ) →
  raw x w k r q ≡ x *
    (constantCoeff x w * k + secondMomentCoeff x w * r +
      fourthMomentCoeff x w * H.square q)
clearedSusceptibility x w k r q = solve (x ∷ w ∷ k ∷ r ∷ q ∷ [])

-- e=exp(x). Multiplying the orientation coefficient by e² gives
-- 2(e²+e-2)-x(5e+1). The analytic positivity for x>0 follows
-- by its exponential series: zero coefficients n=0,1,2;
-- n! coefficient 2^(n+1)+2-5n >0 for n>=3.
-- Here the algebra uses an exact supplied w*e=1.
exponentialNumerator : ℚ → ℚ → ℚ
exponentialNumerator x e = H.two * (H.square e + e - H.two) - x * (five * e + 1ℚ)

exponentialWeld : (x w e : ℚ) → w * e ≡ 1ℚ →
  H.square e * fourthMomentCoeff x w ≡ exponentialNumerator x e
exponentialWeld x w e reciprocal =
  trans (expand x w e)
    (finish x e (w * e) reciprocal)
  where
  expand : (x w e : ℚ) →
    H.square e * fourthMomentCoeff x w ≡
    H.two * (H.square e + e * (w * e) - H.two * H.square (w * e)) -
      x * (five * e * (w * e) + H.square (w * e))
  expand x w e = solve (x ∷ w ∷ e ∷ [])
  finish : (x e a : ℚ) → a ≡ 1ℚ →
    H.two * (H.square e + e * a - H.two * H.square a) -
      x * (five * e * a + H.square a) ≡ exponentialNumerator x e
  finish x e .1ℚ refl = solve (x ∷ e ∷ [])

-- Literal source six directions, no new frame. Their second moments
-- are isotropic for every t before any golden-ratio condition.
sixSecond : H.Tensor5 → ℚ → ℚ
sixSecond Q t =
  T.qSquareAlong Q (T.axis 1ℚ t 0ℚ) +
  T.qSquareAlong Q (T.axis (- 1ℚ) t 0ℚ) +
  T.qSquareAlong Q (T.axis 0ℚ 1ℚ t) +
  T.qSquareAlong Q (T.axis 0ℚ (- 1ℚ) t) +
  T.qSquareAlong Q (T.axis t 0ℚ 1ℚ) +
  T.qSquareAlong Q (T.axis t 0ℚ (- 1ℚ))

sixSecondExact : (Q : H.Tensor5) (t : ℚ) →
  sixSecond Q t ≡ H.two * (1ℚ + H.square t) * T.q2 Q
sixSecondExact (H.tensor a b d e f) t =
  solve (a ∷ b ∷ d ∷ e ∷ f ∷ t ∷ [])

sixFirst : H.Tensor5 → ℚ → ℚ
sixFirst Q t =
  T.q Q (T.axis 1ℚ t 0ℚ) + T.q Q (T.axis (- 1ℚ) t 0ℚ) +
  T.q Q (T.axis 0ℚ 1ℚ t) + T.q Q (T.axis 0ℚ (- 1ℚ) t) +
  T.q Q (T.axis t 0ℚ 1ℚ) + T.q Q (T.axis t 0ℚ (- 1ℚ))

sixFirstZero : (Q : H.Tensor5) (t : ℚ) → sixFirst Q t ≡ 0ℚ
sixFirstZero (H.tensor a b d e f) t =
  solve (a ∷ b ∷ d ∷ e ∷ f ∷ t ∷ [])

-- Unit-axis coefficient multiplied by (1+t²)². The entire second
-- moment contribution is geometry independent after normalization.
collective : ℚ → ℚ → H.Tensor5 → ℚ → ℚ
collective x w Q t =
  constantCoeff x w * six * H.square (1ℚ + H.square t) * T.q2 Q +
  secondMomentCoeff x w * (1ℚ + H.square t) * sixSecond Q t +
  fourthMomentCoeff x w * H.sixEnergy Q t

collectiveSplit : (x w : ℚ) (Q : H.Tensor5) (t : ℚ) →
  collective x w Q t ≡
  constantCoeff x w * six * H.square (1ℚ + H.square t) * T.q2 Q +
  secondMomentCoeff x w * (1ℚ + H.square t) *
    (H.two * (1ℚ + H.square t) * T.q2 Q) +
  fourthMomentCoeff x w *
    (H.diagWeight t * H.diagonalEnergy Q + H.offWeight t * H.offEnergy Q)
collectiveSplit x w Q t rewrite sixSecondExact Q t | H.sixEnergySplit Q t = refl

-- Shared elastic perturbation coordinate Q, with isotropic baseline
-- stiffness a and source-derived frame coefficient c.
-- Eigenvalues of its stiffness (common denominator s²) are d,d,o,o,o.
diagStiffness offStiffness : ℚ → ℚ → ℚ → ℚ
diagStiffness a c t = a * H.square (1ℚ + H.square t) + c * H.diagWeight t
offStiffness a c t = a * H.square (1ℚ + H.square t) + c * H.offWeight t

fixedTrace : (a c t : ℚ) →
  H.two * diagStiffness a c t + H.three * offStiffness a c t ≡
  (five * a + H.four * c) * H.square (1ℚ + H.square t)
fixedTrace a c t = solve (a ∷ c ∷ t ∷ [])

-- For positive stiffness d,o, the compliance trace is 2/d+3/o.
-- Compare with 25/(2d+3o) using the exact cleared difference.
-- This is a force-controlled collective load criterion, not a claim
-- that the unconstrained material free energy itself is minimized.
complianceGap : (d o : ℚ) →
  (H.two * o + H.three * d) * (H.two * d + H.three * o) -
    twentyFive * d * o ≡ six * H.square (d - o)
complianceGap d o = solve (d ∷ o ∷ [])

anisotropyGap : (a c t : ℚ) →
  diagStiffness a c t - offStiffness a c t ≡
  c * H.two * ((H.square t - t - 1ℚ) * (H.square t + t - 1ℚ))
anisotropyGap a c t = solve (a ∷ c ∷ t ∷ [])

-- The exact scalar load-relaxation identity for a positive stiffness k
-- and chosen displacement satisfying k*u=f. It compares the actual
-- elastic energy with that at the relaxed displacement, without an
-- independent guessed inverse or square-root normalization.
elastic : ℚ → ℚ → ℚ → ℚ
elastic k f u = half * k * H.square u - f * u

relaxationGap : (k f u v : ℚ) → k * u ≡ f →
  elastic k f v - elastic k f u ≡ half * k * H.square (v - u)
relaxationGap k f u v hu =
  trans (cong (λ q → elastic k q v - elastic k q u) (sym hu))
    (solve (k ∷ u ∷ v ∷ []))
