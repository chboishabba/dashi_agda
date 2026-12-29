module DASHI.Physics.YangMills.YMClaySU3ProductHaarBallIterationExact where

------------------------------------------------------------------------
-- Purely algebraic product-Haar iteration for a future SU(3) one-link
-- chart-ball lower bound.
--
-- This module deliberately does not construct a chart, a Jacobian, or a
-- one-link Haar-volume estimate.  The product factorization is an explicit
-- same-object hypothesis because `AdmittedHaarProduct` does not assert it for
-- arbitrary indicators.  In particular, this surface does not identify any
-- `ballInd` or `ballMass` that a downstream source may use.
--
-- DASHI owns the induction below; no external theorem is being reconstructed.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (subst; sym)

open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; 1ℝ; _≤ℝ_; _*ℝ_; oneNonnegative; mulNonnegative; mulMonotoneNonnegative;
   ≤ℝ-trans; ≤ℝ-refl)
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieAnalyticPackage as Analytic
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Product

------------------------------------------------------------------------
-- The real natural power used by the exact equivalent lower bound.
------------------------------------------------------------------------

realPow : ℝ → Nat → ℝ
realPow x zero = 1ℝ
realPow x (suc n) = x *ℝ realPow x n

realPowNonnegative : ∀ {x : ℝ} → 0ℝ ≤ℝ x → ∀ n → 0ℝ ≤ℝ realPow x n
realPowNonnegative 0≤x zero = oneNonnegative
realPowNonnegative 0≤x (suc n) =
  mulNonnegative 0≤x (realPowNonnegative 0≤x n)

realPowMonotone : ∀ {x y : ℝ} →
  0ℝ ≤ℝ x → x ≤ℝ y → 0ℝ ≤ℝ y →
  ∀ n → realPow x n ≤ℝ realPow y n
realPowMonotone 0≤x x≤y 0≤y zero = ≤ℝ-refl
realPowMonotone 0≤x x≤y 0≤y (suc n) =
  mulMonotoneNonnegative
    0≤x x≤y
    (realPowNonnegative 0≤x n)
    (realPowMonotone 0≤x x≤y 0≤y n)

------------------------------------------------------------------------
-- Product-Haar iteration.
------------------------------------------------------------------------

module Iteration
    {Link : Set} {groupHere : Core.Group Link}
    (haar : Analytic.NormalizedHaarTheory groupHere)
  where

  module H = Product.AdmittedHaarProduct haar

  -- The lower-bound expression is the exact equivalent
  -- (c0 * r^8)^k.  A future consumer may additionally rewrite it to
  -- c0^k * r^(8*k) once it supplies the corresponding elementary power law.
  lowerPower : ℝ → ℝ → Nat → ℝ
  lowerPower c0 r k = realPow (c0 *ℝ realPow r 8) k

  productChartBallLowerBound :
    ∀ {n : Nat}
      (chartBallIndicator : Vec Link n → ℝ)
      (productEvidence : H.ProductAdmitted n chartBallIndicator)
      (oneLinkIndicator : Link → ℝ)
      (oneLinkEvidence : Analytic.Integrable haar oneLinkIndicator)
      (c0 r : ℝ)
      (factorization :
        H.admittedIntegral n chartBallIndicator productEvidence ≡
          realPow (Analytic.integral haar oneLinkIndicator oneLinkEvidence) n)
      (oneLinkMassNonnegative :
        0ℝ ≤ℝ Analytic.integral haar oneLinkIndicator oneLinkEvidence)
      (oneLinkLower :
        c0 *ℝ realPow r 8 ≤ℝ
          Analytic.integral haar oneLinkIndicator oneLinkEvidence)
      (lowerNonnegative : 0ℝ ≤ℝ c0 *ℝ realPow r 8) →
      lowerPower c0 r n ≤ℝ
        H.admittedIntegral n chartBallIndicator productEvidence
  productChartBallLowerBound {n = n} chartBallIndicator productEvidence
      oneLinkIndicator oneLinkEvidence c0 r factorization
      oneLinkMassNonnegative oneLinkLower lowerNonnegative =
    subst
      (λ value → lowerPower c0 r n ≤ℝ value)
      (sym factorization)
      (realPowMonotone lowerNonnegative oneLinkLower
        oneLinkMassNonnegative n)
