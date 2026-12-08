{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanHorizontalLikelihoodResponseExact where

-- Finite rational identities used by the full compact conditional likelihood
-- proof. No analytic or kernel acceptance receipt is inferred from the tests.
open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_; 1ℚ)
import Data.Rational.Tactic.RingSolver as Ring
open import DASHI.Physics.YangMills.CompactLieProofLevel using (ProofLevel; conditional)

-- Subtracting a base conditional mean leaves the same response whenever
-- both laws are normalized. Here massDifference is the total signed mass.
centeredResponse :
  ∀ old new mean massDifference →
  (new - old) - mean * massDifference
  ≡ new - (old + mean * massDifference)
centeredResponse = Ring.solve-∀

-- Pointwise two-state weighted Cauchy–Schwarz residual; arbitrary rational
-- weights, with nonnegativity supplied separately by the probability law.
weightedTwoStateResidual :
  ∀ p q x y u v →
  (p * x * x + q * y * y) * (p * u * u + q * v * v)
    - (p * x * u + q * y * v) * (p * x * u + q * y * v)
  ≡ p * q * (x * v - y * u) * (x * v - y * u)
weightedTwoStateResidual = Ring.solve-∀

-- Exact covariance drift from base-centered marks. Base means are zero;
-- the shifted means need not vanish. The drift product must be retained.
covarianceResponse :
  ∀ baseCross crossDrift meanDriftF meanDriftG →
  (baseCross + crossDrift - meanDriftF * meanDriftG) - baseCross
  ≡ crossDrift - meanDriftF * meanDriftG
covarianceResponse = Ring.solve-∀

-- Conditional fourth central moment reconstructed from fourth cumulant
-- and the three pair partitions (written separately for attribution).
fourthCentralMoment :
  ∀ fourth second →
  fourth + second * second + second * second + second * second
  ≡ fourth + (1ℚ + 1ℚ + 1ℚ) * second * second
fourthCentralMoment = Ring.solve-∀

horizontalLikelihoodResponseLevel : ProofLevel
horizontalLikelihoodResponseLevel = conditional
