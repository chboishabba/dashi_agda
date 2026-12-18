{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanWeightedEnergyCurrentExact where

-- Finite algebra only; analytic conditional estimates and kernel
-- acceptance are separate obligations.
open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring
open import DASHI.Physics.YangMills.CompactLieProofLevel using (ProofLevel; conditional)

-- Two plaquette derivative contributions; finite sums iterate this
-- identity. The positive Jacobian term compensates the negative sign
-- in the chart action. The Casimir discrepancy d is retained.
weightedEnergySplit :
  ∀ (u v j w₀ w₁ wᵢ c d : ℚ) →
  c * (w₀ * u + w₁ * v) + d
  ≡ c * wᵢ * (u + v - j)
    + (c * ((w₀ - wᵢ) * u + (w₁ - wᵢ) * v + wᵢ * j) + d)
weightedEnergySplit = Ring.solve-∀

-- Zero-sum subtraction on two coefficients: the constant weighted
-- component is separated, never silently set to zero.
weightDifference :
  ∀ (w₀ w₁ wᵢ u v : ℚ) →
  w₀ * u + w₁ * v - wᵢ * (u + v)
  ≡ (w₀ - wᵢ) * u + (w₁ - wᵢ) * v
weightDifference = Ring.solve-∀

weightedEnergyCurrentLevel : ProofLevel
weightedEnergyCurrentLevel = conditional
