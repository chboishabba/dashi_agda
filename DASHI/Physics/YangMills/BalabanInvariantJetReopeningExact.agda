{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanInvariantJetReopeningExact where

-- Finite scalar algebra of the variational residual and polarized source jets.
-- The actual matrix Galerkin and compact integral proof is in P.86.
-- No Hilbert-space, nonperturbative, or kernel acceptance claim.
open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring
open import DASHI.Physics.YangMills.CompactLieProofLevel using (ProofLevel; conditional)

-- Stationary energy defect after substituting b = h*x.
energyResidual :
  ∀ h x y →
  h * x * x - (h * x * y + h * x * y - h * y * y)
  ≡ h * (x - y) * (x - y)
energyResidual = Ring.solve-∀

-- Once the constant and linear solve jets agree, their difference
-- begins at degree two. Squaring starts at degree four.
firstJetResidual :
  ∀ h x0 x1 x2 y2 t →
  h * ((x0 + x1 * t + x2 * t * t) -
       (x0 + x1 * t + y2 * t * t))
    * ((x0 + x1 * t + x2 * t * t) -
       (x0 + x1 * t + y2 * t * t))
  ≡ h * (x2 - y2) * (x2 - y2) * t * t * t * t
firstJetResidual = Ring.solve-∀

-- Classical source scaling cancels from action minus logarithmic
-- coupling derivative, retaining the order-one quantum term.
couplingDifference :
  ∀ beta classical quantum remainder dR dimHalf logBeta →
  (beta * classical + dimHalf * logBeta + quantum + remainder)
    - (beta * classical + dimHalf + dR)
  ≡ quantum + dimHalf * logBeta - dimHalf + remainder - dR
couplingDifference = Ring.solve-∀

invariantJetReopeningLevel : ProofLevel
invariantJetReopeningLevel = conditional
