{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanFiniteHorizontalTransportExact where

-- Finite rational identities for P.81. The compact Haar path,
-- conditional Fisher estimate and physical limit remain analytic obligations.
-- Source-written proof bodies, pending independent Agda kernel acceptance.
open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring
open import DASHI.Physics.YangMills.CompactLieProofLevel using (ProofLevel; conditional)

-- Twice the scalar quadratic reference energy; no division or inverse needed.
energy : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ
energy H B D v q = H * v * v + B * v * q + B * v * q + D * q * q

-- The mixed relative response is the residual of the Schur equation B = H*h.
finiteDisplacementResidual :
  ∀ H B D h v q t →
  energy H B D (v - h * t) (q + t) - energy H B D v q
  ≡ (B - H * h) * v * t + (B - H * h) * v * t
    + (D - B * h) * q * t + (D - B * h) * q * t
    + (H * h * h - B * h - B * h + D) * t * t
finiteDisplacementResidual = Ring.solve-∀

-- Once the exact horizontal direction is used, the increment is independent
-- of the relative variable, even for finite displacement.
alignedDisplacement :
  ∀ H h D v q t →
  energy H (H * h) D (v - h * t) (q + t)
    - energy H (H * h) D v q
  ≡ (D - H * h * h) * ((q + t) * (q + t) - q * q)
alignedDisplacement = Ring.solve-∀

-- Finite two-component squared Cauchy-Schwarz residual (Lagrange identity).
-- The full Hilbert-space integral argument is in the accompanying proof.
pathCauchySchwarzResidual :
  ∀ x y u v →
  (x * x + y * y) * (u * u + v * v)
    - (x * u + y * v) * (x * u + y * v)
  ≡ (x * v - y * u) * (x * v - y * u)
pathCauchySchwarzResidual = Ring.solve-∀

-- Centering the score cancels every additive retained-only term.
centeredScoreShift :
  ∀ score mean constant →
  (score + constant) - (mean + constant) ≡ score - mean
centeredScoreShift = Ring.solve-∀

finiteHorizontalTransportLevel : ProofLevel
finiteHorizontalTransportLevel = conditional
