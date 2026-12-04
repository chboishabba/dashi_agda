{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.YMClayAveragedAxialGaussianDepthExact where

-- Arithmetic fragment of the actual averaged axial Schur formula.
-- x is the reciprocal square of the cumulative block factor.
-- Reuse the rational ring convention of BalabanYM4RGCommonBudgetClosureExact.
-- The Fourier/alias and analytic source proofs are in the accompanying note;
-- this file does not assert an interacting RG invariant or mass gap.

open import Agda.Builtin.Equality using (_≡_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 1ℚ; _/_; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring

axialInverseCorrection : ℚ → ℚ
axialInverseCorrection x = (+ 1 / 6) * (1ℚ - x)

nestedAxialInverseCorrection :
  ∀ x y →
  axialInverseCorrection (x * y)
  ≡ axialInverseCorrection y + y * axialInverseCorrection x
nestedAxialInverseCorrection x y = Ring.solve-∀ x y

axialTaylorFourth : ℚ → ℚ
axialTaylorFourth x = (+ 1 / 12) * (1ℚ - (+ 2 / 1) * x)

axialTaylorFromInverseCorrection :
  ∀ x →
  axialTaylorFourth x ≡ axialInverseCorrection x - (+ 1 / 12)
axialTaylorFromInverseCorrection x = Ring.solve-∀ x


-- All-depth curvature trace on the actual averaged quotient: x = L^-4.
-- The analytic geometric proof identifies the mean conditional variance.
-- This arithmetic only concerns the normalized projector trace, not
-- a physical interacting variance or a source-free beta coefficient.
curvatureTraceMean : ℚ → ℚ
curvatureTraceMean x = (+ 1 / 2) * (1ℚ - x)

curvatureTraceIncrement : ℚ → ℚ → ℚ
curvatureTraceIncrement x y = x * curvatureTraceMean y

curvatureTraceComposition :
  ∀ x y →
  curvatureTraceMean (x * y)
    ≡ curvatureTraceMean x + curvatureTraceIncrement x y
curvatureTraceComposition x y = Ring.solve-∀ x y

directWilsonTrace : ℚ → ℚ → ℚ → ℚ
directWilsonTrace ca cr x =
  (+ 1 / 48) * (ca - (+ 6 / 1) * cr) * (1ℚ - x)

directWilsonTraceComposition :
  ∀ ca cr x y →
  directWilsonTrace ca cr (x * y)
    ≡ directWilsonTrace ca cr x + x * directWilsonTrace ca cr y
directWilsonTraceComposition ca cr x y = Ring.solve-∀ ca cr x y


-- Axial one-loop marginal transport in dimension four.  The actual
-- quotient source proof removes the high physical alias through order two
-- and the regular Ward identity removes the longitudinal aliases.
-- This arithmetic is the surviving normalization, not a beta sign.
dyadicMarginalTransport : ℚ → ℚ
dyadicMarginalTransport gamma =
  (+ 16 / 1) * ((+ 1 / 2) * (+ 1 / 2)) *
    ((+ 1 / 2) * (+ 1 / 2)) * gamma

dyadicMarginalTransportExact : ∀ gamma →
  dyadicMarginalTransport gamma ≡ gamma
dyadicMarginalTransportExact gamma = Ring.solve-∀ gamma

adjacentMarginalAddition : ∀ old shell →
  dyadicMarginalTransport old + shell ≡ old + shell
adjacentMarginalAddition old shell = Ring.solve-∀ old shell
