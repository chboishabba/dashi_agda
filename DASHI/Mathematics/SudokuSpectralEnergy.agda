module DASHI.Mathematics.SudokuSpectralEnergy where

open import DASHI.Core.Prelude

-- The magnitude of the signed residual in each exact-cover fibre.
-- This receiver consumes the integer (not floating point) energy.
energy : List Nat → Nat
energy [] = 0
energy (r ∷ rs) = r * r + energy rs

data AllZero : List Nat → Set where
  empty : AllZero []
  prepend : ∀ {rs} → AllZero rs → AllZero (0 ∷ rs)

zeroEnergyImpliesZeroResidual : (rs : List Nat) → energy rs ≡ 0 → AllZero rs
zeroEnergyImpliesZeroResidual [] eq = empty
zeroEnergyImpliesZeroResidual (zero ∷ rs) eq =
  prepend (zeroEnergyImpliesZeroResidual rs eq)
zeroEnergyImpliesZeroResidual (suc r ∷ rs) ()

zeroResidualImpliesZeroEnergy : ∀ {rs} → AllZero rs → energy rs ≡ 0
zeroResidualImpliesZeroEnergy empty = refl
zeroResidualImpliesZeroEnergy (prepend p) = zeroResidualImpliesZeroEnergy p

-- Multiplicities from subsets of the six coordinate axes. Let t=n-1.
-- Each exact active subset of size j has (n-1)^j character dimensions.
-- Closed expressions are independently enumerated in the spectral probe.
dimensions : Nat → List Nat
dimensions t =
  (6 * t * t * t + 11 * t * t * t * t +
   6 * t * t * t * t * t + t * t * t * t * t * t) ∷
  (7 * t * t + 12 * t * t * t + 4 * t * t * t * t) ∷
  (2 * t + 7 * t * t + 2 * t * t * t) ∷
  (4 * t + t * t) ∷
  1 ∷ []

fourByFour : dimensions 1 ≡ 24 ∷ 23 ∷ 11 ∷ 5 ∷ 1 ∷ []
fourByFour = refl

nineByNine : dimensions 2 ≡ 480 ∷ 188 ∷ 48 ∷ 12 ∷ 1 ∷ []
nineByNine = refl

sixteenBySixteen : dimensions 3 ≡ 3240 ∷ 711 ∷ 123 ∷ 21 ∷ 1 ∷ []
sixteenBySixteen = refl

-- Full-carrier tensor projection/Parseval theorem is proved in the companion
-- mathematical note, not yet translated into a kernel-checked finite sum
-- / inner product theorem. The closed dimensions are numerical receivers,
-- not a formal proof of the general Fourier correspondence.
