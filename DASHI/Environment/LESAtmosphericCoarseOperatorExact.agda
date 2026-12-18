module DASHI.Environment.LESAtmosphericCoarseOperatorExact where

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 1ℚ; _+_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; trans)
import DASHI.Physics.Common.CoarseDynamicsCommutatorExact as Coarse
import DASHI.Programmes.RTXQuantitativeRefinementExact as RTX

-- Identity-Hodge rectangular Maxwell: division-cleared midpoint blocks.
denom : ℚ → ℚ
denom a = 1ℚ + a * a

eNum : ℚ → ℚ → ℚ → ℚ → ℚ
eNum a e b j = (1ℚ - a * a) * e + (a + a) * b - j

bNum : ℚ → ℚ → ℚ → ℚ → ℚ
bNum a e b j = (1ℚ - a * a) * b - (a + a) * e + a * j

forced-work : ∀ a e b j →
  eNum a e b j * eNum a e b j + bNum a e b j * bNum a e b j
  - denom a * denom a * (e * e + b * b)
  ≡ (1ℚ - (1ℚ + 1ℚ)) * denom a * (denom a * e + eNum a e b j) * j
forced-work a e b j = solve (a ∷ e ∷ b ∷ j ∷ [])

-- Summation by parts: extend the finite weighted sum by one signed impulse.
abel-extend : ∀ r s first last next power tail →
  (1ℚ - r) * s ≡ last - power * first + tail →
  (1ℚ - r) * (r * s + next)
  ≡ next - (r * power) * first + (r * tail + r * (last - next))
abel-extend r s first last next power tail ih =
  trans (solve (r ∷ s ∷ next ∷ []))
    (trans (cong (λ x → r * x + (1ℚ - r) * next) ih)
      (solve (r ∷ first ∷ last ∷ next ∷ power ∷ tail ∷ [])))

hat : ℚ → ℚ → ℚ → ℚ
hat t a b = (1ℚ - t) * a + t * b

hat-gradient : ∀ t h a b →
  hat (t + h) a b - hat t a b ≡ h * (b - a)
hat-gradient t h a b = solve (t ∷ h ∷ a ∷ b ∷ [])

-- Tensor-product cochain prolongation: local curl of interpolated edge
-- integrals, with inverse refinement factor h, scales by h squared.
local-curl : ∀ t u h bottom top left right →
  h * hat t bottom top + h * hat (u + h) left right
  - h * hat (t + h) bottom top - h * hat u left right
  ≡ h * h * (bottom + right - top - left)
local-curl t u h bottom top left right =
  solve (t ∷ u ∷ h ∷ bottom ∷ top ∷ left ∷ right ∷ [])

-- Existing generic owners retain exact-square and budget composition.
open Coarse using (DefectControlledSquare; neutralResidualImpliesExactAt) public
open RTX using (QuantitativeRefinementInterface; iteratedRefinementWithinDepthBudget) public

-- Global tensor enumeration, complex unit-modulus bound, physical Hodge,
-- outward rounding and native correspondence remain separately unpaid.
