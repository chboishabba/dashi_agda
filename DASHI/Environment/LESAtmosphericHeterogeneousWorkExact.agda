module DASHI.Environment.LESAtmosphericHeterogeneousWorkExact where

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import DASHI.Physics.Common.CoarseDynamicsCommutatorExact as Coarse
import DASHI.Programmes.RTXQuantitativeRefinementExact as RTX

-- Scalar local elimination identity. Matrix lifting requires summing the
-- same original support, not treating the scalar product as a matrix proof.
local-correction : ∀ a g y d z b →
  a * y ≡ b → a * g ≡ 1ℚ →
  a * (y - g * d * z) + d * z ≡ b
local-correction a g y d z b ay ag =
  trans (solve (a ∷ g ∷ y ∷ d ∷ z ∷ []))
    (trans (cong₂ _+_ ay (cong (λ x → (1ℚ - x) * (d * z)) ag))
      (solve (b ∷ d ∷ z ∷ [])))

-- Two-coordinate midpoint equation residuals. Summed curl pairing cancels
-- on the compatible complex; no positive-definiteness certificate is implied.
work-residual : ∀ m h s e en b bn j →
  m * (en * en - e * e) + (bn * bn - b * b)
    + (en + e) * j + h * s * (en + e) * (en + e)
  ≡ (en + e) * (m * (en - e) + j + h * s * (en + e) - h * (b + bn))
    + (bn + b) * (bn - b + h * (en + e))
work-residual m h s e en b bn j =
  solve (m ∷ h ∷ s ∷ e ∷ en ∷ b ∷ bn ∷ j ∷ [])

-- A dielectric revision at fixed displacement preserves Gauss, but changes
-- field storage by signed material work, not by passive conductivity heat.
revision-work : ∀ m mn e en → m * e ≡ mn * en →
  mn * en * en - m * e * e ≡ (m * e) * (en - e)
revision-work m mn e en same =
  trans (cong (λ x → x * en - m * e * e) (sym same))
    (solve (m ∷ e ∷ en ∷ []))

-- Actual omitted conductivity contribution in the midpoint source term.
omitted-conduction : ∀ dt s admitted e →
  dt * s * e - dt * admitted * e ≡ dt * (s - admitted) * e
omitted-conduction dt s admitted e = solve (dt ∷ s ∷ admitted ∷ e ∷ [])

open Coarse using (DefectControlledSquare; neutralResidualImpliesExactAt) public
open RTX using (QuantitativeRefinementInterface; iteratedRefinementWithinDepthBudget) public
-- Global SPD, weighted norm contraction, matrix support lifting, and outward
-- rounding still require formal acceptance. No postulates or closure claims.
