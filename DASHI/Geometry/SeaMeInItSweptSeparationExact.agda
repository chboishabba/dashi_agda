module DASHI.Geometry.SeaMeInItSweptSeparationExact where

open import DASHI.Core.Prelude
import DASHI.Physics.Textile.QuasiStaticTextileLoadTransferExact as Load
import DASHI.Physics.Textile.KineticSlipEvolutionExact as Slip
import DASHI.Physics.Textile.BendingTorsionTextileLawExact as Bend
import DASHI.Physics.Units.MechanicalDimensionExact as Dim
import DASHI.Physics.Textile.TextileMechanicalDimensionExact as TextileDim

-- JMD / DASHI finite support-inequality weld.
-- Prior art: Li, Kaufman, Jiang, Codimensional Incremental Potential
-- Contact (2021), arXiv:2012.04457; Grinspun, Hirani, Desbrun,
-- Schroeder, Discrete Shells (2003), DOI 10.2312/SCA03/062-067.
-- Nat numerators below are an exact ordered finite model, not an
-- implementation of C-IPC or a proof of floating polygon arithmetic.

exchange : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
exchange a b c d =
  trans (+-assoc a b (c + d))
    (trans (cong (a +_) (sym (+-assoc b c d)))
      (trans (cong (λ x → a + (x + d)) (+-comm b c))
        (trans (cong (a +_) (+-assoc c b d))
          (sym (+-assoc a c (b + d))))))

-- Same axis, same endpoint weights. Preserve the actual clearance
-- numerator rather than replace continuous motion by sample admission.
sweptGap :
  (a₀ a₁ b₀ b₁ gap u v : Nat) →
  b₀ + gap ≤ a₀ → b₁ + gap ≤ a₁ →
  (u * b₀ + v * b₁) + (u + v) * gap ≤ u * a₀ + v * a₁
sweptGap a₀ a₁ b₀ b₁ gap u v p q =
  subst (_≤ (u * a₀ + v * a₁))
    (trans (cong₂ _+_ (*-distribˡ-+ u b₀ gap) (*-distribˡ-+ v b₁ gap))
      (trans (exchange (u * b₀) (u * gap) (v * b₁) (v * gap))
        (cong ((u * b₀ + v * b₁) +_) (sym (*-distribʳ-+ gap u v)))))
    (+-mono-≤ (*-mono-≤ ≤-refl p) (*-mono-≤ ≤-refl q))

-- Endpoint clearance on DIFFERENT axes cannot authorize swept contact.
-- A point travelling from 0 to 4 crosses the fixed point 2 at the
-- half interval. Numerator model, denominator 2.
leftEndpointSeparated : 0 + 1 ≤ 2
leftEndpointSeparated = s≤s z≤n

rightEndpointSeparated : 2 + 1 ≤ 4
rightEndpointSeparated = s≤s (s≤s (s≤s z≤n))

midpointCollision : 1 * 0 + 1 * 4 ≡ 1 * 2 + 1 * 2
midpointCollision = refl

-- Reuse existing physical dimension owners. A sliding force capacity is
-- a tension, while bending moment has its own dimension. Neither is a
-- pressure; the new finite shell evaluator requires calibrated coefficients.
frictionDimension : Dim.dimensionless Dim.⊗ᴰ TextileDim.tensionDimension ≡ TextileDim.tensionDimension
frictionDimension = Load.frictionCapacityDimensionallyTyped
kineticDimension : Dim.dimensionless Dim.⊗ᴰ TextileDim.tensionDimension ≡ TextileDim.tensionDimension
kineticDimension = Slip.kineticFrictionDimensionallyTyped
bendingDimension : TextileDim.bendingRigidityDimension Dim.⊗ᴰ TextileDim.curvatureDimension ≡ Bend.momentDimension
bendingDimension = Bend.bendingLawDimensionallyTyped
