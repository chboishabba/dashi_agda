module DASHI.Programmes.RTXTwoCellOperatorInstanceExact where

-- Literal two-cell linear transfer on the existing weighted averaging
-- carrier. Classical linear algebra / Mallat multiresolution; original
-- DASHI WeightedCoarseFineOrthogonalExact and CoarseDynamicsCommutatorExact
-- retain ownership of the averaging and residual-square machinery.
-- This is an operator instance, not a general physical scene theorem.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; ½; _+_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import DASHI.Analysis.NormalizedFibreAveragingExact as N
import DASHI.Analysis.WeightedCoarseFineOrthogonalExact as W
import DASHI.Physics.Common.CoarseDynamicsCommutatorExact as C

module F = W.WeightedFibreSystem {Base = ⊤}

fieldOf : ℚ × ℚ → F.FineObservable
fieldOf (x , y) (tt , N.leftFibre) = x
fieldOf (x , y) (tt , N.rightFibre) = y

restrict : ℚ × ℚ → ℚ
restrict x = F.average (fieldOf x) tt

fineStep : ℚ → ℚ → ℚ → ℚ → ℚ × ℚ → ℚ × ℚ
fineStep a b c d (x , y) = (a * x + b * y) , (c * x + d * y)

coarseStep : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ
coarseStep a b c d x = (½ * (a + b + c + d)) * x

-- Column imbalance is the coupling of hidden contrast into the output mean.
defect : ℚ → ℚ → ℚ → ℚ → ℚ × ℚ → ℚ
defect a b c d (x , y) =
  (½ * ((a + c) - (b + d))) * (½ * (x - y))

actualSquare : ∀ a b c d x →
  restrict (fineStep a b c d x) ≡
  coarseStep a b c d (restrict x) + defect a b c d x
actualSquare a b c d (x , y) = solve-∀

neutralActs : ∀ (x : ℚ) → x + 0ℚ ≡ x
neutralActs x = solve-∀

-- Concrete reuse of the existing defect-controlled square, including the
-- exact criterion for dropping this defect at an admitted state.
transferSquare : ℚ → ℚ → ℚ → ℚ → C.DefectControlledSquare
transferSquare a b c d = C.defectControlledSquare
  (ℚ × ℚ) ℚ ℚ restrict (fineStep a b c d)
  (coarseStep a b c d) (defect a b c d)
  (λ r x → x + r) 0ℚ neutralActs (actualSquare a b c d)

uniformSourceDefect : ∀ a b c d x →
  defect a b c d (x , x) ≡ 0ℚ
uniformSourceDefect a b c d x = solve-∀

uniformSourceCommutes : ∀ a b c d x →
  restrict (fineStep a b c d (x , x)) ≡
  coarseStep a b c d (restrict (x , x))
uniformSourceCommutes a b c d x =
  C.neutralResidualImpliesExactAt (transferSquare a b c d)
    (x , x) (uniformSourceDefect a b c d x)

-- Already-owned average/pullback identity, not a new lift formalism.
liftRestricts : ∀ (x : ℚ) → restrict (x , x) ≡ x
liftRestricts x = F.averagePullback tt (λ _ → x)
