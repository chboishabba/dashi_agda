module DASHI.Physics.QuantumSensors.GoldenRelaxedSelectionExact where

-- Same six-axis thermal stiffness and same matched phason constitutive
-- Hessian. Keep the common geometry denominator (1+t²)²: comparing
-- unnormalised stiffness across shapes is not a physical comparison.
-- b,g are held FIXED in the normalised common five-sector coordinates.
-- A material with geometry-dependent b,g must use the full Hessian.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as R
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; subst; sym; trans)
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Physics.QuantumSensors.NVCollectiveThermalComplianceExact as T
import DASHI.Physics.QuantumSensors.GoldenCoupledConstitutiveRelaxationExact as M
import DASHI.Physics.YangMills.BalabanRationalLDLCertificate as LDL

den : ℚ → ℚ
den t = H.square (1ℚ + H.square t)

-- D/(b den), O/(b den) are the physical relaxed eigenvalues
-- provided b>0; D,O retain the original 2+3 multiplicities.
D O : (a c t g b : ℚ) → ℚ
D a c t g b = b * T.diagStiffness a c t - H.square g * den t
O a c t g b = b * T.offStiffness a c t - H.square g * den t

traceNumerator : (a c g b : ℚ) → ℚ
traceNumerator a c g b = b * (T.five * a + H.four * c) - T.five * H.square g

relaxedTrace : (a c t g b : ℚ) →
  H.two * D a c t g b + H.three * O a c t g b ≡
  den t * traceNumerator a c g b
relaxedTrace a c t g b =
  trans (expand a c t g b)
    (trans (cong (λ z → b * z - T.five * H.square g * den t)
      (T.fixedTrace a c t))
      (solve (b ∷ a ∷ c ∷ g ∷ den t ∷ [])))
  where
  expand : (a c t g b : ℚ) →
    H.two * D a c t g b + H.three * O a c t g b ≡
    b * (H.two * T.diagStiffness a c t + H.three * T.offStiffness a c t) -
      T.five * H.square g * den t
  expand a c t g b = solve (a ∷ c ∷ t ∷ g ∷ b ∷ [])

relaxedGap : (a c t g b : ℚ) →
  D a c t g b - O a c t g b ≡
  b * (c * H.two * ((H.square t - t - 1ℚ) * (H.square t + t - 1ℚ)))
relaxedGap a c t g b =
  trans (expand a c t g b) (cong (b *_) (T.anisotropyGap a c t))
  where
  expand : (a c t g b : ℚ) →
    D a c t g b - O a c t g b ≡
      b * (T.diagStiffness a c t - T.offStiffness a c t)
  expand a c t g b = solve (a ∷ c ∷ t ∷ g ∷ b ∷ [])

-- Cleared difference in compliance from its fixed-trace lower bound.
-- To divide by D*O*(2D+3O) requires both relaxed moduli positive.
relaxedComplianceGap : (a c t g b : ℚ) →
  (H.two * O a c t g b + H.three * D a c t g b) *
    (H.two * D a c t g b + H.three * O a c t g b) -
    T.twentyFive * D a c t g b * O a c t g b ≡
  T.six * H.square (D a c t g b - O a c t g b)
relaxedComplianceGap a c t g b =
  T.complianceGap (D a c t g b) (O a c t g b)

-- Pointwise algebraic max-min gap. Whichever mode is weaker,
-- the weighted mean exceeds it by the appropriate multiplicity.
weakDiagonalGap : (d o : ℚ) →
  H.two * d + H.three * o - T.five * d ≡ H.three * (o - d)
weakDiagonalGap d o = solve (d ∷ o ∷ [])

weakOffGap : (d o : ℚ) →
  H.two * d + H.three * o - T.five * o ≡ H.two * (d - o)
weakOffGap d o = solve (d ∷ o ∷ [])

-- Coupling softens the common trace by 5g²/b, and can destabilise
-- a previously positive bare material. A balanced bare frame is
-- insufficient if the common relaxed trace is nonpositive.
balancedDiagonal : (a c t g b : ℚ) →
  D a c t g b ≡ O a c t g b →
  T.five * D a c t g b ≡ den t * traceNumerator a c g b
balancedDiagonal a c t g b eq =
  trans (expand (D a c t g b))
    (trans (cong (λ o → H.two * D a c t g b + H.three * o) eq)
      (relaxedTrace a c t g b))
  where
  expand : (d : ℚ) → T.five * d ≡ H.two * d + H.three * d
  expand d = solve (d ∷ [])

-- Dissipation of the same selected coupled Hessian.
-- The orthogonal complement in the trace bound is another exact
-- quadratic with swapped moduli and negated cross term.
norm2 : ℚ → ℚ → ℚ
norm2 e w = H.square e + H.square w

traceK : M.Moduli → ℚ
traceK m = M.phonon m + M.phason m

complement : M.Moduli → ℚ → ℚ → ℚ
complement m e w = M.energy m w (0ℚ - e)

traceSplit : (m : M.Moduli) (e w : ℚ) →
  traceK m * norm2 e w ≡ M.energy m e w + complement m e w
traceSplit (M.moduli a g b) e w = solve (a ∷ g ∷ b ∷ e ∷ w ∷ [])

addNN : ∀ {x y : ℚ} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x + y
addNN {x} {y} px py = subst (λ z → z ≤ x + y)
  (R.+-identityˡ 0ℚ) (R.+-mono-≤ px py)

normNN : (e w : ℚ) → 0ℚ ≤ norm2 e w
normNN e w = addNN (LDL.squareNonnegative e) (LDL.squareNonnegative w)

fE fW : M.Moduli → ℚ → ℚ → ℚ
fE = M.forceE
fW = M.forceW

decrease : M.Moduli → ℚ → ℚ → ℚ → ℚ
decrease m h e w =
  M.energy m e w - M.energy m (M.stepE m h e w) (M.stepW m h e w)

clearedDissipation : (m : M.Moduli) (h e w : ℚ) →
  M.phason m * decrease m h e w ≡
    h * ((H.two - h * traceK m) * M.phason m * norm2 (fE m e w) (fW m e w) +
      h * (M.phason m * complement m (fE m e w) (fW m e w)))
clearedDissipation (M.moduli a g b) h e w =
  solve (a ∷ g ∷ b ∷ h ∷ e ∷ w ∷ [])

-- For b>0 the cleared inequality implies ordinary decrease.
-- With h >=0, h*traceK <=2 and det(K)>=0 this uses no guessed
-- spectral gap and no Gibbs representation of the update.
clearedDecreaseNonnegative : (m : M.Moduli) (h e w : ℚ) →
  0ℚ ≤ M.phason m → 0ℚ ≤ M.determinant m →
  0ℚ ≤ h → 0ℚ ≤ H.two - h * traceK m →
  0ℚ ≤ M.phason m * decrease m h e w
clearedDecreaseNonnegative m h e w bNN detNN hNN slackNN =
  subst (0ℚ ≤_) (sym (clearedDissipation m h e w))
    (R.0≤*0≤ hNN (addNN
      (R.0≤*0≤ (R.0≤*0≤ slackNN bNN) (normNN (fE m e w) (fW m e w)))
      (R.0≤*0≤ hNN
        (M.clearedStable m (fW m e w) (0ℚ - fE m e w) detNN))))
