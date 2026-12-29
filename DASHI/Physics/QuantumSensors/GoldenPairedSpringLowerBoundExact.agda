module DASHI.Physics.QuantumSensors.GoldenPairedSpringLowerBoundExact where

-- The paired DIFFERENCE energy from the existing geometry need not
-- itself be a microscopic spring. Ordinary positive springs on both
-- admitted displacements dominate it by an elementary exact identity.
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_)
open import Data.Rational.Tactic.RingSolver using (solve)
import Data.Rational.Properties as R
open import Relation.Binary.PropositionalEquality using (subst; sym; trans)
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Physics.YangMills.BalabanRationalLDLCertificate as LDL
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Agda.Builtin.Equality using (refl)

-- Explicit rational comparison reduces on the original literal two.
twoNN : 0ℚ ≤ H.two
twoNN with R._≤?_ 0ℚ H.two
... | yes p = p
... | no n = ⊥-elim (n (R.<⇒≤ (R.positive⁻¹ H.two)))

gap : (x y : ℚ) →
  H.two * (H.square x + H.square y) - H.square (x - y) ≡ H.square (x + y)
gap x y = solve (x ∷ y ∷ [])

weightedGap : (k l x y : ℚ) →
  H.two * (k * H.square x + l * H.square y) - l * H.square (x - y) ≡
  H.two * (k - l) * H.square x + l * H.square (x + y)
weightedGap k l x y = solve (k ∷ l ∷ x ∷ y ∷ [])

weightedGapNonnegative : (k l x y : ℚ) →
  0ℚ ≤ l → 0ℚ ≤ k - l →
  0ℚ ≤ H.two * (k * H.square x + l * H.square y) - l * H.square (x - y)
weightedGapNonnegative k l x y lNN gapNN =
  subst (0ℚ ≤_) (sym (weightedGap k l x y))
    (subst (λ z → z ≤ H.two * (k - l) * H.square x + l * H.square (x + y))
      (R.+-identityˡ 0ℚ)
      (R.+-mono-≤
        (R.0≤*0≤ (R.0≤*0≤ twoNN gapNN) (LDL.squareNonnegative x))
        (R.0≤*0≤ lNN (LDL.squareNonnegative (x + y)))))

-- Universal minimum-weight comparison, allowing different coefficients
-- on both actual paired bonds and retaining their excess energy.
commonWeightGap : (k l m x y : ℚ) →
  H.two * (k * H.square x + l * H.square y) - m * H.square (x - y) ≡
  H.two * (k - m) * H.square x + H.two * (l - m) * H.square y +
    m * H.square (x + y)
commonWeightGap k l m x y = solve (k ∷ l ∷ m ∷ x ∷ y ∷ [])
