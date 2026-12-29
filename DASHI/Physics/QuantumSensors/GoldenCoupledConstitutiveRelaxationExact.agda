module DASHI.Physics.QuantumSensors.GoldenCoupledConstitutiveRelaxationExact where

-- The common five-dimensional mark sector of the actual six golden
-- phonon and phason frames has a scalar two-block constitutive Hessian.
-- All coefficients here are rational model inputs, not measured moduli.
-- This is the exact Schur relaxation / stability / covariance algebra
-- of that sector, not an identification of quasicrystal and diamond.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; -_)
import Data.Rational.Properties as R
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym; subst)
import DASHI.Physics.YangMills.BalabanRationalLDLCertificate as LDL
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Physics.QuantumSensors.NVCollectiveThermalComplianceExact as T

record Moduli : Set where
  constructor moduli
  field
    phonon coupling phason : ℚ
open Moduli public

determinant : Moduli → ℚ
determinant (moduli a g b) = a * b - H.square g

-- Twice the scalar energy, with a common load on each sector.
energy : Moduli → ℚ → ℚ → ℚ
energy (moduli a g b) e w = a * H.square e + H.two * g * e * w + b * H.square w

forceE forceW : Moduli → ℚ → ℚ → ℚ
forceE (moduli a g b) e w = a * e + g * w
forceW (moduli a g b) e w = g * e + b * w

-- Denominator-cleared Schur identity: no unlicensed inverse.
squareCompletion : (m : Moduli) (e w : ℚ) →
  phason m * energy m e w ≡
  H.square (forceW m e w) + determinant m * H.square e
squareCompletion (moduli a g b) e w = solve (a ∷ g ∷ b ∷ e ∷ w ∷ [])

relaxedEnergy : (m : Moduli) (e w : ℚ) → forceW m e w ≡ 0ℚ →
  phason m * energy m e w ≡ determinant m * H.square e
relaxedEnergy m e w stationary =
  trans (squareCompletion m e w)
    (trans (cong (λ f → H.square f + determinant m * H.square e) stationary)
      (solve (determinant m ∷ e ∷ [])))

relaxationDifference : (m : Moduli) (e w v : ℚ) → forceW m e w ≡ 0ℚ →
  energy m e v - energy m e w ≡ phason m * H.square (v - w)
relaxationDifference (moduli a g b) e w v stationary =
  trans (solveGap a g b e w v)
    (trans (cong (λ f → b * H.square (v - w) + H.two * (v - w) * f) stationary)
      (solve (b ∷ v ∷ w ∷ [])))
  where
  solveGap : (a g b e w v : ℚ) →
    energy (moduli a g b) e v - energy (moduli a g b) e w ≡
      b * H.square (v - w) + H.two * (v - w) * (g * e + b * w)
  solveGap a g b e w v = solve (a ∷ g ∷ b ∷ e ∷ w ∷ v ∷ [])

relaxationNonnegative : (m : Moduli) (e w v : ℚ) →
  0ℚ ≤ phason m → forceW m e w ≡ 0ℚ →
  0ℚ ≤ energy m e v - energy m e w
relaxationNonnegative m e w v bNN stationary =
  subst (0ℚ ≤_) (sym (relaxationDifference m e w v stationary))
    (R.0≤*0≤ bNN (LDL.squareNonnegative (v - w)))

clearedStable : (m : Moduli) (e w : ℚ) →
  0ℚ ≤ determinant m → 0ℚ ≤ phason m * energy m e w
clearedStable m e w dNN =
  subst (0ℚ ≤_) (sym (squareCompletion m e w))
    (subst (λ z → z ≤ H.square (forceW m e w) + determinant m * H.square e)
      (R.+-identityˡ 0ℚ)
      (R.+-mono-≤ (LDL.squareNonnegative (forceW m e w))
        (R.0≤*0≤ dNN (LDL.squareNonnegative e))))

-- Six matched bond extensions: a shared spring k and independent
-- baseline regularizers a0,b0. The full stiffness is derived by
-- expanding the selected bond energy, not by choosing its cross
-- coefficient independently.
springModuli : ℚ → ℚ → ℚ → Moduli
springModuli k a0 b0 = moduli (k + a0) k (k + b0)

springExact : (k a0 b0 e w : ℚ) →
  energy (springModuli k a0 b0) e w ≡
  k * H.square (e + w) + a0 * H.square e + b0 * H.square w
springExact k a0 b0 e w = solve (k ∷ a0 ∷ b0 ∷ e ∷ w ∷ [])

springDeterminant : (k a0 b0 : ℚ) →
  determinant (springModuli k a0 b0) ≡ k * (a0 + b0) + a0 * b0
springDeterminant k a0 b0 = solve (k ∷ a0 ∷ b0 ∷ [])

-- Critical negative control: if the only interaction is the six-bond
-- extension energy, a phason relaxation can cancel every matched
-- phonon mark. Isotropic sensing by itself is not material rigidity.
unregularizedCancel : (k e : ℚ) →
  energy (springModuli k 0ℚ 0ℚ) e (- e) ≡ 0ℚ
unregularizedCancel k e = solve (k ∷ e ∷ [])

unregularizedDeterminant : (k : ℚ) →
  determinant (springModuli k 0ℚ 0ℚ) ≡ 0ℚ
unregularizedDeterminant k = solve (k ∷ [])

-- Reuse the actual previous NV collective thermal coefficients; the
-- physical-coordinate stiffness changes by the source orientation
-- coefficient and must pass the same coupled determinant test.
thermalDiagonal thermalOff : (a c t g b : ℚ) → Moduli
thermalDiagonal a c t g b = moduli (T.diagStiffness a c t) g b
thermalOff a c t g b = moduli (T.offStiffness a c t) g b

thermalGap : (a c t g b : ℚ) →
  determinant (thermalDiagonal a c t g b) - determinant (thermalOff a c t g b) ≡
  b * (c * H.two * ((H.square t - t - 1ℚ) * (H.square t + t - 1ℚ)))
thermalGap a c t g b =
  trans (solve (T.diagStiffness a c t ∷ T.offStiffness a c t ∷ g ∷ b ∷ []))
    (cong (b *_) (T.anisotropyGap a c t))

-- Overdamped dissipative step in the SAME energy, not an externally
-- selected Gibbs measure. E is twice energy; h multiplies its half
-- gradient. This gives the exact discrete work balance.
stepE stepW : Moduli → ℚ → ℚ → ℚ → ℚ
stepE m h e w = e - h * forceE m e w
stepW m h e w = w - h * forceW m e w

dissipationBalance : (m : Moduli) (h e w : ℚ) →
  energy m e w - energy m (stepE m h e w) (stepW m h e w) ≡
  H.two * h * (H.square (forceE m e w) + H.square (forceW m e w)) -
    H.square h * energy m (forceE m e w) (forceW m e w)
dissipationBalance (moduli a g b) h e w = solve (a ∷ g ∷ b ∷ h ∷ e ∷ w ∷ [])

-- Inverse covariance / susceptibility numerator from the same Hessian.
-- A positive equilibrium temperature multiplies the inverse in the
-- classical harmonic Gibbs model. Absolute noise and optical readout
-- coefficients are not determined by this algebra.
inverseE inverseW : Moduli → ℚ → ℚ → ℚ
inverseE (moduli a g b) f s = b * f - g * s
inverseW (moduli a g b) f s = a * s - g * f

inverseForceE : (m : Moduli) (f s : ℚ) →
  forceE m (inverseE m f s) (inverseW m f s) ≡ determinant m * f
inverseForceE (moduli a g b) f s = solve (a ∷ g ∷ b ∷ f ∷ s ∷ [])

inverseForceW : (m : Moduli) (f s : ℚ) →
  forceW m (inverseE m f s) (inverseW m f s) ≡ determinant m * s
inverseForceW (moduli a g b) f s = solve (a ∷ g ∷ b ∷ f ∷ s ∷ [])
