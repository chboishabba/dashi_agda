module DASHI.Physics.YangMills.YMClayChebyshevWindowExact where

-- P.55: scalar positive-increment recurrence outside [-1,1].
-- Source written; no kernel run or physical spectral gap claimed.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as QP
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Physics.YangMills.BalabanYM4CubicCouplingDriftTelescopeExact as C

increment : ℚ → ℚ → ℚ → ℚ
increment u t d = d + (u + u) * t

step : ℚ → ℚ → ℚ → ℚ
step u t d = t + increment u t d

stepIdentity : ∀ u t d →
  step u t d ≡ (1ℚ + u) * (t + t) - (t - d)
stepIdentity u t d = Ring.solve-∀ u t d

sumNN : ∀ {x y : ℚ} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x + y
sumNN xNN yNN =
  C.transport-≤ (QP.+-identityˡ 0ℚ) refl (QP.+-mono-≤ xNN yNN)

incrementNN : ∀ {u t d : ℚ} →
  0ℚ ≤ u → 0ℚ ≤ t → 0ℚ ≤ d → 0ℚ ≤ increment u t d
incrementNN uNN tNN dNN =
  sumNN dNN (C.mul-nonNeg (sumNN uNN uNN) tNN)

stepMonotone : ∀ {u t d : ℚ} →
  0ℚ ≤ u → 0ℚ ≤ t → 0ℚ ≤ d → t ≤ step u t d
stepMonotone {t = t} uNN tNN dNN =
  C.transport-≤ (QP.+-identityʳ t) refl
    (QP.+-mono-≤ QP.≤-refl (incrementNN uNN tNN dNN))

-- State n stores T_(n+1)(1+u) and T_(n+1)-T_n.
orbit : ℚ → Nat → ℚ × ℚ
orbit u zero = (1ℚ + u) , u
orbit u (suc n) =
  let t = proj₁ (orbit u n)
      d = proj₂ (orbit u n)
  in step u t d , increment u t d

orbitNN : ∀ u → 0ℚ ≤ u → ∀ n →
  (0ℚ ≤ proj₁ (orbit u n)) × (0ℚ ≤ proj₂ (orbit u n))
orbitNN u uNN zero = sumNN (QP.nonNegative⁻¹ 1ℚ) uNN , uNN
orbitNN u uNN (suc n) with orbitNN u uNN n
... | tNN , dNN =
  sumNN tNN (incrementNN uNN tNN dNN) ,
  incrementNN uNN tNN dNN

orbitMonotone : ∀ u → 0ℚ ≤ u → ∀ n →
  proj₁ (orbit u n) ≤ proj₁ (orbit u (suc n))
orbitMonotone u uNN n with orbitNN u uNN n
... | tNN , dNN = stepMonotone uNN tNN dNN
