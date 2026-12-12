module DASHI.Physics.YangMills.YMClayPeriodicTimeDifferenceExact where

-- P.51: rational scalar algebra underlying the original periodic marked
-- time difference. No continuous spectral theorem or physical gap claimed.
-- Source written; Agda kernel acceptance pending.
open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
import Data.Rational.Tactic.RingSolver as Ring
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)
import DASHI.Physics.YangMills.BalabanYM4CubicCouplingDriftTelescopeExact as C

pairDifference : ℚ → ℚ → ℚ → ℚ → ℚ
pairDifference a u v w =
  a * (u + (u * v) * w) - a * (u * v + u * w)

factorization : ∀ a u v w →
  pairDifference a u v w ≡ ((a * u) * (1ℚ - v)) * (1ℚ - w)
factorization a u v w = Ring.solve-∀ a u v w

pairNonnegative : ∀ a u v w →
  0ℚ ≤ a → 0ℚ ≤ u → 0ℚ ≤ 1ℚ - v → 0ℚ ≤ 1ℚ - w →
  0ℚ ≤ pairDifference a u v w
pairNonnegative a u v w aNN uNN vNN wNN =
  subst (λ x → 0ℚ ≤ x) (sym (factorization a u v w))
    (C.mul-nonNeg (C.mul-nonNeg (C.mul-nonNeg aNN uNN) vNN) wNN)

-- h is the shorter remaining mirror arc's transfer factor. The positive
-- difference contracts by at least the forward shift factor v.
nextBelowScaled : ∀ a u v w h →
  0ℚ ≤ a → 0ℚ ≤ u → 0ℚ ≤ v → 0ℚ ≤ 1ℚ - v →
  1ℚ - h ≤ 1ℚ - w →
  pairDifference a (u * v) v h ≤ v * pairDifference a u v w
nextBelowScaled a u v w h aNN uNN vNN gapNN mirror =
  C.transport-≤
    (sym (factorization a (u * v) v h))
    (trans (Ring.solve-∀ a u v w)
      (cong (λ x → v * x) (sym (factorization a u v w))))
    (C.scaleˡ-nonNeg
      (C.mul-nonNeg (C.mul-nonNeg aNN (C.mul-nonNeg uNN vNN)) gapNN)
      mirror)
