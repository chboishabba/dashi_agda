module DASHI.Mathematics.Complexity.FiniteLPCertificateAlternativesExact where

-- Classical LP alternatives (Farkas, Fourier-Motzkin, weak duality).
-- Original source matrix and existing coordinate proof owner retained.
-- Soundness of certificates, not a formal verification of the native
-- elimination producer or its totality/resource bounds.
open import Data.Rational using (ℚ; 0ℚ; _*_; _≤_; _<_)
open import Data.Empty using (⊥)
open import Data.Product using (_,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (subst; sym)
import Data.Rational.Properties as RP
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicTreeGaugeCanonicalFreeBasisExact as F
import DASHI.Physics.YangMills.BalabanClayGate4FiniteCoordinateMatrixEquivalenceExact as M
import DASHI.Mathematics.Complexity.FiniteCoordinateLPDualGapExact as L

zeroLeft : ∀ {n} (x : F.Vec ℚ n) →
  L.dot (M.zeroVec L.algebra n) x ≡ 0ℚ
zeroLeft F.vnil = refl
zeroLeft (x F.v∷ xs)
  rewrite L.mulZeroL x | zeroLeft xs = refl

zeroRight : ∀ {n} (x : F.Vec ℚ n) →
  L.dot x (M.zeroVec L.algebra n) ≡ 0ℚ
zeroRight F.vnil = refl
zeroRight (x F.v∷ xs)
  rewrite L.mulZeroR x | zeroRight xs = refl

-- y >= 0, A^T y >= 0, b^T y < 0, with no source replacement.
record InfeasibleCertificate {m n}
  (A : F.Vec (F.Vec ℚ n) m) (b : F.Vec ℚ m) : Set where
  field
    multiplier : F.Vec ℚ m
    nonnegativeAdjoint : L.DualFeasible A (M.zeroVec L.algebra n) multiplier
    negativeBound : L.dot multiplier b < 0ℚ

infeasibleSound : ∀ {m n} {A : F.Vec (F.Vec ℚ n) m}
  {b : F.Vec ℚ m} → InfeasibleCertificate A b →
  ∀ x → L.PrimalFeasible A b x → ⊥
infeasibleSound {A = A} {b = b} cert x p =
  RP.<-irrefl refl
    (RP.<-≤-trans (InfeasibleCertificate.negativeBound cert)
      (subst (_≤ L.dot (InfeasibleCertificate.multiplier cert) b)
        (zeroLeft x)
        (L.weakDuality A x _ (InfeasibleCertificate.multiplier cert) b p
          (InfeasibleCertificate.nonnegativeAdjoint cert))))

record ImprovingRay {m n}
  (A : F.Vec (F.Vec ℚ n) m) (c : F.Vec ℚ n) : Set where
  field
    direction : F.Vec ℚ n
    recession : L.PrimalFeasible A (M.zeroVec L.algebra m) direction
    improvement : 0ℚ < L.dot c direction

-- No dual feasible upper bound can coexist with an improving ray.
-- A base feasible point plus this ray is the native unbounded outcome.
-- The explicit arbitrary-scalar feasible-path theorem is a separate cut.
rayExcludesDual : ∀ {m n} {A : F.Vec (F.Vec ℚ n) m} {c : F.Vec ℚ n} →
  ImprovingRay A c → ∀ y → L.DualFeasible A c y → ⊥
rayExcludesDual {A = A} {c = c} ray y py =
  RP.<-irrefl refl
    (RP.<-≤-trans (ImprovingRay.improvement ray)
      (subst (L.dot c (ImprovingRay.direction ray) ≤_)
        (zeroRight y)
        (L.weakDuality A (ImprovingRay.direction ray) c y _
          (ImprovingRay.recession ray) py)))
