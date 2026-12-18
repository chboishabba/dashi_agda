module DASHI.Cognition.Teleodynamics.E8TransportedInnovationScoreExact where

-- JMD/DASHI original residual framework; Johl Brown / DASHI,
-- ChatGPT-assisted integration. Classical bilinearity and polarization.
-- Reuse actual normalized arbitrary-depth Field and its inner product.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational.Base using (ℚ; _+_; _*_)
open import Relation.Binary.PropositionalEquality using (cong₂; trans; sym)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Cognition.Teleodynamics.E8RamifiedDepthAverageExact as W
import DASHI.Cognition.Teleodynamics.E8ConductorCauchyModulusExact as C

meanAdd : ∀ (a b c d e f : ℚ) →
  W.mean (a + d) (b + e) (c + f) ≡ W.mean a b c + W.mean d e f
meanAdd = Ring.solve-∀

innerAddLeft : ∀ {n} (x y w : W.Field n) →
  W.inner (W.zip _+_ x y) w ≡ W.inner x w + W.inner y w
innerAddLeft (W.scalar a) (W.scalar b) (W.scalar c) = scalar a b c
  where
  scalar : ∀ (a b c : ℚ) → (a + b) * c ≡ a * c + b * c
  scalar = Ring.solve-∀
innerAddLeft (W.branch a b c) (W.branch d e f) (W.branch g h i)
  rewrite innerAddLeft a d g | innerAddLeft b e h | innerAddLeft c f i =
  meanAdd (W.inner a g) (W.inner b h) (W.inner c i)
          (W.inner d g) (W.inner e h) (W.inner f i)

innerAddRight : ∀ {n} (x w z : W.Field n) →
  W.inner x (W.zip _+_ w z) ≡ W.inner x w + W.inner x z
innerAddRight x w z =
  trans (C.innerSym x (W.zip _+_ w z))
    (trans (innerAddLeft w z x) (cong₂ _+_ (C.innerSym w x) (C.innerSym z x)))

-- Both innovations must be paid; the mixed innovation term is not
-- optional. Holds for arbitrary fine and conductor-residual fields.
innovationScore : ∀ {n} (x w dx dw : W.Field n) →
  W.inner (W.zip _+_ x dx) (W.zip _+_ w dw) ≡
  (W.inner x w + W.inner x dw) + (W.inner dx w + W.inner dx dw)
innovationScore x w dx dw =
  trans (innerAddLeft x dx (W.zip _+_ w dw))
    (cong₂ _+_ (innerAddRight x w dw) (innerAddRight dx w dw))

-- The geometric actor is required to preserve the ACTUAL original
-- pairing, not merely to be invertible or preserve a coarse quotient.
-- Instantiation for the finite original moving observer is tested
-- independently; the native proof of its arbitrary-field isometry
-- remains a separate finite-sum reindexing obligation.
transportedInnovation : ∀ {n} (T : W.Field n → W.Field n) →
  (∀ x w → W.inner (T x) (T w) ≡ W.inner x w) →
  (x w dx dw : W.Field n) →
  W.inner (W.zip _+_ (T x) dx) (W.zip _+_ (T w) dw) ≡
  (W.inner x w + W.inner (T x) dw) + (W.inner dx (T w) + W.inner dx dw)
transportedInnovation T invariant x w dx dw =
  trans (innovationScore (T x) (T w) dx dw)
    (cong₂ _+_ (cong₂ _+_ (invariant x w) refl) refl)
