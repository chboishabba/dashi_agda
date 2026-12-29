module DASHI.Reasoning.TrialecticDashifineParityCarryExact where

-- Exact rational lift of the original reflection chart, and the actual
-- Dashifine polynomial coefficient order. The two integer carry
-- corrections are necessary: F3 half-sum is not rational half-sum.
-- Relation labels below describe this selected coordinate chart, not
-- empirical identification of a fitted coefficient with a physical
-- AC interaction. Original source semantics remain separate.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer using (+_)
import Data.Rational as Rat
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
import DASHI.Reasoning.TrialecticKernel5ReflectionCodecExact as F
import DASHI.Programmes.DashifinePolynomialReflectionTransportExact as D
import DASHI.Reasoning.Trialectic369DyadicLocalComplementFactorizationExact as L
import DASHI.Codec.TriadicPAdicCodec as K
open K using ([]ᵥ; _∷ᵥ_)

half two three : ℚ
half = (+ 1) Rat./ 2
two = (+ 2) Rat./ 1
three = (+ 3) Rat./ 1

record Relations5 : Set where
  constructor relations
  field
    ac bc ca cb cc : ℚ
open Relations5

toBeta : Relations5 → D.Beta5
toBeta (relations a b c d e) =
  D.beta (half * (a + c)) (half * (a - c))
    (half * (b + d)) (half * (b - d)) e

fromBeta : D.Beta5 → Relations5
fromBeta (D.beta a b c d e) = relations (a + b) (c + d) (a - b) (c - d) e

relationsCong : ∀ {a b c d e A B C E G : ℚ} →
  a ≡ A → b ≡ B → c ≡ C → d ≡ E → e ≡ G →
  relations a b c d e ≡ relations A B C E G
relationsCong refl refl refl refl refl = refl

betaCong : ∀ {a b c d e A B C E G : ℚ} →
  a ≡ A → b ≡ B → c ≡ C → d ≡ E → e ≡ G →
  D.beta a b c d e ≡ D.beta A B C E G
betaCong refl refl refl refl refl = refl

fromTo : (x : Relations5) → fromBeta (toBeta x) ≡ x
fromTo (relations a b c d e) = relationsCong
  (solve (a ∷ c ∷ [])) (solve (b ∷ d ∷ []))
  (solve (a ∷ c ∷ [])) (solve (b ∷ d ∷ [])) refl

toFrom : (x : D.Beta5) → toBeta (fromBeta x) ≡ x
toFrom (D.beta a b c d e) = betaCong
  (solve (a ∷ b ∷ [])) (solve (a ∷ b ∷ []))
  (solve (c ∷ d ∷ [])) (solve (c ∷ d ∷ [])) refl

reverseRelations : Relations5 → Relations5
reverseRelations (relations a b c d e) = relations c d a b e

reflectCommutes : (x : Relations5) → toBeta (reverseRelations x) ≡ D.reflect (toBeta x)
reflectCommutes (relations a b c d e) = betaCong
  (solve (a ∷ c ∷ [])) (solve (a ∷ c ∷ []))
  (solve (b ∷ d ∷ [])) (solve (b ∷ d ∷ [])) refl

lift : Trit → ℚ
lift neg = - 1ℚ
lift zer = 0ℚ
lift pos = 1ℚ

liftKernel : L.Kernel5 → Relations5
liftKernel (a ∷ᵥ b ∷ᵥ c ∷ᵥ d ∷ᵥ e ∷ᵥ []ᵥ) =
  relations (lift a) (lift b) (lift c) (lift d) (lift e)

-- For every native pair, 2 times the balanced representative plus
-- a signed multiple of 3 recovers the literal integer sum/difference.
-- No loss of carry at the rational/finite-field boundary.
symCarry antiCarry : Trit → Trit → ℚ
symCarry neg neg = 0ℚ
symCarry neg zer = (- 1ℚ)
symCarry neg pos = 0ℚ
symCarry zer neg = (- 1ℚ)
symCarry zer zer = 0ℚ
symCarry zer pos = 1ℚ
symCarry pos neg = 0ℚ
symCarry pos zer = 1ℚ
symCarry pos pos = 0ℚ
antiCarry neg neg = 0ℚ
antiCarry neg zer = (- 1ℚ)
antiCarry neg pos = 0ℚ
antiCarry zer neg = 1ℚ
antiCarry zer zer = 0ℚ
antiCarry zer pos = (- 1ℚ)
antiCarry pos neg = 0ℚ
antiCarry pos zer = 1ℚ
antiCarry pos pos = 0ℚ

symCarryExact : (a c : Trit) →
  lift a + lift c ≡ two * lift (F.symPair a c) + three * symCarry a c
symCarryExact neg neg = refl
symCarryExact neg zer = refl
symCarryExact neg pos = refl
symCarryExact zer neg = refl
symCarryExact zer zer = refl
symCarryExact zer pos = refl
symCarryExact pos neg = refl
symCarryExact pos zer = refl
symCarryExact pos pos = refl

antiCarryExact : (a c : Trit) →
  lift a - lift c ≡ two * lift (F.antiPair a c) + three * antiCarry a c
antiCarryExact neg neg = refl
antiCarryExact neg zer = refl
antiCarryExact neg pos = refl
antiCarryExact zer neg = refl
antiCarryExact zer zer = refl
antiCarryExact zer pos = refl
antiCarryExact pos neg = refl
antiCarryExact pos zer = refl
antiCarryExact pos pos = refl

withCarry : Trit → ℚ → ℚ
withCarry t carry = half * (two * lift t + three * carry)

symLift : (a c : Trit) →
  half * (lift a + lift c) ≡ withCarry (F.symPair a c) (symCarry a c)
symLift neg neg = refl
symLift neg zer = refl
symLift neg pos = refl
symLift zer neg = refl
symLift zer zer = refl
symLift zer pos = refl
symLift pos neg = refl
symLift pos zer = refl
symLift pos pos = refl

antiLift : (a c : Trit) →
  half * (lift a - lift c) ≡ withCarry (F.antiPair a c) (antiCarry a c)
antiLift neg neg = refl
antiLift neg zer = refl
antiLift neg pos = refl
antiLift zer neg = refl
antiLift zer zer = refl
antiLift zer pos = refl
antiLift pos neg = refl
antiLift pos zer = refl
antiLift pos pos = refl

-- This uses the literal original AC,BC,CA,CB,CC coordinate order.
nativeToPolynomial : L.Kernel5 → D.Beta5
nativeToPolynomial k = toBeta (liftKernel k)

carriedPolynomial : L.Kernel5 → D.Beta5
carriedPolynomial (a ∷ᵥ b ∷ᵥ c ∷ᵥ d ∷ᵥ e ∷ᵥ []ᵥ) =
  D.beta
    (withCarry (F.symPair a c) (symCarry a c))
    (withCarry (F.antiPair a c) (antiCarry a c))
    (withCarry (F.symPair b d) (symCarry b d))
    (withCarry (F.antiPair b d) (antiCarry b d))
    (lift e)

nativeCarriesWeld : (k : L.Kernel5) → nativeToPolynomial k ≡ carriedPolynomial k
nativeCarriesWeld (a ∷ᵥ b ∷ᵥ c ∷ᵥ d ∷ᵥ e ∷ᵥ []ᵥ) =
  betaCong (symLift a c) (antiLift a c) (symLift b d) (antiLift b d) refl
