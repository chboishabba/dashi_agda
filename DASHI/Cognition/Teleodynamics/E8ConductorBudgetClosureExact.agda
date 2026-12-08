module DASHI.Cognition.Teleodynamics.E8ConductorBudgetClosureExact where

-- Johl Brown / DASHI. Original rational 81-child conductor; classical
-- nonnegative quadratic energy and parallelogram. Written against the
-- original Budget record; Agda elaboration and pinned stdlib replay pending.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_)
import Real as R
import Sequence as Seq
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans)
open import Relation.Nullary.Decidable.Core using (toWitness)
import Data.Nat.Base as N
import Data.Nat.Properties as NP
import Data.Rational.Base as Q
import Data.Rational.Properties as QP
import Data.Rational.Unnormalised.Base as U
import Data.Rational.Unnormalised.Properties as UP
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Cognition.Teleodynamics.E8RamifiedDepthAverageExact as W
import DASHI.Cognition.Teleodynamics.E8ConductorCauchyModulusExact as C
import DASHI.Cognition.Teleodynamics.E8BishopConductorScalarCompletionExact as B
import DASHI.Cognition.Teleodynamics.E8ConductorTailParallelogramExact as P
import DASHI.Foundations.InverseLimitClopenRefinement as L

squareNN : ∀ a → 0ℚ ≤ a * a
squareNN a with QP.≤-total 0ℚ a
... | inj₁ h = QP.nonNegative⁻¹ (a * a)
  {{QP.nonNeg*nonNeg⇒nonNeg a {{Q.nonNegative h}} a {{Q.nonNegative h}}}}
... | inj₂ h = QP.nonNegative⁻¹ (a * a)
  {{QP.nonPos*nonPos⇒nonNeg a {{Q.nonPositive h}} a {{Q.nonPositive h}}}}

addNN : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
addNN h k = subst (_≤ _) (QP.+-identityˡ 0ℚ) (QP.+-mono-≤ h k)

thirdNN : 0ℚ ≤ W.qThird
thirdNN = toWitness {a? = QP._≤?_ 0ℚ W.qThird} _

meanNN : ∀ {a b c} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ c →
  0ℚ ≤ W.mean a b c
meanNN {a} {b} {c} h i j = QP.nonNegative⁻¹ (W.mean a b c)
  {{QP.nonNeg*nonNeg⇒nonNeg W.qThird {{Q.nonNegative thirdNN}}
       (a + b + c) {{Q.nonNegative (addNN (addNN h i) j)}}}}

energyNN : ∀ {n} (x : W.Field n) → 0ℚ ≤ W.energy x
energyNN (W.scalar a) = squareNN a
energyNN (W.branch a b c) = meanNN (energyNN a) (energyNN b) (energyNN c)

tailNN : ∀ t n k → 0ℚ ≤ C.tail t n k
tailNN t n k = subst (0ℚ ≤_) (C.distanceTail t n k)
  (energyNN (W.zip _-_ (C.liftBy n k (L.atDepth t n))
                         (L.atDepth t (C.advance n k))))

advanceLE : ∀ n k → n N.≤ C.advance n k
advanceLE n zero = NP.≤-refl
advanceLE n (suc k) = NP.≤-trans (advanceLE n k) (NP.n≤1+n (C.advance n k))

energyMonotone : ∀ t {m n} → m N.≤ n → C.energyAt t m ≤ C.energyAt t n
energyMonotone t {m} {n} mn with B.gapOf mn
... | k , refl =
  subst (C.energyAt t m ≤_) (sym (C.telescoping t m k))
    (subst (_≤ C.energyAt t m + C.tail t m k)
      (QP.+-identityʳ (C.energyAt t m))
      (QP.+-mono-≤ QP.≤-refl (tailNN t m k)))

-- The later tail is an energy increment from a larger starting energy.
tailLater : ∀ t (b : B.Budget t) p n k →
  C.cutoff b p N.≤ n → C.tail t n k ≤ B.precision p
tailLater t b p n k h with B.gapOf (NP.≤-trans h (advanceLE n k))
... | l , eq =
  QP.≤-trans
    (subst (λ v → v ≤ C.energyAt t (C.advance n k) - C.energyAt t (C.cutoff b p))
      (sym (P.tailEnergy t n k))
      (QP.+-mono-≤ QP.≤-refl (QP.neg-antimono-≤ (energyMonotone t h))))
    (subst (_≤ B.precision p)
      (trans (P.tailEnergy t (C.cutoff b p) l)
        (congEnergy eq)) (C.pays b p l))
  where
  open import Relation.Binary.PropositionalEquality using (cong)
  congEnergy : C.advance (C.cutoff b p) l ≡ C.advance n k →
    C.energyAt t (C.advance (C.cutoff b p) l) - C.energyAt t (C.cutoff b p) ≡
    C.energyAt t (C.advance n k) - C.energyAt t (C.cutoff b p)
  congEnergy e = cong (λ m → C.energyAt t m - C.energyAt t (C.cutoff b p)) e

-- suc (quarterIndex p) is definitionally 4 * suc p, not a new precision.
quarterIndex : Nat → Nat
quarterIndex p = p N.+ (suc p N.+ (suc p N.+ (suc p N.+ zero)))

four : ℚ
four = Q.fromℚᵘ (U._/_ (+ 4) 1)

rawQuarter : ∀ p →
  U._≃_ (U._*_ (U._/_ (+ 4) 1) (U._/_ (+ 1) (suc (quarterIndex p))))
        (U._/_ (+ 1) (suc p))
rawQuarter p rewrite NP.+-identityʳ (suc (quarterIndex p)) =
  UP.*-cancelˡ-/ 4 {q = + 1} {r = suc p}

quarterScale : ∀ p → four * B.precision (quarterIndex p) ≡ B.precision p
quarterScale p = QP.toℚᵘ-injective
  (UP.≃-trans (QP.toℚᵘ-homo-* four (B.precision (quarterIndex p)))
    (UP.≃-trans
      (UP.*-cong (QP.toℚᵘ-fromℚᵘ (U._/_ (+ 4) 1))
                 (QP.toℚᵘ-fromℚᵘ (U._/_ (+ 1) (suc (quarterIndex p)))))
      (UP.≃-trans (rawQuarter p)
        (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (U._/_ (+ 1) (suc p)))))))

fourFold : ∀ a → (a + a) + (a + a) ≡ four * a
fourFold = Ring.solve-∀

commonCut : ∀ x y → B.Budget x → B.Budget y → Nat → Nat
commonCut x y bx by p =
  C.cutoff bx (quarterIndex p) N.⊔ C.cutoff by (quarterIndex p)

combinedBound : ∀ x y (bx : B.Budget x) (by : B.Budget y) p k →
  let n = commonCut x y bx by p in
  C.tail (P.sumThread x y) n k + C.tail (B.differenceThread x y) n k ≤ B.precision p
combinedBound x y bx by p k =
  subst (_≤ B.precision p) (sym (P.tailParallelogram x y n k))
    (subst (λ v → (C.tail x n k + C.tail y n k) +
                       (C.tail x n k + C.tail y n k) ≤ v)
      (trans (fourFold (B.precision q)) (quarterScale p))
      (QP.+-mono-≤ pair pair))
  where
  q = quarterIndex p
  n = commonCut x y bx by p
  pair : C.tail x n k + C.tail y n k ≤ B.precision q + B.precision q
  pair = QP.+-mono-≤
    (tailLater x bx q n k (NP.m≤m⊔n (C.cutoff bx q) (C.cutoff by q)))
    (tailLater y by q n k (NP.m≤n⊔m (C.cutoff by q) (C.cutoff bx q)))

differenceBudget : ∀ x y → B.Budget x → B.Budget y → B.Budget (B.differenceThread x y)
differenceBudget x y bx by = record
  { cutoff = commonCut x y bx by
  ; pays = λ p k →
      let n = commonCut x y bx by p in
      QP.≤-trans
        (subst (_≤ (C.tail (P.sumThread x y) n k + C.tail (B.differenceThread x y) n k))
          (QP.+-identityˡ (C.tail (B.differenceThread x y) n k))
          (QP.+-mono-≤ (tailNN (P.sumThread x y) n k) QP.≤-refl))
        (combinedBound x y bx by p k)
  }

sumBudget : ∀ x y → B.Budget x → B.Budget y → B.Budget (P.sumThread x y)
sumBudget x y bx by = record
  { cutoff = commonCut x y bx by
  ; pays = λ p k →
      let n = commonCut x y bx by p in
      QP.≤-trans
        (subst (_≤ (C.tail (P.sumThread x y) n k + C.tail (B.differenceThread x y) n k))
          (QP.+-identityʳ (C.tail (P.sumThread x y) n k))
          (QP.+-mono-≤ QP.≤-refl (tailNN (B.differenceThread x y) n k)))
        (combinedBound x y bx by p k)
  }

innerLimitFromTwo : ∀ x y → B.Budget x → B.Budget y → R.ℝ
innerLimitFromTwo x y bx by =
  B.innerLimit x y bx by (differenceBudget x y bx by)

innerConvergesFromTwo : ∀ x y (bx : B.Budget x) (by : B.Budget y) →
  Seq._ConvergesTo_ (B.innerB x y) (innerLimitFromTwo x y bx by)
innerConvergesFromTwo x y bx by =
  B.innerConverges x y bx by (differenceBudget x y bx by)
