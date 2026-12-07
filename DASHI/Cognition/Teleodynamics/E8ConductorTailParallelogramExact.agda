module DASHI.Cognition.Teleodynamics.E8ConductorTailParallelogramExact where

-- JMD/DASHI original 81-child tower; classical parallelogram identity.
-- Native algebraic source only: rational order and budget construction
-- remain to be checked, no Agda kernel acceptance.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Rational.Base using (ℚ; _+_; _-_)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Cognition.Teleodynamics.E8RamifiedDepthAverageExact as W
import DASHI.Cognition.Teleodynamics.E8ConductorCauchyModulusExact as C
import DASHI.Cognition.Teleodynamics.E8BishopConductorScalarCompletionExact as B
import DASHI.Foundations.InverseLimitClopenRefinement as L

meanAddition : ∀ a b c d e f →
  W.mean (a + d) (b + e) (c + f) ≡ W.mean a b c + W.mean d e f
meanAddition = Ring.solve-∀

meanAdd : ∀ {n} (x y : W.Field (suc n)) →
  W.meanLast (W.zip _+_ x y) ≡ W.zip _+_ (W.meanLast x) (W.meanLast y)
meanAdd {zero} (W.branch (W.scalar a) (W.scalar b) (W.scalar c))
  (W.branch (W.scalar d) (W.scalar e) (W.scalar f)) =
  cong W.scalar (meanAddition a b c d e f)
meanAdd {suc n} (W.branch a b c) (W.branch d e f)
  rewrite meanAdd a d | meanAdd b e | meanAdd c f = refl

averageAdd : ∀ {n} (x y : W.WaveLevel (suc n)) →
  W.average {n} (W.zip _+_ x y) ≡ W.zip _+_ (W.average {n} x) (W.average {n} y)
averageAdd x y
  rewrite meanAdd x y | meanAdd (W.meanLast x) (W.meanLast y)
        | meanAdd (W.meanLast (W.meanLast x)) (W.meanLast (W.meanLast y))
        | meanAdd (W.meanLast (W.meanLast (W.meanLast x)))
                  (W.meanLast (W.meanLast (W.meanLast y))) = refl

sumThread : C.Thread → C.Thread → C.Thread
sumThread x y = record
  { atDepth = λ n → W.zip _+_ (L.atDepth x n) (L.atDepth y n)
  ; compatible = λ n → trans (averageAdd {n} (L.atDepth x (suc n)) (L.atDepth y (suc n)))
      (cong₂ (W.zip _+_) (L.compatible x n) (L.compatible y n))
  }

cancelCross : ∀ a b c →
  (a + b + (c + c)) + (a + b - (c + c)) ≡ (a + b) + (a + b)
cancelCross = Ring.solve-∀

fieldParallelogram : ∀ {n} (x y : W.Field n) →
  W.energy (W.zip _+_ x y) + W.energy (W.zip _-_ x y) ≡
  (W.energy x + W.energy y) + (W.energy x + W.energy y)
fieldParallelogram x y rewrite W.energyAdd x y | C.energySub x y =
  cancelCross (W.energy x) (W.energy y) (W.inner x y)

levelParallelogram : ∀ x y n →
  C.energyAt (sumThread x y) n + C.energyAt (B.differenceThread x y) n ≡
  (C.energyAt x n + C.energyAt y n) + (C.energyAt x n + C.energyAt y n)
levelParallelogram x y n = fieldParallelogram (L.atDepth x n) (L.atDepth y n)

tailEnergy : ∀ t n k → C.tail t n k ≡ C.energyAt t (C.advance n k) - C.energyAt t n
tailEnergy t n k = trans (sym (C.distanceTail t n k)) (C.distanceIncrement t n k)

combineIncrements : ∀ a b c d → (a - b) + (c - d) ≡ (a + c) - (b + d)
combineIncrements = Ring.solve-∀

splitDouble : ∀ a b c d →
  ((a + c) + (a + c)) - ((b + d) + (b + d)) ≡
  ((a - b) + (c - d)) + ((a - b) + (c - d))
splitDouble = Ring.solve-∀

tailParallelogram : ∀ x y n k →
  C.tail (sumThread x y) n k + C.tail (B.differenceThread x y) n k ≡
  (C.tail x n k + C.tail y n k) + (C.tail x n k + C.tail y n k)
tailParallelogram x y n k
  rewrite tailEnergy (sumThread x y) n k
        | tailEnergy (B.differenceThread x y) n k
        | tailEnergy x n k | tailEnergy y n k =
  trans (combineIncrements _ _ _ _)
    (trans (cong₂ _-_ (levelParallelogram x y (C.advance n k))
                      (levelParallelogram x y n))
           (splitDouble _ _ _ _))
