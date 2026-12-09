module DASHI.Cognition.Teleodynamics.E8ConductorCauchyModulusExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Classical martingale/Hilbert
-- completion and orthogonal projection prior art. Reuse the actual
-- normalized 81-child lift/average/energy, no new metric carrier.
-- The modulus is constructive DATA, not inferred from bounded energy.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym; subst)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Cognition.Teleodynamics.E8RamifiedDepthAverageExact as W
import DASHI.Foundations.InverseLimitClopenRefinement as L

tower : L.RefinementTower
tower = record { State = W.WaveLevel ; project = λ n → W.average {n} }

Thread : Set₁
Thread = L.InverseLimit tower

advance : Nat → Nat → Nat
advance n zero = n
advance n (suc k) = suc (advance n k)

liftBy : (n k : Nat) → W.WaveLevel n → W.WaveLevel (advance n k)
liftBy n zero x = x
liftBy n (suc k) x = W.lift {advance n k} (liftBy n k x)

projectBy : (n k : Nat) → W.WaveLevel (advance n k) → W.WaveLevel n
projectBy n zero x = x
projectBy n (suc k) x = projectBy n k (W.average {advance n k} x)

projectLift : (n k : Nat) (x : W.WaveLevel n) →
  projectBy n k (liftBy n k x) ≡ x
projectLift n zero x = refl
projectLift n (suc k) x rewrite W.averageLift {advance n k} (liftBy n k x) =
  projectLift n k x

adjointBy : (n k : Nat) (x : W.WaveLevel n) (y : W.WaveLevel (advance n k)) →
  W.inner (liftBy n k x) y ≡ W.inner x (projectBy n k y)
adjointBy n zero x y = refl
adjointBy n (suc k) x y =
  trans (W.adjoint81 {advance n k} (liftBy n k x) y)
        (adjointBy n k x (W.average {advance n k} y))

isometricBy : (n k : Nat) (x : W.WaveLevel n) →
  W.energy (liftBy n k x) ≡ W.energy x
isometricBy n zero x = refl
isometricBy n (suc k) x =
  trans (W.isometricLift {advance n k} (liftBy n k x)) (isometricBy n k x)

innerSym : ∀ {n} (x y : W.Field n) → W.inner x y ≡ W.inner y x
innerSym (W.scalar a) (W.scalar b) = Ring.solve-∀
innerSym (W.branch a b c) (W.branch d e f)
  rewrite innerSym a d | innerSym b e | innerSym c f = refl

squareSub : (a b : ℚ) → (a - b) * (a - b) ≡ a * a + b * b - (a * b + a * b)
squareSub = Ring.solve-∀

meanSubEnergy : (a b c d e f g h i : ℚ) →
  W.mean (a + d - (g + g)) (b + e - (h + h)) (c + f - (i + i)) ≡
  W.mean a b c + W.mean d e f - (W.mean g h i + W.mean g h i)
meanSubEnergy = Ring.solve-∀

energySub : ∀ {n} (x y : W.Field n) →
  W.energy (W.zip _-_ x y) ≡ W.energy x + W.energy y - (W.inner x y + W.inner x y)
energySub (W.scalar a) (W.scalar b) = squareSub a b
energySub (W.branch a b c) (W.branch d e f)
  rewrite energySub a d | energySub b e | energySub c f =
  meanSubEnergy (W.energy a) (W.energy b) (W.energy c)
    (W.energy d) (W.energy e) (W.energy f) (W.inner a d) (W.inner b e) (W.inner c f)

energyAt : Thread → Nat → ℚ
energyAt t n = W.energy (L.atDepth t n)

threadProject : (t : Thread) (n k : Nat) →
  projectBy n k (L.atDepth t (advance n k)) ≡ L.atDepth t n
threadProject t n zero = refl
threadProject t n (suc k)
  rewrite L.compatible t (advance n k) = threadProject t n k

distanceSq : Thread → Nat → Nat → ℚ
distanceSq t n k = W.energy
  (W.zip _-_ (liftBy n k (L.atDepth t n)) (L.atDepth t (advance n k)))

distanceIncrement : (t : Thread) (n k : Nat) →
  distanceSq t n k ≡ energyAt t (advance n k) - energyAt t n
distanceIncrement t n k =
  trans (energySub (liftBy n k (L.atDepth t n)) (L.atDepth t (advance n k))) finish
  where
  cross : W.inner (liftBy n k (L.atDepth t n)) (L.atDepth t (advance n k)) ≡ energyAt t n
  cross = trans (adjointBy n k (L.atDepth t n) (L.atDepth t (advance n k)))
    (cong (W.inner (L.atDepth t n)) (threadProject t n k))
  finish : W.energy (liftBy n k (L.atDepth t n)) + energyAt t (advance n k) -
    (W.inner (liftBy n k (L.atDepth t n)) (L.atDepth t (advance n k)) +
     W.inner (liftBy n k (L.atDepth t n)) (L.atDepth t (advance n k))) ≡
    energyAt t (advance n k) - energyAt t n
  finish rewrite isometricBy n k (L.atDepth t n) | cross =
    rearrange (energyAt t n) (energyAt t (advance n k))
    where
    rearrange : (a b : ℚ) → a + b - (a + a) ≡ b - a
    rearrange = Ring.solve-∀

detailAt : Thread → Nat → ℚ
detailAt t n = W.energy (W.detail {n} (L.atDepth t (suc n)))

stepEnergy : (t : Thread) (n : Nat) →
  energyAt t (suc n) ≡ energyAt t n + detailAt t n
stepEnergy t n = trans (W.wavePythagoras {n} (L.atDepth t (suc n)))
  (cong₂ _+_ (cong W.energy (L.compatible t n)) refl)

tail : Thread → Nat → Nat → ℚ
tail t n zero = 0ℚ
tail t n (suc k) = tail t n k + detailAt t (advance n k)

telescoping : (t : Thread) (n k : Nat) →
  energyAt t (advance n k) ≡ energyAt t n + tail t n k
telescoping t n zero = identity (energyAt t n)
  where
  identity : (a : ℚ) → a ≡ a + 0ℚ
  identity = Ring.solve-∀
telescoping t n (suc k) =
  trans (stepEnergy t (advance n k))
    (trans (cong (_+ detailAt t (advance n k)) (telescoping t n k))
      (assoc (energyAt t n) (tail t n k) (detailAt t (advance n k))))
  where
  assoc : (a b c : ℚ) → (a + b) + c ≡ a + (b + c)
  assoc = Ring.solve-∀

distanceTail : (t : Thread) (n k : Nat) → distanceSq t n k ≡ tail t n k
distanceTail t n k =
  trans (distanceIncrement t n k)
    (trans (cong (_- energyAt t n) (telescoping t n k))
      (cancel (energyAt t n) (tail t n k)))
  where
  cancel : (a b : ℚ) → (a + b) - a ≡ b
  cancel = Ring.solve-∀

-- The producer supplies a computable cutoff and an actual uniform
-- conductor-tail budget. There is no general computable rate for all
-- bounded compatible threads. The receiver turns this into a squared
-- Hilbert Cauchy modulus for EVERY later level, not a finite sample test.
record TailBudget (t : Thread) (epsilonSq : Nat → ℚ) : Set where
  field
    cutoff : Nat → Nat
    pays : (precision gap : Nat) →
      tail t (cutoff precision) gap ≤ epsilonSq precision
open TailBudget public

cauchyFromTail : (t : Thread) (epsilonSq : Nat → ℚ) (b : TailBudget t epsilonSq) →
  (precision gap : Nat) →
  distanceSq t (cutoff b precision) gap ≤ epsilonSq precision
cauchyFromTail t eps b p k =
  subst (_≤ eps p) (sym (distanceTail t (cutoff b p) k)) (pays b p k)
