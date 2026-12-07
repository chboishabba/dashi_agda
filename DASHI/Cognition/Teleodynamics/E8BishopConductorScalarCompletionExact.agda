module DASHI.Cognition.Teleodynamics.E8BishopConductorScalarCompletionExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Original normalized 81-child
-- tower, classical Hilbert polarization, Bishop/Bridges and pinned
-- Murray/Csimma scalar Cauchy completeness retain attribution.
-- This realizes scalar energy and pairings on certified compatible
-- threads, not full Hilbert-space completeness or a uniform rate.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base as N using (z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (+_)
import Data.Rational.Base as Q
import Data.Rational.Properties as QP
open import Data.Rational.Unnormalised as U using (0ℚᵘ; _/_)
open import Relation.Nullary.Decidable.Core using (toWitness)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import Real as R
import RealProperties as RP
import Sequence as Seq
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Emb
import DASHI.Foundations.BishopSquareNonnegativeExact as Square
import DASHI.Cognition.Teleodynamics.E8ConductorCauchyModulusExact as C
import DASHI.Cognition.Teleodynamics.E8RamifiedDepthAverageExact as W
import DASHI.Foundations.InverseLimitClopenRefinement as L
open R using (ℝ; _≃_; _≤_; _+_; _-_; _*_; 0ℝ; ∣_∣)

embedLe : ∀ {a b} → a Q.≤ b → Emb.embedQ a ≤ Emb.embedQ b
embedLe {a} {b} p = RP.p≤q⇒p⋆≤q⋆ (Q.toℚᵘ a) (Q.toℚᵘ b) (QP.toℚᵘ-mono-≤ p)

addNN : ∀ a b → 0ℝ ≤ a → 0ℝ ≤ b → 0ℝ ≤ a + b
addNN a b an bn = RP.≤-trans an
  (RP.≤-respˡ-≃ (RP.+-identityʳ a) (RP.+-monoʳ-≤ a bn))

meanNN : ∀ a b c → 0ℝ ≤ Emb.embedQ a → 0ℝ ≤ Emb.embedQ b → 0ℝ ≤ Emb.embedQ c →
  0ℝ ≤ Emb.embedQ (W.mean a b c)
meanNN a b c an bn cn =
  RP.≤-respʳ-≃
    (RP.≃-symm (RP.≃-trans (Emb.embedMultiply W.qThird (a Q.+ b Q.+ c))
      (RP.*-cong RP.≃-refl
        (RP.≃-trans (Emb.embedAdd (a Q.+ b) c)
          (RP.+-cong (Emb.embedAdd a b) RP.≃-refl)))))
    (RP.nonNegx⇒0≤x (RP.nonNegx,y⇒nonNegx*y
      (RP.0≤x⇒nonNegx (embedLe (toWitness {a? = QP._≤?_ Q.0ℚ W.qThird} _)))
      (RP.0≤x⇒nonNegx (addNN _ _ (addNN _ _ an bn) cn))))

energyNN : ∀ {n} (x : W.Field n) → 0ℝ ≤ Emb.embedQ (W.energy x)
energyNN (W.scalar a) = RP.≤-respʳ-≃ (RP.≃-symm (Emb.embedMultiply a a))
  (RP.nonNegx⇒0≤x (Square.bishopSquareNonnegative (Emb.embedQ a)))
energyNN (W.branch a b c) =
  meanNN (W.energy a) (W.energy b) (W.energy c) (energyNN a) (energyNN b) (energyNN c)

energyB : C.Thread → Nat → ℝ
energyB t n = Emb.embedQ (C.energyAt t n)

advanceZero : ∀ k → C.advance zero k ≡ k
advanceZero zero = refl
advanceZero (suc k) = cong suc (advanceZero k)

advanceSuc : ∀ n k → C.advance (suc n) k ≡ suc (C.advance n k)
advanceSuc n zero = refl
advanceSuc n (suc k) = cong suc (advanceSuc n k)

gapOf : ∀ {m n} → m N.≤ n → Σ Nat (λ k → C.advance m k ≡ n)
gapOf {n = n} z≤n = n , advanceZero n
gapOf (s≤s p) with gapOf p
... | k , e = k , trans (advanceSuc _ k) (cong suc e)

distanceRead : ∀ t n k → Emb.embedQ (C.distanceSq t n k) ≃
  energyB t (C.advance n k) - energyB t n
distanceRead t n k rewrite C.distanceIncrement t n k =
  Emb.embedSubtract (C.energyAt t (C.advance n k)) (C.energyAt t n)

distanceNN : ∀ t n k → 0ℝ ≤ energyB t (C.advance n k) - energyB t n
distanceNN t n k =
  RP.≤-respʳ-≃ (distanceRead t n k)
    (energyNN (W.zip Q._-_ (C.liftBy n k (L.atDepth t n)) (L.atDepth t (C.advance n k))))

monotone : ∀ t {m n} → m N.≤ n → energyB t m ≤ energyB t n
monotone t {m} {n} mn with gapOf mn
... | k , refl = RP.0≤y-x⇒x≤y (distanceNN t m k)

-- Precision k means the actual positive rational 1/(k+1).
precision : Nat → Q.ℚ
precision k = Q.fromℚᵘ (+ 1 / suc k)

precisionRead : ∀ k → Emb.embedQ (precision k) ≃ R._⋆ (+ 1 / suc k)
precisionRead k = RP.⋆-cong (QP.toℚᵘ-fromℚᵘ (+ 1 / suc k))

Budget : C.Thread → Set
Budget t = C.TailBudget t precision

laterBound : ∀ t (b : Budget t) p {n} → C.cutoff b p N.≤ n →
  energyB t n - energyB t (C.cutoff b p) ≤ R._⋆ (+ 1 / suc p)
laterBound t b p h with gapOf h
... | k , refl = RP.≤-respʳ-≃ (precisionRead p)
  (RP.≤-respˡ-≃ (distanceRead t (C.cutoff b p) k)
    (embedLe (C.cauchyFromTail t precision b p k)))

orderedCauchy : ∀ t (b : Budget t) p {m n} →
  C.cutoff b p N.≤ m → m N.≤ n →
  ∣ energyB t n - energyB t m ∣ ≤ R._⋆ (+ 1 / suc p)
orderedCauchy t b p {m} {n} cm mn =
  RP.≤-respˡ-≃
    (RP.≃-symm (RP.nonNegx⇒∣x∣≃x
      (RP.0≤x⇒nonNegx (RP.x≤y⇒0≤y-x (monotone t mn)))))
    (RP.≤-trans
      (RP.+-monoʳ-≤ (energyB t n) (RP.neg-mono-≤ (monotone t cm)))
      (laterBound t b p (NP.≤-trans cm mn)))

cauchyBound : ∀ t (b : Budget t) p m n →
  C.cutoff b p N.≤ m → C.cutoff b p N.≤ n →
  ∣ energyB t m - energyB t n ∣ ≤ R._⋆ (+ 1 / suc p)
cauchyBound t b p m n cm cn with NP.≤-total m n
... | inj₁ mn = RP.≤-respˡ-≃ (RP.∣x-y∣≃∣y-x∣ (energyB t n) (energyB t m))
  (orderedCauchy t b p cm mn)
... | inj₂ nm = orderedCauchy t b p cn nm

energyCauchy : ∀ t → Budget t → Seq._isCauchy (energyB t)
energyCauchy t b = Seq.cauchy* (λ
  { zero {nz} → ⊥-elim (nz refl)
  ; (suc p) → C.cutoff b p , λ m n cm cn →
      cauchyBound t b p m n
        (NP.≤-trans (NP.n≤1+n (C.cutoff b p)) cm)
        (NP.≤-trans (NP.n≤1+n (C.cutoff b p)) cn) })

-- Actual inhabitation of the pinned Bishop convergence theorem.
energyConvergent : ∀ t → Budget t → Seq._isConvergent (energyB t)
energyConvergent t b = Seq.cauchy⇒convergent (energyCauchy t b)

energyLimit : ∀ t → Budget t → ℝ
energyLimit t b = proj₁ (energyConvergent t b)

energyConverges : ∀ t (b : Budget t) → Seq._ConvergesTo_ (energyB t) (energyLimit t b)
energyConverges t b = proj₂ (energyConvergent t b)

differenceThread : C.Thread → C.Thread → C.Thread
differenceThread x y = record
  { atDepth = λ n → W.zip Q._-_ (L.atDepth x n) (L.atDepth y n)
  ; compatible = λ n → trans (W.averageSub {n} (L.atDepth x (suc n)) (L.atDepth y (suc n)))
      (cong₂ (W.zip Q._-_) (L.compatible x n) (L.compatible y n))
  }

innerB : C.Thread → C.Thread → Nat → ℝ
innerB x y n = Emb.embedQ (W.inner (L.atDepth x n) (L.atDepth y n))

polarizationRead : ∀ x y n →
  energyB (differenceThread x y) n ≃
    (energyB x n + energyB y n) - (innerB x y n + innerB x y n)
polarizationRead x y n rewrite C.energySub (L.atDepth x n) (L.atDepth y n) =
  RP.≃-trans (Emb.embedSubtract (C.energyAt x n Q.+ C.energyAt y n)
    (W.inner (L.atDepth x n) (L.atDepth y n) Q.+ W.inner (L.atDepth x n) (L.atDepth y n)))
    (RP.+-cong (Emb.embedAdd (C.energyAt x n) (C.energyAt y n))
      (RP.-‿cong (Emb.embedAdd _ _)))

half : ℝ
half = R._⋆ (+ 1 / 2)

polarization : ∀ x y n → half * ((energyB x n + energyB y n) - energyB (differenceThread x y) n)
  ≃ innerB x y n
polarization x y n =
  RP.≃-trans (RP.*-cong RP.≃-refl (RP.+-cong RP.≃-refl (RP.-‿cong (polarizationRead x y n))))
    (let open RP.ℝ-Solver in solve 3
      (λ a b c → Κ (+ 1 / 2) ⊗ ((a ⊕ b) ⊖ ((a ⊕ b) ⊖ (c ⊕ c))) ⊜ c)
      RP.≃-refl (energyB x n) (energyB y n) (innerB x y n))

-- Difference budget is explicit, not inferred from unrelated tail
-- certificates. This supplies actual scalar Hilbert pairings for
-- compatible threads with these constructive inputs.
innerLimit : ∀ x y → Budget x → Budget y → Budget (differenceThread x y) → ℝ
innerLimit x y bx by bd = half *
  ((energyLimit x bx + energyLimit y by) - energyLimit (differenceThread x y) bd)

innerConverges : ∀ x y (bx : Budget x) (by : Budget y) (bd : Budget (differenceThread x y)) →
  Seq._ConvergesTo_ (innerB x y) (innerLimit x y bx by bd)
innerConverges x y bx by bd =
  let
    cx = energyConvergent x bx
    cy = energyConvergent y by
    cd = energyConvergent (differenceThread x y) bd
    sumConv : Seq._isConvergent (λ n → energyB x n + energyB y n)
    sumConv = (energyLimit x bx + energyLimit y by) , Seq.xₙ+yₙ→x₀+y₀ cx cy
    negConv : Seq._isConvergent (λ n → R.-_ (energyB (differenceThread x y) n))
    negConv = R.-_ (energyLimit (differenceThread x y) bd) , Seq.-xₙ→-x₀ cd
    diffConv : Seq._isConvergent (λ n → (energyB x n + energyB y n) - energyB (differenceThread x y) n)
    diffConv = ((energyLimit x bx + energyLimit y by) - energyLimit (differenceThread x y) bd) ,
      Seq.xₙ+yₙ→x₀+y₀ sumConv negConv
    halfConv : Seq._isConvergent (λ _ → half)
    halfConv = half , Seq.xₙ≃c⇒xₙ→c (λ n → RP.≃-refl)
    scaledConv : Seq._isConvergent (λ n → half * ((energyB x n + energyB y n) - energyB (differenceThread x y) n))
    scaledConv = innerLimit x y bx by bd , Seq.xₙyₙ→x₀y₀ halfConv diffConv
  in Seq.xₙ≃yₙ∧xₙ→x₀⇒yₙ→x₀ (λ n → polarization x y n) scaledConv
