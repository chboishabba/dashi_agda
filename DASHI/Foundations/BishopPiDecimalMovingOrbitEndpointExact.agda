module DASHI.Foundations.BishopPiDecimalMovingOrbitEndpointExact where

-- Actual source-specific endpoint: the empirical orbit mass on a
-- horizon-indexed raw Chudnovsky numerator with its moving dyadic
-- denominator. No separately generated digit sequence or mixing axiom.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Nat.Base using (_≤_; _<_; _^_; _∸_)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym; subst)
import Data.Nat.Properties as NP
import DASHI.Core.FiniteProjectedKernelDiscrepancyExact as Gap
import DASHI.Foundations.BishopChudnovskyAdaptiveDyadicWindowExact as A
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as C
import DASHI.Foundations.BishopPiDecimalDyadicCarryExact as D
import DASHI.Foundations.BishopPiDecimalSourceCylinderExact as S
import DASHI.Foundations.BishopPiDecimalReceiptApartnessTotalityExact as Total
import DASHI.Foundations.BishopPiDecimalSingleBoundaryTotalityExact as Single
import DASHI.Foundations.BishopPiDecimalEffectiveReceiptExact as Effective
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as N
import DASHI.Foundations.BishopPiDecimalOrbitResidualExact as O
import DASHI.Foundations.BishopPiDecimalMathieuNormalityBidiExact as B
import DASHI.Foundations.TernaryGolay.MathieuDecimalOrbitMassExact as M

open S.DeepReceipt using (b; sp; r; x; y; scaleEq)

sourceHigh : ∀ {L} → S.DeepReceipt L → CH.PositiveSum
sourceHigh t = A.highBackend (x t) (y t)

sourceA : ∀ {L} → S.DeepReceipt L → Nat
sourceA t = C.lowerA (r t) (sourceHigh t)

sourceT : ∀ {L} → S.DeepReceipt L → Nat
sourceT t = CH.PositiveSum.numeratorPred (sourceHigh t)

-- Exactly floor(5^j a / (2^(b-j) T)); T is represented by a
-- positive predecessor. Only positions <= b are admitted by readback.
movingPrefix : ∀ {L} → S.DeepReceipt L → Nat → Nat
movingPrefix t j = C.quot (D.fiveScale j (sourceA t))
  (D.dyadicDen (b t ∸ j) (sourceT t))

movingReadback : ∀ {L} (t : S.DeepReceipt L) j →
  j ≤ b t → S.shadow t j ≡ movingPrefix t j
movingReadback t j le =
  D.receiptPeelQuotient j (b t ∸ j) (sp t) (r t) (x t) (y t)
    (trans (cong A.scale (NP.m+[n∸m]≡n le)) (scaleEq t))

movingCount : ∀ {L} → S.DeepReceipt L → Nat → Nat → Nat → Nat
movingCount t m w n = N.count (movingPrefix t) m w n

-- One sufficiently deep and padded receipt covers the whole finite
-- observation horizon. Equality of the infinite rational tail is neither
-- claimed nor needed.
movingCountReadback : ∀ n m w (t : S.DeepReceipt (n + m)) →
  n + m ≤ b t →
  movingCount t m w n ≡ N.count (S.shadow t) m w n
movingCountReadback n m w t deep =
  S.sumBoundedCong n
    (λ i → N.indicator (N.window (movingPrefix t) m i) w)
    (λ i → N.indicator (N.window (S.shadow t) m i) w)
    (λ i lt → cong (λ p → N.indicator (N.remainder (10 ^ m) p) w)
      (sym (movingReadback t (i + m)
        (NP.≤-trans (NP.+-mono-≤ (NP.<⇒≤ lt) NP.≤-refl) deep))))

countSameReal : ∀ (p : N.CertifiedPrefixes) n m w
  (t : S.DeepReceipt (n + m)) → n + m ≤ b t →
  movingCount t m w n ≡ N.count (N.CertifiedPrefixes.prefix p) m w n
countSameReal p n m w t deep =
  trans (movingCountReadback n m w t deep) (S.shadowCount p n m w t)

sumCong : ∀ {W} (f g : Nat → Nat) (xs : List (M.Bounded W)) →
  (∀ w → f w ≡ g w) → M.sumCounts f xs ≡ M.sumCounts g xs
sumCong f g [] h = refl
sumCong f g ((w , _) ∷ xs) h = cong₂ _+_ (h w) (sumCong f g xs h)

massSameReal : ∀ (p : N.CertifiedPrefixes) n m w
  (t : S.DeepReceipt (n + m)) → n + m ≤ b t →
  M.mass (movingPrefix t) m w n ≡ M.mass (N.CertifiedPrefixes.prefix p) m w n
massSameReal p n m w t deep =
  cong₂ _+_ (countSameReal p n m w t deep)
    (sumCong (λ v → movingCount t m v n)
      (λ v → N.count (N.CertifiedPrefixes.prefix p) m v n)
      (M.orbitTail m w) (λ v → countSameReal p n m v t deep))

movingError : ∀ {L} → S.DeepReceipt L → Nat → Nat → Nat → Nat
movingError t m w n =
  O.orbitError (movingPrefix t) m w n (M.sizePred m w)
    (M.mass (movingPrefix t) m w n)

errorSameReal : ∀ (p : N.CertifiedPrefixes) n m w
  (t : S.DeepReceipt (n + m)) → n + m ≤ b t →
  movingError t m w n ≡ O.orbitError (N.CertifiedPrefixes.prefix p)
    m w n (M.sizePred m w) (M.mass (N.CertifiedPrefixes.prefix p) m w n)
errorSameReal p n m w t deep =
  cong₂ (λ c C₀ → (10 ^ m) * O.withinGap (suc (M.sizePred m w)) c C₀
    + O.betweenGap (10 ^ m) (suc (M.sizePred m w)) C₀ n)
    (countSameReal p n m w t deep) (massSameReal p n m w t deep)

Family : Set
Family = ∀ L → Total.PaddedReceipt L

certified : Family → N.CertifiedPrefixes
certified f = S.certifiedFromReceipts (λ L → proj₁ (f L))

-- The substantive open bound: actual moving denominator source and
-- actual Mathieu orbit masses, at every fixed width. No generic
-- digit statistics premise in the arithmetic expression.
MovingOrbitNormal : Family → Set
MovingOrbitNormal f = ∀ m w → w < 10 ^ m → ∀ q →
  Σ Nat (λ cutoff → ∀ n → cutoff ≤ n →
    suc q * movingError (proj₁ (f (suc n + m))) m w (suc n) ≤ suc n)

forward : ∀ f → MovingOrbitNormal f → N.PiDecimalNormal (certified f)
forward f pay = B.forward (N.CertifiedPrefixes.prefix (certified f)) transport
  where
  transport : B.MathieuOrbitNormal (N.CertifiedPrefixes.prefix (certified f))
  transport m w valid q with pay m w valid q
  ... | cutoff , estimate = cutoff , λ n le →
    subst (λ e → suc q * e ≤ suc n)
      (errorSameReal (certified f) (suc n) m w (proj₁ (f (suc n + m)))
        (proj₂ (f (suc n + m))))
      (estimate n le)

backward : ∀ f → N.PiDecimalNormal (certified f) → MovingOrbitNormal f
backward f normal m w valid q
  with B.backward (N.CertifiedPrefixes.prefix (certified f)) normal m w valid q
... | cutoff , estimate = cutoff , λ n le →
  subst (λ e → suc q * e ≤ suc n)
    (sym (errorSameReal (certified f) (suc n) m w (proj₁ (f (suc n + m)))
      (proj₂ (f (suc n + m)))))
    (estimate n le)

actualFamily : Total.DecimalApartness → Family
actualFamily = Single.paddedSingleBoundary

-- Original pi normality, conditional on the two genuinely remaining
-- inputs. Neither is inhabited in this module.
actualEndpoint : ∀ apart → MovingOrbitNormal (actualFamily apart) →
  N.PiDecimalNormal (certified (actualFamily apart))
actualEndpoint apart = forward (actualFamily apart)

-- Effective bound alternative. The quantitative gap and actual
-- cancellation remain explicit inputs; no promotion to normality.
effectiveEndpoint : ∀ gap → MovingOrbitNormal (Effective.boundedFamily gap) →
  N.PiDecimalNormal (certified (Effective.boundedFamily gap))
effectiveEndpoint gap = forward (Effective.boundedFamily gap)
