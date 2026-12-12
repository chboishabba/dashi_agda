module DASHI.Foundations.BishopPiDecimalEffectiveReceiptExact where

-- Effective quantitative totality transport; no assertion that Mahler's
-- theorem has already been proved on the original Bishop carrier.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_)
open import Data.Nat.Base using (_≤_; z≤n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
import Data.Nat.Properties as NP
import Data.Rational.Unnormalised as Q
import Data.Rational.Unnormalised.Properties as QP
import Real as R
import RealProperties as RP
import DASHI.Foundations.BishopChudnovskyNativeRealExact as Native
import DASHI.Foundations.BishopChudnovskyWindowNestingExact as W
import DASHI.Foundations.BishopPiDecimalReceiptApartnessTotalityExact as A
import DASHI.Foundations.BishopPiDecimalSingleBoundaryTotalityExact as Single
import DASHI.Foundations.BishopPiDecimalSourceCylinderExact as S
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as C
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as N

-- Every deep receipt is a genuine reusable family of finite receipts.
-- All original raw source coordinates and proof witnesses are retained.
coarsen : ∀ j k → S.DeepReceipt (j + k) → S.DeepReceipt j
coarsen j k t = record
  { n = S.DeepReceipt.n t
  ; b = S.DeepReceipt.b t
  ; sp = S.DeepReceipt.sp t
  ; r = S.DeepReceipt.r t
  ; x = S.DeepReceipt.x t
  ; y = S.DeepReceipt.y t
  ; scaleEq = S.DeepReceipt.scaleEq t
  ; rootLo = S.DeepReceipt.rootLo t
  ; rootHi = S.DeepReceipt.rootHi t
  ; leftRatio = S.DeepReceipt.leftRatio t
  ; rightRatio = S.DeepReceipt.rightRatio t
  ; upper = C.receiptUpperAllShallow
      (S.DeepReceipt.sp t) (S.DeepReceipt.r t)
      (S.DeepReceipt.x t) (S.DeepReceipt.y t) j k (S.DeepReceipt.upper t)
  }

coarsenReadback : ∀ j k (t : S.DeepReceipt (j + k)) →
  C.dropDecimal k (S.shadow t (j + k)) ≡ S.shadow (coarsen j k t) j
coarsenReadback j k t =
  C.receiptDropPrefix (S.DeepReceipt.sp t) (S.DeepReceipt.r t)
    (S.DeepReceipt.x t) (S.DeepReceipt.y t) j k

-- This is the exact signed, same-carrier form of the external
-- Mahler 1953 bound for q=10^d (d>=1), including trivial p=0,1
-- cases. It is an input, not an Agda postulate or an inhabited field.
epsilon : Nat → Q.ℚᵘ
epsilon d = A.boundary (42 * d) 1

QuantitativeGap : Set
QuantitativeGap = ∀ d p →
  R._<_ (R._⋆ (epsilon (suc d)))
    (R._-_ Native.chudnovskyReal (R._⋆ (A.boundary (suc d) p)))
  ⊎
  R._<_ (R._⋆ (epsilon (suc d)))
    (R._-_ (R._⋆ (A.boundary (suc d) p)) Native.chudnovskyReal)

-- A closed rational window of width <= the gap cannot contain the
-- boundary as well as the original real. Use existing order transport,
-- not an additional irrationality oracle or unbounded search.
excludes : QuantitativeGap → ∀ d p k →
  (Native.U k Q.- Native.L k) Q.≤ epsilon (suc d) →
  Native.L k Q.≤ A.boundary (suc d) p →
  A.boundary (suc d) p Q.≤ Native.U k → ⊥
excludes gap d p k width lo hi with gap d p
... | inj₁ above =
  RP.<-irrefl RP.≃-refl
    (RP.<-≤-trans above
      (RP.≤-trans
        (RP.+-mono-≤ (Native.upperMember k)
          (RP.neg-mono-≤ (RP.p≤q⇒p⋆≤q⋆ (Native.L k) (A.boundary (suc d) p) lo)))
        (RP.≤-respˡ-≃ (RP.⋆-distrib-to-p⋆-q⋆ (Native.U k) (Native.L k))
          (RP.p≤q⇒p⋆≤q⋆ _ _ width))))
... | inj₂ below =
  RP.<-irrefl RP.≃-refl
    (RP.<-≤-trans below
      (RP.≤-trans
        (RP.+-mono-≤ (RP.p≤q⇒p⋆≤q⋆ (A.boundary (suc d) p) (Native.U k) hi)
          (RP.neg-mono-≤ (Native.lowerMember k)))
        (RP.≤-respˡ-≃ (RP.⋆-distrib-to-p⋆-q⋆ (Native.U k) (Native.L k))
          (RP.p≤q⇒p⋆≤q⋆ _ _ width))))

-- Reuse the proven single-cell width owner at 42*d. Its stage is
-- 210*d, deliberately conservative. Root precision is independently
-- padded. The production schedule remains adaptive.
cap : Nat → Nat
cap d = Single.baseStage (42 * d)

pad : ∀ d → d ≤ cap d
pad d = NP.≤-trans (NP.m≤n*m d 42) (Single.basePad (42 * d))

boundedPositive : QuantitativeGap → ∀ d → A.PaddedReceipt (suc d)
boundedPositive gap d =
  let L = suc d
      k = cap L
      p = A.prefixAt L k
      hi = QP.≰⇒> (λ notHi →
        excludes gap d (suc p) k (Single.cellWidth (42 * L))
          (QP.<⇒≤ (A.floorUpper L k)) notHi)
  in Single.admitCell L k p (pad L) (A.floorLower L k) hi

-- Depth zero reuses the already admitted depth-one receipt.
boundedFamily : QuantitativeGap → ∀ d → A.PaddedReceipt d
boundedFamily gap zero with boundedPositive gap zero
... | t , deep = coarsen zero 1 t , z≤n
boundedFamily gap (suc d) = boundedPositive gap d

boundedPrefixes : QuantitativeGap → N.CertifiedPrefixes
boundedPrefixes gap = S.certifiedFromReceipts (λ d → proj₁ (boundedFamily gap d))
