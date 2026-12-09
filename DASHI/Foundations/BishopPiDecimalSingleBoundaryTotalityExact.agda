module DASHI.Foundations.BishopPiDecimalSingleBoundaryTotalityExact where

-- Source-written, kernel pending. Replace the exhaustive boundary
-- reference with one signed apartness query at most, using original
-- literal width and nesting. This is a proof of termination conditional
-- on the same constructive apartness, not a new irrationality proof.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_^_; _≤_; _<_; NonZero; z≤n; s≤s)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import Data.Integer.Base as Z
import Data.Rational.Unnormalised as Q
import Data.Rational.Unnormalised.Properties as QP
import NonReflectiveQ as QS
import DASHI.Mathematics.NumberTheory.FiniteNatFractionOrderExact as F
import DASHI.Foundations.BishopChudnovskyPairedTotalityExact as T
import DASHI.Foundations.BishopChudnovskyNativeRealExact as Native
import DASHI.Foundations.BishopChudnovskyWindowNestingExact as W
import DASHI.Foundations.BishopChudnovskyWidthReflectionExact as Width
import DASHI.Foundations.BishopPiDecimalReceiptApartnessTotalityExact as A
import DASHI.Foundations.BishopPiDecimalCanonicalReceiptProducerExact as P
import DASHI.Foundations.BishopPiDecimalSourceCylinderExact as S

-- 2^(4L) = 16^L >= 10^L. Pad by L to cover the moving denominator.
baseStage : Nat → Nat
baseStage L = 4 * L + L

basePad : ∀ L → L ≤ baseStage L
basePad L = NP.m≤n+m L (4 * L)

basePower : ∀ L → 10 ^ L ≤ 2 ^ baseStage L
basePower L =
  NP.≤-trans
    (subst (10 ^ L ≤_) (NP.^-*-assoc 2 4 L)
      (NP.^-monoˡ-≤ L (NP.m≤m+n 10 6)))
    (NP.^-monoʳ-≤ 2 (NP.m≤m+n (4 * L) L))

cellWidth : ∀ L → (Native.U (baseStage L) Q.- Native.L (baseStage L))
  Q.≤ A.boundary L 1
cellWidth L =
  let instance nz = NP.m^n≢0 2 (baseStage L)
      instance nz' = NP.m^n≢0 10 L
  in QP.≤-trans (Width.literalWidthBound (baseStage L))
      (F.natFractionLe (NP.*-monoʳ-≤ 1 (basePower L)))

fractionStep : ∀ p D → .{{_ : NonZero D}} →
  ((Z.+_ p Q./ D) Q.+ (Z.+_ 1 Q./ D)) Q.≃ (Z.+_ (suc p) Q./ D)
fractionStep p (suc d) = Q.*≡* (cong Z.+_
  (solve 2 (λ p D → (p :* D :+ con 1 :* D) :* D :=
    (con 1 :+ p) :* (D :* D)) refl p (suc d)))

boundaryStep : ∀ L p →
  (A.boundary L p Q.+ A.boundary L 1) Q.≃ A.boundary L (suc p)
boundaryStep L p = fractionStep p (10 ^ L) {{NP.m^n≢0 10 L}}

boundaryMono : ∀ L {p q} → p ≤ q → A.boundary L p Q.≤ A.boundary L q
boundaryMono L {p} {q} le =
  let instance nz = NP.m^n≢0 10 L
  in F.natFractionLe (NP.*-monoˡ-≤ (10 ^ L) le)

-- Strict upper bound < the second successor, even if the width
-- equals one cell: the lower corner is strictly below p+1.
twoCellUpper : ∀ L → Native.U (baseStage L)
  Q.< A.boundary L (suc (suc (A.prefixAt L (baseStage L))))
twoCellUpper L =
  let k = baseStage L
      lo = Native.L k
      hi = Native.U k
      p = A.prefixAt L k
      cancel : (lo Q.+ (hi Q.- lo)) Q.≃ hi
      cancel = let open QS in
        solve 2 (λ x y → x ⊕ (y ⊖ x) ⊜ y) QP.≃-refl lo hi
  in QP.<-respʳ-≃ (boundaryStep L (suc p))
      (QP.≤-<-trans
        (QP.≤-respˡ-≃ cancel (QP.+-monoʳ-≤ lo (cellWidth L)))
        (QP.+-monoˡ-< (A.boundary L 1) (A.floorUpper L k)))

-- A rational lower endpoint has a unique nonnegative integer cell.
cellUnique : ∀ L k p →
  A.boundary L p Q.≤ Native.L k →
  Native.L k Q.< A.boundary L (suc p) →
  A.prefixAt L k ≡ p
cellUnique L k p lo hi with A.prefixAt L k NP.≟ p
... | yes eq = eq
... | no neq with A.prefixAt L k NP.≤? p
... | yes le = ⊥-elim (QP.<-irrefl QP.≃-refl
  (QP.<-≤-trans (A.floorUpper L k)
    (QP.≤-trans (boundaryMono L (NP.≤∧≢⇒< le neq)) lo)))
... | no le = ⊥-elim (QP.<-irrefl QP.≃-refl
  (QP.<-≤-trans hi
    (QP.≤-trans (boundaryMono L (NP.≰⇒> le)) (A.floorLower L k))))

admitCell : ∀ L k p → L ≤ k →
  A.boundary L p Q.≤ Native.L k →
  Native.U k Q.< A.boundary L (suc p) →
  A.PaddedReceipt L
admitCell L k p pad lo hi =
  let eq = cellUnique L k p lo (QP.≤-<-trans (W.windowOrdered k) hi)
      good = A.upperToGood L k
        (subst (λ v → Native.U k Q.< A.boundary L (suc v)) (sym eq) hi)
  in P.receipt L (A.nAt k) (A.bAt k) good ,
     NP.≤-trans pad (NP.m≤m+n k 2)

-- First ask the ordinary exact strict bucket check. Only if it fails
-- is one boundary queried. A later nested window lies on one side;
-- the other boundary is already paid by twoCellUpper.
paddedSingleBoundary : A.DecimalApartness → ∀ L → A.PaddedReceipt L
paddedSingleBoundary apart L
  with Native.U (baseStage L) QP.<? A.boundary L (suc (A.prefixAt L (baseStage L)))
... | yes hi = admitCell L (baseStage L) (A.prefixAt L (baseStage L))
  (basePad L) (A.floorLower L (baseStage L)) hi
... | no _ with A.avoidFromApartness
  (A.boundary L (suc (A.prefixAt L (baseStage L))))
  (apart L (suc (A.prefixAt L (baseStage L))))
... | j , side = finish j side
  where
  k = baseStage L
  p = A.prefixAt L k
  finish : ∀ j → A.Avoid (A.boundary L (suc p)) j → A.PaddedReceipt L
  finish j side with A.avoidLater (A.boundary L (suc p)) j (k + j)
    (NP.m≤n+m j k) side
  ... | inj₁ above = admitCell L (k + j) (suc p)
    (NP.≤-trans (basePad L) (NP.m≤m+n k j))
    (QP.<⇒≤ above)
    (QP.≤-<-trans (W.windowUpperAnti (NP.≤⇒≤′ (NP.m≤m+n k j))) (twoCellUpper L))
  ... | inj₂ below = admitCell L (k + j) p
    (NP.≤-trans (basePad L) (NP.m≤m+n k j))
    (QP.≤-trans (A.floorLower L k) (W.windowLowerMono (NP.≤⇒≤′ (NP.m≤m+n k j))))
    below

receiptsSingleBoundary : A.DecimalApartness → ∀ L → S.DeepReceipt L
receiptsSingleBoundary apart L = proj₁ (paddedSingleBoundary apart L)
