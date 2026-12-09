module DASHI.Foundations.BishopChudnovskyAdaptiveDyadicWindowExact where

-- SOURCE-WRITTEN / KERNEL PENDING.
-- Independent prefix length and dyadic root precision. Embed each such
-- rectangle into a cofinal ORIGINAL native window. No new analytic
-- series, no arbitrary-real division, no assumption of window membership.
open import Agda.Builtin.Nat using (Nat; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_≤_; _≤′_; _<_; _^_; ≤′-refl; ≤′-step)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)
open import Relation.Nullary.Decidable.Core using (yes; no)
import Data.Integer.Base as Z
import Data.Rational.Unnormalised as Q
import Data.Rational.Unnormalised.Properties as QP
import Real as R
import RealProperties as RP
import DASHI.Mathematics.NumberTheory.FiniteNatFloorSquareRootExact as F
import DASHI.Mathematics.NumberTheory.FiniteNatFractionOrderExact as Order
import DASHI.Foundations.BishopNatSquareRootFloorApproximationExact as Root
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.BishopChudnovskyWindowNestingExact as W
import DASHI.Foundations.BishopChudnovskyWidthReflectionExact as Move
import DASHI.Foundations.BishopChudnovskyPairedTotalityExact as T
import DASHI.Foundations.BishopChudnovskyRationalOverlapExact as O
import DASHI.Foundations.BishopChudnovskyNativeRealExact as Native
import DASHI.Foundations.BishopChudnovskyNativePeriodProductExact as Period
import DASHI.Foundations.BishopChudnovskyRawWindowFloorTransportExact as Floor
import DASHI.Foundations.BishopMachinArctanConstructionExact as Machin
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:*_; con; _:=_)

scale : Nat → Nat
scale b = 2 ^ b

root : Nat → Nat
root b = Root.floorSquareRootNumerator 10005 (scale b)

target : Nat → Nat
target b = Root.scaledSquareTarget 10005 (scale b)

targetStep : ∀ b → target (suc b) ≡ 4 * target b
targetStep b = solve 1
  (λ s → (con 10005 :* (con 2 :* s)) :* (con 2 :* s)
          := con 4 :* ((con 10005 :* s) :* s))
  refl (scale b)

rootStep : ∀ b → F.doubleFloorBit (target b) (root b) ≡ root (suc b)
rootStep b = trans
  (F.doubleFloorCorrect (target b) (root b)
    (F.floorSquareRootSquareBelow (target b)) (F.floorSquareRootNextSquareStrict (target b)))
  (cong F.floorSquareRoot (sym (targetStep b)))

doubleLower : ∀ b → 2 * root b ≤ root (suc b)
doubleLower b = subst (2 * root b ≤_) (rootStep b)
  (F.doubleFloorLower (target b) (root b))

doubleUpper : ∀ b → suc (root (suc b)) ≤ 2 * suc (root b)
doubleUpper b = subst (λ r → suc r ≤ 2 * suc (root b)) (rootStep b)
  (F.doubleFloorUpper (target b) (root b))

lowerRoot upperRoot : Nat → Q.ℚᵘ
lowerRoot b = Q._/_ (Z.+_ (root b)) (scale b) {{NP.m^n≢0 2 b}}
upperRoot b = Q._/_ (Z.+_ (suc (root b))) (scale b) {{NP.m^n≢0 2 b}}

lowerStep : ∀ b → lowerRoot b Q.≤ lowerRoot (suc b)
lowerStep b = Order.natFractionLe
  (Move.move
    (solve 2 (λ r s → r :* (con 2 :* s) := (con 2 :* r) :* s)
      refl (root b) (scale b))
    refl (NP.*-mono-≤ (doubleLower b) NP.≤-refl))

upperStep : ∀ b → upperRoot (suc b) Q.≤ upperRoot b
upperStep b = Order.natFractionLe
  (Move.move refl
    (solve 2 (λ r s → r :* (con 2 :* s) := (con 2 :* r) :* s)
      refl (suc (root b)) (scale b))
    (NP.*-mono-≤ (doubleUpper b) NP.≤-refl))

lowerMono : ∀ {b c} → b ≤′ c → lowerRoot b Q.≤ lowerRoot c
lowerMono ≤′-refl = QP.≤-refl
lowerMono (≤′-step {n = c} h) = QP.≤-trans (lowerMono h) (lowerStep c)

upperAnti : ∀ {b c} → b ≤′ c → upperRoot c Q.≤ upperRoot b
upperAnti ≤′-refl = QP.≤-refl
upperAnti (≤′-step {n = c} h) = QP.≤-trans (upperStep c) (upperAnti h)

-- Reflect the rational comparisons back to the literal Nat cross chart.
lowerCross : ∀ b c sp tp → scale b ≡ suc sp → scale c ≡ suc tp →
  b ≤ c → root b * suc tp ≤ root c * suc sp
lowerCross b c sp tp se te h with lowerMono (NP.≤⇒≤′ h)
... | q rewrite se | te with q
... | Q.*≤* (Z.+≤+ v) = v

upperCross : ∀ b c sp tp → scale b ≡ suc sp → scale c ≡ suc tp →
  b ≤ c → suc (root c) * suc sp ≤ suc (root b) * suc tp
upperCross b c sp tp se te h with upperAnti (NP.≤⇒≤′ h)
... | q rewrite se | te with q
... | Q.*≤* (Z.+≤+ v) = v

-- n is the predecessor of the number of included terms.
-- Select k=41*(n+b), so the ORIGINAL index is n+b and its
-- root precision k+2 is at least b. Either parameter can dominate.
cofinal : Nat → Nat → Nat
cofinal n b = Period.stage (n + b)

indexGrow : ∀ n b → n ≤ W.idx (cofinal n b)
indexGrow n b rewrite Period.idxStage (n + b) = NP.m≤m+n n b

bitsGrow : ∀ n b → b ≤ CH.rootBits (cofinal n b)
bitsGrow n b = NP.≤-trans (NP.m≤n+m b n)
  (NP.≤-trans (Period.stageGrow (n + b)) (NP.m≤m+n (cofinal n b) 2))

adaptive : Nat → Nat → Nat → CH.Interval
adaptive n sp r = CH.interval (CH.endpoint sp r (W.highV n))
  (CH.endpoint sp (suc r) (W.lowV n))

-- The adaptive rectangle contains a particular original native window.
-- This is the substantive membership weld, not equality of schedules.
containsNative : ∀ n b sp → scale b ≡ suc sp →
  (CH.lower (adaptive n sp (root b)) Q.≤ Native.L (cofinal n b))
  × (Native.U (cofinal n b) Q.≤ CH.upper (adaptive n sp (root b)))
containsNative n b sp se
  with T.successorWitness (CH.rootScale (cofinal n b))
    (NP.m^n≢0 2 (CH.rootBits (cofinal n b)))
... | tp , te rewrite W.windowEq (cofinal n b) tp te =
  W.cornerMono sp tp (root b) (CH.rootNumerator (cofinal n b))
    (W.highV n) (W.highV (W.idx (cofinal n b)))
    (lowerCross b (CH.rootBits (cofinal n b)) sp tp se te (bitsGrow n b))
    (W.highAnti n (W.idx (cofinal n b)) (indexGrow n b)) ,
  W.cornerMono tp sp (suc (CH.rootNumerator (cofinal n b))) (suc (root b))
    (W.lowV (W.idx (cofinal n b))) (W.lowV n)
    (upperCross b (CH.rootBits (cofinal n b)) sp tp se te (bitsGrow n b))
    (W.lowMono n (W.idx (cofinal n b)) (indexGrow n b))

-- Admit an independently computed root by its strict integer sandwich.
-- No evaluation of the reference root algorithm is required in the proof.
rootReadback : ∀ b r → r * r ≤ target b →
  target b < suc r * suc r → r ≡ root b
rootReadback b r = F.floorSquareRootUnique (target b) r

module From (sameReal : R._≃_ Native.chudnovskyReal Machin.bishopMachinPi) where
  module Decimal = Floor.From sameReal

  member : ∀ n b sp r → scale b ≡ suc sp →
    r * r ≤ target b → target b < suc r * suc r →
    (R._≤_ (R._⋆ (CH.lower (adaptive n sp r))) Machin.bishopMachinPi)
    × (R._≤_ Machin.bishopMachinPi (R._⋆ (CH.upper (adaptive n sp r))))
  member n b sp r se lo hi rewrite rootReadback b r lo hi
    with containsNative n b sp se
  ... | lower , upper =
    RP.≤-trans (RP.p≤q⇒p⋆≤q⋆ _ _ lower)
      (RP.≤-respʳ-≃ sameReal (Native.lowerMember (cofinal n b))) ,
    RP.≤-trans (RP.≤-respˡ-≃ sameReal (Native.upperMember (cofinal n b)))
      (RP.p≤q⇒p⋆≤q⋆ _ _ upper)

  -- Backend high/low positive sums can be unreduced or cross-cancelled.
  -- Require both exact cross inequalities against the sorted native views;
  -- do not compare raw integers or assume identical normalization.
  receiptWindow : Nat → Nat → CH.PositiveSum → CH.PositiveSum → CH.Interval
  receiptWindow sp r lo hi = CH.interval (CH.endpoint sp r hi) (CH.endpoint sp (suc r) lo)

  receiptMember : ∀ n b sp r lo hi → scale b ≡ suc sp →
    r * r ≤ target b → target b < suc r * suc r →
    W.ViewLe (W.highV n) hi → W.ViewLe lo (W.lowV n) →
    (R._≤_ (R._⋆ (CH.lower (receiptWindow sp r lo hi))) Machin.bishopMachinPi)
    × (R._≤_ Machin.bishopMachinPi (R._⋆ (CH.upper (receiptWindow sp r lo hi))))
  receiptMember n b sp r lo hi se rl ru highBound lowBound
    with member n b sp r se rl ru
  ... | lower , upper =
    RP.≤-trans (RP.p≤q⇒p⋆≤q⋆ _ _
      (W.cornerMono sp sp r r hi (W.highV n) NP.≤-refl highBound)) lower ,
    RP.≤-trans upper (RP.p≤q⇒p⋆≤q⋆ _ _
      (W.cornerMono sp sp (suc r) (suc r) (W.lowV n) lo NP.≤-refl lowBound))

  bucketFromReceipt : ∀ n b sp r lo hi decimalScale x →
    scale b ≡ suc sp →
    r * r ≤ target b → target b < suc r * suc r →
    W.ViewLe (W.highV n) hi → W.ViewLe lo (W.lowV n) →
    Q._<_ Q.0ℚᵘ decimalScale →
    Q._≤_ (x Q./ 1) (decimalScale Q.* CH.lower (receiptWindow sp r lo hi)) →
    Q._<_ (decimalScale Q.* CH.upper (receiptWindow sp r lo hi)) (Z._+_ x (Z.+_ 1) Q./ 1) →
    Decimal.Bucket decimalScale x
  bucketFromReceipt n b sp r lo hi decimalScale x se rl ru hb lb pos dl du
    with receiptMember n b sp r lo hi se rl ru hb lb
  ... | lower , upper =
    let nn = RP.0≤x⇒nonNegx (RP.<⇒≤ (RP.p<q⇒p⋆<q⋆ _ _ pos))
    in RP.≤-trans
      (RP.≤-respʳ-≃ (RP.⋆-distrib-* decimalScale (CH.lower (receiptWindow sp r lo hi)))
        (RP.p≤q⇒p⋆≤q⋆ _ _ dl))
      (RP.*-monoˡ-≤-nonNeg lower nn) ,
      RP.≤-<-trans (RP.*-monoˡ-≤-nonNeg upper nn)
        (RP.<-respˡ-≃ (RP.⋆-distrib-* decimalScale (CH.upper (receiptWindow sp r lo hi)))
          (RP.p<q⇒p⋆<q⋆ _ _ du))

-- Compare actual adjacent backend prefixes in their own normalization.
-- The two cross equalities preserve the signed source arithmetic's
-- positive T/Q view; no assumption on the sorting branch is required.
record SamePrefix (x y : CH.PositiveSum) : Set where
  field
    cross : CH.num x * CH.den y ≡ CH.num y * CH.den x

forwardLe : ∀ {x y} → SamePrefix x y → W.ViewLe x y
forwardLe h = NP.≤-reflexive (SamePrefix.cross h)

backwardLe : ∀ {x y} → SamePrefix x y → W.ViewLe y x
backwardLe h = NP.≤-reflexive (sym (SamePrefix.cross h))

viewTrans : ∀ {x y z} → W.ViewLe x y → W.ViewLe y z → W.ViewLe x z
viewTrans {x} {y} {z} a b =
  W.orderToView x z (QP.≤-trans (W.viewToOrder x y a) (W.viewToOrder y z b))

lowBackend highBackend : CH.PositiveSum → CH.PositiveSum → CH.PositiveSum
lowBackend x y with (CH.num x * CH.den y) NP.≤? (CH.num y * CH.den x)
... | yes _ = x
... | no _ = y
highBackend x y with (CH.num x * CH.den y) NP.≤? (CH.num y * CH.den x)
... | yes _ = y
... | no _ = x

-- Closed, including equality/touching: only the actual cross
-- ordering selects the corner. Even if the native and backend
-- normalizations differ, the high/low comparisons follow.
sortedBounds : ∀ n x y → SamePrefix x (W.v n) → SamePrefix y (W.v (suc n)) →
  W.ViewLe (W.highV n) (highBackend x y) × W.ViewLe (lowBackend x y) (W.lowV n)
sortedBounds n x y hx hy
  with (CH.num (W.v n) * CH.den (W.v (suc n))) NP.≤?
       (CH.num (W.v (suc n)) * CH.den (W.v n))
     | (CH.num x * CH.den y) NP.≤? (CH.num y * CH.den x)
... | yes a | yes b = backwardLe hy , forwardLe hx
... | yes a | no b =
  viewTrans (backwardLe hy) (NP.≰⇒≥ b) ,
  viewTrans (NP.≰⇒≥ b) (forwardLe hx)
... | no a | yes b =
  viewTrans (backwardLe hx) b , viewTrans b (forwardLe hy)
... | no a | no b = backwardLe hx , forwardLe hy

module FromPrefixes (sameReal : R._≃_ Native.chudnovskyReal Machin.bishopMachinPi) where
  module G = From sameReal

  -- Full adaptive acceptance from actual adjacent prefix ratios.
  -- Proof-producing backend must still supply these finite ratio
  -- certificates (or stronger original merge-tree receipts).
  bucket : ∀ n b sp r x y decimalScale digit →
    scale b ≡ suc sp →
    r * r ≤ target b → target b < suc r * suc r →
    SamePrefix x (W.v n) → SamePrefix y (W.v (suc n)) →
    Q._<_ Q.0ℚᵘ decimalScale →
    Q._≤_ (digit Q./ 1) (decimalScale Q.* CH.lower (G.receiptWindow sp r (lowBackend x y) (highBackend x y))) →
    Q._<_ (decimalScale Q.* CH.upper (G.receiptWindow sp r (lowBackend x y) (highBackend x y)))
          (Z._+_ digit (Z.+_ 1) Q./ 1) →
    G.Decimal.Bucket decimalScale digit
  bucket n b sp r x y decimalScale digit se rl ru hx hy pos dl du
    with sortedBounds n x y hx hy
  ... | hb , lb = G.bucketFromReceipt n b sp r (lowBackend x y) (highBackend x y)
    decimalScale digit se rl ru hb lb pos dl du
