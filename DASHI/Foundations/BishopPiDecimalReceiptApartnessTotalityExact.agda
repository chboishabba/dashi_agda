module DASHI.Foundations.BishopPiDecimalReceiptApartnessTotalityExact where

-- Constructive finite cutoff from literal Bishop apartness witnesses.
-- Source-written; kernel pending. The only external mathematical input
-- is the signed rational-boundary apartness of the actual native real.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_≤_; _<_; _^_; _⊔_; z≤n; s≤s; NonZero)
open import Data.Nat.DivMod using (m%n<n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (tt)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable.Core using (toWitness)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)
import Data.Nat.Properties as NP
import Data.Integer.Base as Z
import Data.Rational.Unnormalised as Q
import Data.Rational.Unnormalised.Properties as QP
import Real as R
import RealProperties as RP
import DASHI.Foundations.BishopChudnovskyNativeRealExact as Native
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.BishopChudnovskyWidthReflectionExact as Width
import DASHI.Foundations.BishopChudnovskyWindowNestingExact as W
import DASHI.Foundations.BishopChudnovskyOverlapBudgetExact as Budget
import DASHI.Foundations.BishopChudnovskyAdaptiveDyadicWindowExact as A
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as C
import DASHI.Foundations.BishopPiDecimalCanonicalReceiptProducerExact as P
import DASHI.Foundations.BishopPiDecimalSourceCylinderExact as S

-- Actual vendored Real.pos* contains a rational strict-gap witness
-- at n=suc i. The original subtraction samples at 2*n; its sequence
-- is exactly the literal midpoint minus the embedded constant.
widthSmall : ∀ i → Budget.literalWidth (2 * suc i) Q.≤ (Z.+_ 1 Q./ suc i)
widthSmall i = QP.≤-trans (Width.literalWidthBound (2 * suc i))
  (Native.dyadicBelowInv (suc i) (2 * suc i) (Native.twiceBound (suc i)))

lowerEscape : ∀ q → R._<_ (R._⋆ q) Native.chudnovskyReal →
  Σ Nat (λ k → q Q.< Native.L k)
lowerEscape q (R.pos* (i , gap)) =
  (2 * suc i) , QP.≰⇒> (λ h →
    QP.<-irrefl QP.≃-refl
      (QP.<-≤-trans gap
        (QP.≤-trans
          (Native.differenceBound (proj₂ (Native.midInside (2 * suc i))) h)
          (widthSmall i))))

upperEscape : ∀ q → R._<_ Native.chudnovskyReal (R._⋆ q) →
  Σ Nat (λ k → Native.U k Q.< q)
upperEscape q (R.pos* (i , gap)) =
  (2 * suc i) , QP.≰⇒> (λ h →
    QP.<-irrefl QP.≃-refl
      (QP.<-≤-trans gap
        (QP.≤-trans
          (Native.differenceBound h (proj₁ (Native.midInside (2 * suc i))))
          (widthSmall i))))

Avoid : Q.ℚᵘ → Nat → Set
Avoid q k = (q Q.< Native.L k) ⊎ (Native.U k Q.< q)

avoidFromApartness : ∀ q →
  R._≄_ (R._⋆ q) Native.chudnovskyReal →
  Σ Nat (Avoid q)
avoidFromApartness q (inj₁ lo) with lowerEscape q lo
... | k , h = k , inj₁ h
avoidFromApartness q (inj₂ hi) with upperEscape q hi
... | k , h = k , inj₂ h

avoidLater : ∀ q k j → k ≤ j → Avoid q k → Avoid q j
avoidLater q k j le (inj₁ lo) =
  inj₁ (QP.<-≤-trans lo (W.windowLowerMono (NP.≤⇒≤′ le)))
avoidLater q k j le (inj₂ hi) =
  inj₂ (QP.≤-<-trans (W.windowUpperAnti (NP.≤⇒≤′ le)) hi)

boundary : Nat → Nat → Q.ℚᵘ
boundary L p = Q._/_ (Z.+_ p) (10 ^ L) {{NP.m^n≢0 10 L}}

-- Need only decimal rationals, not a general irrationality oracle.
DecimalApartness : Set
DecimalApartness = ∀ L p → R._≄_ (R._⋆ (boundary L p)) Native.chudnovskyReal

-- Finite uniform cutoff by maximum, not excluded-middle choice over
-- an infinite sequence. Includes zero and the last boundary.
allAvoid : DecimalApartness → ∀ L B →
  Σ Nat (λ k → ∀ p → p ≤ B → Avoid (boundary L p) k)
allAvoid apart L zero with avoidFromApartness (boundary L zero) (apart L zero)
... | k , h = k , λ { zero _ → h ; (suc p) () }
allAvoid apart L (suc B)
  with allAvoid apart L B | avoidFromApartness (boundary L (suc B)) (apart L (suc B))
... | i , lo | j , hi = i ⊔ j , pay
  where
  pay : ∀ p → p ≤ suc B → Avoid (boundary L p) (i ⊔ j)
  pay p bound with p NP.≤? B
  ... | yes h = avoidLater (boundary L p) i (i ⊔ j) (NP.m≤m⊔n i j) (lo p h)
  ... | no h with NP.≤-antisym bound (NP.≰⇒> h)
  ... | refl = avoidLater (boundary L (suc B)) j (i ⊔ j) (NP.m≤n⊔m j i) hi

-- Original native stage is itself an admitted adaptive rectangle.
nAt bAt : Nat → Nat
nAt = W.idx
bAt = CH.rootBits

loView hiView : Nat → CH.PositiveSum
loView k = A.lowBackend (W.v (nAt k)) (W.v (suc (nAt k)))
hiView k = A.highBackend (W.v (nAt k)) (W.v (suc (nAt k)))

spAt : Nat → Nat
spAt k = P.sp (bAt k)

rootAt : Nat → Nat
rootAt k = CH.rootNumerator k

a d u v : Nat → Nat
a k = C.lowerA (rootAt k) (hiView k)
d k = C.lowerDPred (spAt k) (hiView k)
u k = C.lowerA (suc (rootAt k)) (loView k)
v k = C.lowerDPred (spAt k) (loView k)

loViewEq : ∀ k → loView k ≡ W.lowV (nAt k)
loViewEq k with CH.num (W.v (nAt k)) * CH.den (W.v (suc (nAt k))) NP.≤?
  (CH.num (W.v (suc (nAt k))) * CH.den (W.v (nAt k)))
... | yes _ = refl
... | no _ = refl

hiViewEq : ∀ k → hiView k ≡ W.highV (nAt k)
hiViewEq k with CH.num (W.v (nAt k)) * CH.den (W.v (suc (nAt k))) NP.≤?
  (CH.num (W.v (suc (nAt k))) * CH.den (W.v (nAt k)))
... | yes _ = refl
... | no _ = refl

endpointExact : ∀ s r x → CH.endpoint s r x ≡
  Q._/_ (Z.+_ (C.lowerA r x)) (suc (C.lowerDPred s x))
endpointExact s r x rewrite C.lowerDIsActual s x = refl

nativeLo : ∀ k → Native.L k ≡ Q._/_ (Z.+_ (a k)) (suc (d k))
nativeLo k = trans
  (cong CH.lower (W.windowEq k (spAt k) (proj₂ (P.scaleWitness (bAt k)))))
  (trans (cong (CH.endpoint (spAt k) (rootAt k)) (sym (hiViewEq k)))
    (endpointExact (spAt k) (rootAt k) (hiView k)))

nativeHi : ∀ k → Native.U k ≡ Q._/_ (Z.+_ (u k)) (suc (v k))
nativeHi k = trans
  (cong CH.upper (W.windowEq k (spAt k) (proj₂ (P.scaleWitness (bAt k)))))
  (trans (cong (CH.endpoint (spAt k) (suc (rootAt k))) (sym (loViewEq k)))
    (endpointExact (spAt k) (suc (rootAt k)) (loView k)))

prefixAt : Nat → Nat → Nat
prefixAt L k = C.prefix (a k) (d k) L

-- Floor lower and strict upper, both on the original rational lower
-- endpoint. Strictness comes from Euclidean remainder < denominator.
prefixUpper : ∀ a d j → C.scaleNumerator a j < suc (C.prefix a d j) * suc d
prefixUpper a d j = subst
  (λ x → x < suc (C.prefix a d j) * suc d)
  (sym (C.decompose (C.scaleNumerator a j) d))
  (NP.+-mono-≤ (m%n<n (C.scaleNumerator a j) (suc d)) NP.≤-refl)

floorLower : ∀ L k → boundary L (prefixAt L k) Q.≤ Native.L k
floorLower L k rewrite nativeLo k =
  Q.*≤* (Z.+≤+ (subst (prefixAt L k * suc (d k) ≤_)
    (trans (C.scaleNumeratorPower (a k) L) (NP.*-comm (10 ^ L) (a k)))
    (C.lowerCross (a k) (d k) L)))

floorUpper : ∀ L k → Native.L k Q.< boundary L (suc (prefixAt L k))
floorUpper L k rewrite nativeLo k =
  Q.*<* (Z.+<+ (subst (_< suc (prefixAt L k) * suc (d k))
    (trans (C.scaleNumeratorPower (a k) L) (NP.*-comm (10 ^ L) (a k)))
    (prefixUpper (a k) (d k) L)))

-- Coarse bound from the literal first original window, not an
-- assumption about the unknown real. Small closed rational reduction.
upperZeroFour : Native.U zero Q.< (Z.+_ 4 Q./ 1)
upperZeroFour = toWitness {a? = Native.U zero QP.<? (Z.+_ 4 Q./ 1)} tt

upperFour : ∀ k → Native.U k Q.< (Z.+_ 4 Q./ 1)
upperFour k = QP.≤-<-trans (W.windowUpperAnti (NP.≤⇒≤′ z≤n)) upperZeroFour

candidateBound : ∀ L k → suc (prefixAt L k) ≤ 4 * (10 ^ L)
candidateBound L k with QP.≤-<-trans (floorLower L k)
  (QP.≤-<-trans (W.windowOrdered k) (upperFour k))
... | Q.*<* (Z.+<+ h) =
  subst (_< 4 * (10 ^ L)) (NP.*-identityʳ (prefixAt L k)) h

upperToGood : ∀ L k → Native.U k Q.< boundary L (suc (prefixAt L k)) →
  P.stageGood L (nAt k) (bAt k)
upperToGood L k h rewrite nativeHi k with h
... | Q.*<* (Z.+<+ p) =
  subst (_< suc (prefixAt L k) * suc (v k))
    (trans (NP.*-comm (u k) (10 ^ L)) (sym (C.scaleNumeratorPower (u k) L))) p

-- Whole endpoint: choose a single stage clearing ALL candidate
-- decimal boundaries, then only the actual quotient's successor
-- matters. The wrong side contradicts the exact Euclidean floor.
terminationFromApartness : DecimalApartness → P.CanonicalTermination
terminationFromApartness apart L with allAvoid apart L (4 * (10 ^ L))
... | k , clear with clear (suc (prefixAt L k)) (candidateBound L k)
... | inj₁ lo = ⊥-elim (QP.<-irrefl QP.≃-refl (QP.<-trans lo (floorUpper L k)))
... | inj₂ hi = nAt k , bAt k , upperToGood L k hi

receiptsFromApartness : DecimalApartness → ∀ L → S.DeepReceipt L
receiptsFromApartness apart = P.totalFromTermination (terminationFromApartness apart)


-- Observation horizon and root precision remain independent. Increase
-- the original stage to at least L before reading any boundary.
PaddedReceipt : Nat → Set
PaddedReceipt L = Σ (S.DeepReceipt L) (λ t → L ≤ S.DeepReceipt.b t)

paddedFromApartness : DecimalApartness → ∀ L → PaddedReceipt L
paddedFromApartness apart L with allAvoid apart L (4 * (10 ^ L))
... | k , clear with avoidLater (boundary L (suc (prefixAt L (k + L))))
  k (k + L) (NP.m≤m+n k L)
  (clear (suc (prefixAt L (k + L))) (candidateBound L (k + L)))
... | inj₁ lo = ⊥-elim
  (QP.<-irrefl QP.≃-refl (QP.<-trans lo (floorUpper L (k + L))))
... | inj₂ hi =
  P.receipt L (nAt (k + L)) (bAt (k + L)) (upperToGood L (k + L) hi) ,
  NP.≤-trans (NP.m≤n+m L k) (NP.m≤m+n (k + L) 2)
