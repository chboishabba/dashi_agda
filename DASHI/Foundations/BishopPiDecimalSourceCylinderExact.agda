module DASHI.Foundations.BishopPiDecimalSourceCylinderExact where

-- Source-written, kernel pending. Finite source cylinders on the actual
-- rational endpoint; reuse the Paper 9 carry and Bishop floor owners.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_^_; _≤_; _<_; NonZero; z≤n; s≤s; ≢-nonZero⁻¹)
open import Data.Nat.DivMod using (_%_; m%n<n; m/n*n≤m;
  [m+kn]%n≡m%n; m<n⇒m%n≡m)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym; subst)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Relation.Nullary using (yes; no)
open open import Data.Empty using (⊥-elim)
import Data.Integer.Base as Z
import Data.Rational.Unnormalised as Q
import DASHI.Foundations.BishopMachinArctanConstructionExact as Machin
import Real as R
import RealProperties as RP
import DASHI.Foundations.BishopNatEmbeddingMonotoneExact as Embed
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.BishopChudnovskyAdaptiveDyadicWindowExact as A
import DASHI.Foundations.BishopChudnovskyWindowNestingExact as W
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as C
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as N
import DASHI.Core.FiniteProjectedKernelDiscrepancyExact as Gap

scaleShift : ∀ a j m →
  C.scaleNumerator a (j + m) ≡ C.scaleNumerator (C.scaleNumerator a j) m
scaleShift a j zero rewrite NP.+-identityʳ j = refl
scaleShift a j (suc m) rewrite NP.+-suc j m =
  cong (10 *_) (scaleShift a j m)

scaleDecompose : ∀ a d m →
  C.scaleNumerator a m ≡
  C.scaleNumerator (C.rem a d) m + (C.quot a d * (10 ^ m)) * suc d
scaleDecompose a d m =
  trans (C.scaleNumeratorPower a m)
    (trans (cong ((10 ^ m) *_) (C.decompose a d))
      (trans
        (solve 4 (λ b r q D → b :* (r :+ q :* D)
          := b :* r :+ (q :* b) :* D) refl
          (10 ^ m) (C.rem a d) (C.quot a d) (suc d))
        (cong (λ v → v + (C.quot a d * (10 ^ m)) * suc d)
          (sym (C.scaleNumeratorPower (C.rem a d) m)))))

cylinder : Nat → Nat → Nat → Nat
cylinder a d m = C.quot (C.scaleNumerator (C.rem a d) m) d

cylinderBound : ∀ a d m → cylinder a d m < 10 ^ m
cylinderBound a d m = NP.*-cancelʳ-< (suc d) (cylinder a d m) (10 ^ m)
  (NP.≤-<-trans (m/n*n≤m (C.scaleNumerator (C.rem a d) m) (suc d))
    (subst (λ x → x < (10 ^ m) * suc d)
      (sym (C.scaleNumeratorPower (C.rem a d) m))
      (NP.*-monoʳ-< (10 ^ m) {{NP.m^n≢0 10 m}} (m%n<n a (suc d)))))

scaleQuotient : ∀ a d m →
  C.quot (C.scaleNumerator a m) d ≡ cylinder a d m + C.quot a d * (10 ^ m)
scaleQuotient a d m =
  trans (cong (λ x → C.quot x d) (scaleDecompose a d m))
    (+-quot (C.scaleNumerator (C.rem a d) m) (C.quot a d * (10 ^ m)) d)
  where
  +-quot : ∀ x q d → C.quot (x + q * suc d) d ≡ C.quot x d + q
  +-quot x q d =
    trans (cong (λ v → C.quot (v + q * suc d) d) (C.decompose x d))
      (trans
        (cong (λ v → C.quot v d)
          (solve 4 (λ r p q D → (r :+ p :* D) :+ q :* D
            := r :+ (p :+ q) :* D) refl (C.rem x d) (C.quot x d) q (suc d)))
        (C.readQuot (C.quot x d + q) (C.rem x d) d (m%n<n x (suc d))))

modRead : ∀ x b → .{{_ : NonZero b}} → N.remainder b x ≡ x % b
modRead x (suc b) = refl

windowReadback : ∀ a d j m →
  N.window (C.prefix a d) m j ≡ cylinder (C.scaleNumerator a j) d m
windowReadback a d j m =
  let instance nz = NP.m^n≢0 10 m
      z = C.scaleNumerator a j
      B = 10 ^ m
  in trans (modRead (C.prefix a d (j + m)) B)
    (trans (cong (λ x → C.quot x d % B) (scaleShift a j m))
      (trans (cong (_% B) (scaleQuotient z d m))
        (trans ([m+kn]%n≡m%n (cylinder z d m) (C.quot z d) B)
          (m<n⇒m%n≡m (cylinderBound z d m)))))

-- Reflect the computed natural cross inequalities into the literal
-- unnormalised rational endpoint. No second floor calculation.
scalePositive : ∀ j → Q._<_ Q.0ℚᵘ (N.decimalScale j)
scalePositive j = Q.*<* (Z.+<+ (NP.m^n>0 10 j))

-- Explicit endpoint reflection. Right/left multiplication by 1 is
-- normalized using the standard library rather than an equality of
-- independently reduced rational representations.
lowerOrder : ∀ sp r hi j →
  Q._≤_ (Z.+_ (C.prefix (C.lowerA r hi) (C.lowerDPred sp hi) j) Q./ 1)
    (N.decimalScale j Q.* CH.endpoint sp r hi)
lowerOrder sp r hi j
  rewrite sym (C.lowerDIsActual sp hi)
        | NP.*-identityˡ (suc (C.lowerDPred sp hi))
        | NP.*-identityʳ ((10 ^ j) * C.lowerA r hi)
        | sym (C.scaleNumeratorPower (C.lowerA r hi) j) =
  Q.*≤* (Z.+≤+ (C.lowerCross (C.lowerA r hi) (C.lowerDPred sp hi) j))

upperOrder : ∀ sp r x y j → C.receiptUpperCross sp r x y j →
  Q._<_ (N.decimalScale j Q.* CH.endpoint sp (suc r) (A.lowBackend x y))
    (Z._+_ (Z.+_ (C.receiptPrefix sp r x y j)) (Z.+_ 1) Q./ 1)
upperOrder sp r x y j hi
  rewrite sym (C.lowerDIsActual sp (A.lowBackend x y))
        | NP.*-identityˡ (suc (C.lowerDPred sp (A.lowBackend x y)))
        | NP.*-identityʳ ((10 ^ j) * C.lowerA (suc r) (A.lowBackend x y))
        | NP.+-comm (C.receiptPrefix sp r x y j) 1
        | sym (C.scaleNumeratorPower (C.lowerA (suc r) (A.lowBackend x y)) j) =
  Q.*<* (Z.+<+ hi)

-- One original backend receipt at depth j+k certifies the actual
-- Bishop real bucket at every shallower j, including zero.
shallowBucket : ∀ n b sp r x y j k →
  A.scale b ≡ suc sp →
  r * r ≤ A.target b → A.target b < suc r * suc r →
  A.SamePrefix x (W.v n) → A.SamePrefix y (W.v (suc n)) →
  C.receiptUpperCross sp r x y (j + k) →
  N.Floor.Bucket (N.decimalScale j) (Z.+_ (C.receiptPrefix sp r x y j))
shallowBucket n b sp r x y j k se rl ru hx hy hi =
  C.receiptBucket n b sp r x y j se rl ru hx hy
    (scalePositive j) (lowerOrder sp r (A.highBackend x y) j)
    (upperOrder sp r x y j (C.receiptUpperAllShallow sp r x y j k hi))

-- Independent of the analytic existence problem: uniqueness of any
-- two admitted buckets follows from integer discreteness and strict upper.
bucketUnique : ∀ j p q →
  N.Floor.Bucket (N.decimalScale j) (Z.+_ p) →
  N.Floor.Bucket (N.decimalScale j) (Z.+_ q) → p ≡ q
bucketUnique j p q (pl , pu) (ql , qu) with p NP.≟ q
... | yes eq = eq
... | no neq with p NP.≤? q
... | yes le = ⊥-elim
  (RP.<-irrefl RP.≃-refl
    (RP.≤-<-trans
      (RP.≤-trans (Embed.natRealMonotone (NP.≤∧≢⇒< le neq)) ql)
      (subst (λ v → R._<_ (R._*_ (R._⋆ (N.decimalScale j))
        Machin.bishopMachinPi)
        (R._⋆ (Z.+_ v Q./ 1)))
        (NP.+-comm p 1) pu)))
... | no nle = ⊥-elim
  (RP.<-irrefl RP.≃-refl
    (RP.≤-<-trans
      (RP.≤-trans (Embed.natRealMonotone (NP.≰⇒> nle)) pl)
      (subst (λ v → R._<_ (R._*_ (R._⋆ (N.decimalScale j))
        Machin.bishopMachinPi)
        (R._⋆ (Z.+_ v Q./ 1)))
        (NP.+-comm q 1) qu)))


-- A receipt at one finite horizon, containing the actual backend data
-- and its cross certificates. No additional normality field.
record DeepReceipt (L : Nat) : Set where
  field
    n b sp r : Nat
    x y : CH.PositiveSum
    scaleEq : A.scale b ≡ suc sp
    rootLo : r * r ≤ A.target b
    rootHi : A.target b < suc r * suc r
    leftRatio : A.SamePrefix x (W.v n)
    rightRatio : A.SamePrefix y (W.v (suc n))
    upper : C.receiptUpperCross sp r x y L

shadow : ∀ {L} → DeepReceipt L → Nat → Nat
shadow t = C.receiptPrefix (DeepReceipt.sp t) (DeepReceipt.r t)
  (DeepReceipt.x t) (DeepReceipt.y t)

certifyShadow : ∀ j k (t : DeepReceipt (j + k)) →
  N.Floor.Bucket (N.decimalScale j) (Z.+_ (shadow t j))
certifyShadow j k t = shallowBucket (DeepReceipt.n t) (DeepReceipt.b t)
  (DeepReceipt.sp t) (DeepReceipt.r t) (DeepReceipt.x t) (DeepReceipt.y t)
  j k (DeepReceipt.scaleEq t) (DeepReceipt.rootLo t) (DeepReceipt.rootHi t)
  (DeepReceipt.leftRatio t) (DeepReceipt.rightRatio t) (DeepReceipt.upper t)

-- The proof-producing receipt family is still an explicit input.
-- No axiom claiming it exists and no search termination inferred.
certifiedFromReceipts : (∀ L → DeepReceipt L) → N.CertifiedPrefixes
certifiedFromReceipts family = record
  { prefix = λ j → shadow (family j) j
  ; certified = λ j → atHorizon j (family j)
  }
  where
  atHorizon : ∀ j (t : DeepReceipt j) →
    N.Floor.Bucket (N.decimalScale j) (Z.+_ (shadow t j))
  atHorizon j t = shallowBucket
    (DeepReceipt.n t) (DeepReceipt.b t) (DeepReceipt.sp t) (DeepReceipt.r t)
    (DeepReceipt.x t) (DeepReceipt.y t) j zero
    (DeepReceipt.scaleEq t) (DeepReceipt.rootLo t) (DeepReceipt.rootHi t)
    (DeepReceipt.leftRatio t) (DeepReceipt.rightRatio t)
    (subst (C.receiptUpperCross (DeepReceipt.sp t) (DeepReceipt.r t)
      (DeepReceipt.x t) (DeepReceipt.y t))
      (sym (NP.+-identityʳ j)) (DeepReceipt.upper t))

-- Same-real uniqueness binds independent finite shadows to the one
-- original certified family, at any common certified depth.
shadowAgreement : ∀ (p : N.CertifiedPrefixes) j k
  (t : DeepReceipt (j + k)) →
  shadow t j ≡ N.CertifiedPrefixes.prefix p j
shadowAgreement p j k t =
  bucketUnique j (shadow t j) (N.CertifiedPrefixes.prefix p j)
    (certifyShadow j k t) (N.CertifiedPrefixes.certified p j)


shadowAtBound : ∀ (p : N.CertifiedPrefixes) j L
  (t : DeepReceipt L) → j ≤ L →
  shadow t j ≡ N.CertifiedPrefixes.prefix p j
shadowAtBound p j L t le with NP.m≤n⇒∃[o]m+o≡n le
... | k , eq = bucketUnique j (shadow t j) (N.CertifiedPrefixes.prefix p j)
  (shallowBucket (DeepReceipt.n t) (DeepReceipt.b t) (DeepReceipt.sp t)
    (DeepReceipt.r t) (DeepReceipt.x t) (DeepReceipt.y t) j k
    (DeepReceipt.scaleEq t) (DeepReceipt.rootLo t) (DeepReceipt.rootHi t)
    (DeepReceipt.leftRatio t) (DeepReceipt.rightRatio t)
    (subst (C.receiptUpperCross (DeepReceipt.sp t) (DeepReceipt.r t)
      (DeepReceipt.x t) (DeepReceipt.y t)) (sym eq) (DeepReceipt.upper t)))
  (N.CertifiedPrefixes.certified p j)

-- A total proof of equality on a finite range; no assumption on the
-- unrelated infinite tail of the rational shadow.
sumBoundedCong : ∀ n (f g : Nat → Nat) →
  (∀ i → i < n → f i ≡ g i) → N.sum n f ≡ N.sum n g
sumBoundedCong zero f g eq = refl
sumBoundedCong (suc n) f g eq =
  cong₂ _+_ (eq zero (s≤s z≤n))
    (sumBoundedCong n (λ i → f (suc i)) (λ i → g (suc i))
      (λ i lt → eq (suc i) (s≤s lt)))

shadowCount : ∀ (p : N.CertifiedPrefixes) n m w (t : DeepReceipt (n + m)) →
  N.count (shadow t) m w n ≡ N.count (N.CertifiedPrefixes.prefix p) m w n
shadowCount p n m w t =
  sumBoundedCong n
    (λ i → N.indicator (N.window (shadow t) m i) w)
    (λ i → N.indicator (N.window (N.CertifiedPrefixes.prefix p) m i) w)
    (λ i lt → cong (λ x → N.indicator (N.remainder (10 ^ m) x) w)
      (shadowAtBound p (i + m) (n + m) t
        (NP.+-mono-≤ (NP.<⇒≤ lt) NP.≤-refl)))

shadowDiscrepancy : ∀ (p : N.CertifiedPrefixes) n m w (t : DeepReceipt (n + m)) →
  N.discrepancy (shadow t) m w n ≡
  N.discrepancy (N.CertifiedPrefixes.prefix p) m w n
shadowDiscrepancy p n m w t =
  cong (λ x → Gap.natAbsDiff ((10 ^ m) * x) n) (shadowCount p n m w t)

-- Literal all-horizon source endpoint, no new probabilistic semantics.
-- The only remaining asymptotic obligation is a bound for the actual
-- finite shadows (one backend receipt per sufficiently deep horizon).
SourceNormal : (∀ L → DeepReceipt L) → Set
SourceNormal family = ∀ m w → w < 10 ^ m → ∀ k →
  Σ Nat (λ cutoff → ∀ n → cutoff ≤ n →
    suc k * N.discrepancy (shadow (family (suc n + m))) m w (suc n) ≤ suc n)

sourceNormalForward : ∀ family → SourceNormal family →
  N.PiDecimalNormal (certifiedFromReceipts family)
sourceNormalForward family pay m w bound k with pay m w bound k
... | cutoff , estimate = cutoff , λ n le →
  subst (λ x → suc k * x ≤ suc n)
    (shadowDiscrepancy (certifiedFromReceipts family) (suc n) m w (family (suc n + m)))
    (estimate n le)

sourceNormalBackward : ∀ family → N.PiDecimalNormal (certifiedFromReceipts family) →
  SourceNormal family
sourceNormalBackward family pay m w bound k with pay m w bound k
... | cutoff , estimate = cutoff , λ n le →
  subst (λ x → suc k * x ≤ suc n)
    (sym (shadowDiscrepancy (certifiedFromReceipts family) (suc n) m w (family (suc n + m))))
    (estimate n le)
