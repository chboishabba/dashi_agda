module DASHI.Analysis.BishopMachinOriginalCayleyPrefixLimitExact where

-- Johl Brown / DASHI: actual Bishop convergence of the original
-- evaluated formal Cayley coefficients, at both original rational
-- Machin arguments. Reuse pinned Bishop powers, parity and embedding.
-- Distinct from identifying the NESTED source exp/atan limit.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_)
import Data.Rational.Base as Q
open Q using (ℚ; 0ℚ; 1ℚ; _*_; _+_)
import Data.Rational.Unnormalised as UQ
open UQ using (_/_)
import Data.Rational.Unnormalised.Properties as UQP
open import Relation.Nullary.Decidable.Core using (toWitness)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import Real as R
import RealProperties as RP
import Sequence as Seq
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as C
import DASHI.Foundations.BishopMachinOriginalCayleyRationalPointAlgebraExact as P
import DASHI.Analysis.BishopMachinOriginalCayleyFinitePrefixExact as F
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as B
import DASHI.Foundations.BishopEvenOddFullSequenceConvergenceExact as Parity
import DASHI.Physics.YangMills.BalabanClayGate4BishopHalfRadiusRealEstimatesExact as E
import DASHI.Analysis.BishopPowerFirstOrderDifferenceFactorisationExact as Power

module ErrorAt
  (t : ℚ) (target : C.RationalComplex)
  (law : C._*c_ (F.denom t) target ≡ F.numer t) where

  evenError : ∀ n → F.error t target (E.evenExponent n) ≡
    F.scale (F.power (F.ratio t) n) (F.error t target zero)
  evenError zero = sym (F.scaleUnit (F.error t target zero))
  evenError (suc n) = trans (F.errorTwo t target law (E.evenExponent n))
    (trans (cong (F.scale (F.ratio t)) (evenError n))
      (F.scaleCompose (F.ratio t) (F.power (F.ratio t) n) (F.error t target zero)))

  oddError : ∀ n → F.error t target (suc (E.evenExponent n)) ≡
    F.scale (F.power (F.ratio t) n) (F.error t target 1)
  oddError zero = sym (F.scaleUnit (F.error t target 1))
  oddError (suc n) = trans (F.errorTwo t target law (suc (E.evenExponent n)))
    (trans (cong (F.scale (F.ratio t)) (oddError n))
      (F.scaleCompose (F.ratio t) (F.power (F.ratio t) n) (F.error t target 1)))

embeddedPower : ∀ t n → R._≃_ (B.embedQ (F.power t n)) (R.pow (B.embedQ t) n)
embeddedPower t zero = RP.≃-refl
embeddedPower t (suc n) =
  RP.≃-trans (B.embedMultiply t (F.power t n))
    (RP.≃-trans (RP.*-cong RP.≃-refl (embeddedPower t n))
      (RP.*-comm (B.embedQ t) (R.pow (B.embedQ t) n)))

scaledPowerConverges : (r a : ℚ) →
  R._<_ (R.∣ B.embedQ r ∣) R.1ℝ →
  Seq._ConvergesTo_ (λ n → B.embedQ (F.power r n * a)) R.0ℝ
scaledPowerConverges r a inside =
  Seq.xₙ≃yₙ∧xₙ→x₀⇒yₙ→x₀
    (λ {(suc n) → RP.≃-symm
      (RP.≃-trans (B.embedMultiply (F.power r (suc n)) a)
        (RP.*-cong (embeddedPower r (suc n)) RP.≃-refl))})
    (R.0ℝ ,
      Seq.xₙ→x∧x≃y⇒xₙ→y
        (Seq.xₙyₙ→x₀y₀
          (R.0ℝ , Seq.∣r∣<1⇒rⁿ→0 inside)
          (B.embedQ a , Power.constantConverges (B.embedQ a)))
        (RP.*-zeroˡ (B.embedQ a)))

module Coordinate
  (t : ℚ) (target : C.RationalComplex)
  (law : C._*c_ (F.denom t) target ≡ F.numer t)
  (inside : R._<_ (R.∣ B.embedQ (F.ratio t) ∣) R.1ℝ)
  (project : C.RationalComplex → ℚ)
  (scaleLaw : ∀ s z → project (F.scale s z) ≡ s * project z)
  (subtractLaw : ∀ z w → project (C._-c_ z w) ≡ Q._-_ (project z) (project w))
  where

  module Err = ErrorAt t target law

  errorCoordinate : Nat → R.ℝ
  errorCoordinate n = B.embedQ (project (F.error t target n))

  evenLimit : Seq._ConvergesTo_ (λ n → errorCoordinate (E.evenExponent n)) R.0ℝ
  evenLimit =
    Seq.xₙ≃yₙ∧xₙ→x₀⇒yₙ→x₀
      (λ {(suc n) → congEmbed (sym (trans (cong project (Err.evenError (suc n)))
        (scaleLaw (F.power (F.ratio t) (suc n)) (F.error t target zero))))})
      (R.0ℝ , scaledPowerConverges (F.ratio t) (project (F.error t target zero)) inside)
    where
    congEmbed : ∀ {x y : ℚ} → x ≡ y → R._≃_ (B.embedQ x) (B.embedQ y)
    congEmbed refl = RP.≃-refl

  oddLimit : Seq._ConvergesTo_ (λ n → errorCoordinate (suc (E.evenExponent n))) R.0ℝ
  oddLimit =
    Seq.xₙ≃yₙ∧xₙ→x₀⇒yₙ→x₀
      (λ {(suc n) → congEmbed (sym (trans (cong project (Err.oddError (suc n)))
        (scaleLaw (F.power (F.ratio t) (suc n)) (F.error t target 1))))})
      (R.0ℝ , scaledPowerConverges (F.ratio t) (project (F.error t target 1)) inside)
    where
    congEmbed : ∀ {x y : ℚ} → x ≡ y → R._≃_ (B.embedQ x) (B.embedQ y)
    congEmbed refl = RP.≃-refl

  errorLimit : Seq._ConvergesTo_ errorCoordinate R.0ℝ
  errorLimit = Parity.originalBishopEvenOddLimitsGiveAllCutoffs errorCoordinate R.0ℝ evenLimit oddLimit

  reconstruct : ∀ n → project (F.error t target n) + project target ≡ project (F.prefix t n)
  reconstruct n =
    trans (cong (λ x → x + project target) (subtractLaw (F.prefix t n) target))
      (let a = project (F.prefix t n); b = project target in solve (a ∷ b ∷ []))

  prefixReadback : ∀ n → R._≃_
    (R._+_ (errorCoordinate n) (B.embedQ (project target)))
    (B.embedQ (project (F.prefix t n)))
  prefixReadback n =
    RP.≃-trans
      (RP.≃-symm (B.embedAdd (project (F.error t target n)) (project target)))
      (congEmbed (reconstruct n))
    where
    congEmbed : ∀ {x y : ℚ} → x ≡ y → R._≃_ (B.embedQ x) (B.embedQ y)
    congEmbed refl = RP.≃-refl

  prefixLimit : Seq._ConvergesTo_
    (λ n → B.embedQ (project (F.prefix t n))) (B.embedQ (project target))
  prefixLimit =
    Seq.xₙ≃yₙ∧xₙ→x₀⇒yₙ→x₀
      (λ {(suc n) → prefixReadback (suc n)})
      (B.embedQ (project target) ,
        Seq.xₙ→x∧x≃y⇒xₙ→y
          (Seq.xₙ+yₙ→x₀+y₀
            (R.0ℝ , errorLimit)
            (B.embedQ (project target) , Power.constantConverges (B.embedQ (project target))))
          (RP.+-identityˡ (B.embedQ (project target))))

realScale : ∀ s z → C.re (F.scale s z) ≡ s * C.re z
realScale s (C.complex a b) = refl

imagScale : ∀ s z → C.im (F.scale s z) ≡ s * C.im z
imagScale s (C.complex a b) = refl

realSubtract : ∀ z w → C.re (C._-c_ z w) ≡ Q._-_ (C.re z) (C.re w)
realSubtract (C.complex a b) (C.complex c d) = refl

imagSubtract : ∀ z w → C.im (C._-c_ z w) ≡ Q._-_ (C.im z) (C.im w)
imagSubtract (C.complex a b) (C.complex c d) = refl

PrefixConverges : ℚ → C.RationalComplex → Set
PrefixConverges t z =
  Seq._ConvergesTo_ (λ n → B.embedQ (C.re (F.prefix t n))) (B.embedQ (C.re z))
  ×
  Seq._ConvergesTo_ (λ n → B.embedQ (C.im (F.prefix t n))) (B.embedQ (C.im z))

prefixConverges : ∀ t z → C._*c_ (F.denom t) z ≡ F.numer t →
  R._<_ (R.∣ B.embedQ (F.ratio t) ∣) R.1ℝ → PrefixConverges t z
prefixConverges t z law inside =
  Coordinate.prefixLimit t z law inside C.re realScale realSubtract ,
  Coordinate.prefixLimit t z law inside C.im imagScale imagSubtract

-- Each original rational radius has an explicit strict Bishop bound.
negativeRadiusInside : (q : ℚ) →
  R._≤_ R.0ℝ (B.embedQ q) →
  R._<_ (B.embedQ q) R.1ℝ →
  R._<_ (R.∣ B.embedQ (Q.-_ q) ∣) R.1ℝ
negativeRadiusInside q nn below =
  RP.<-respˡ-≃
    (RP.≃-symm
      (RP.≃-trans (RP.∣-∣-cong (B.embedNegate q))
        (RP.≃-trans RP.∣-x∣≃∣x∣ (RP.0≤x⇒∣x∣≃x nn))))
    below

fiveInside : R._<_ (R.∣ B.embedQ (F.ratio P.oneFifth) ∣) R.1ℝ
fiveInside = negativeRadiusInside (Q._/_ (+ 1) 25)
  (RP.<⇒≤ (RP.p<q⇒p⋆<q⋆ UQ.0ℚᵘ (+ 1 / 25)
    (toWitness {a? = UQP._<?_ UQ.0ℚᵘ (+ 1 / 25)} _)))
  (RP.p<q⇒p⋆<q⋆ (+ 1 / 25) UQ.1ℚᵘ
    (toWitness {a? = UQP._<?_ (+ 1 / 25) UQ.1ℚᵘ} _))

twoThreeNineInside : R._<_ (R.∣ B.embedQ (F.ratio P.oneTwoHundredThirtyNinth) ∣) R.1ℝ
twoThreeNineInside = negativeRadiusInside (Q._/_ (+ 1) 57121)
  (RP.<⇒≤ (RP.p<q⇒p⋆<q⋆ UQ.0ℚᵘ (+ 1 / 57121)
    (toWitness {a? = UQP._<?_ UQ.0ℚᵘ (+ 1 / 57121)} _)))
  (RP.p<q⇒p⋆<q⋆ (+ 1 / 57121) UQ.1ℚᵘ
    (toWitness {a? = UQP._<?_ (+ 1 / 57121) UQ.1ℚᵘ} _))

fivePrefixLimit : PrefixConverges P.oneFifth P.cayleyAtOneFifth
fivePrefixLimit = prefixConverges P.oneFifth P.cayleyAtOneFifth P.originalCayleyFiveDenominatorEquation fiveInside

twoThreeNinePrefixLimit : PrefixConverges P.oneTwoHundredThirtyNinth P.cayleyAtOneTwoHundredThirtyNinth
twoThreeNinePrefixLimit = prefixConverges P.oneTwoHundredThirtyNinth P.cayleyAtOneTwoHundredThirtyNinth
  P.originalCayley239DenominatorEquation twoThreeNineInside
