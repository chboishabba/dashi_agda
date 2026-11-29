module DASHI.Physics.YangMills.YMClayW1ActualVariableWilsonSourceExact where

------------------------------------------------------------------------
-- SOURCE CALIBRATION / DASHI EXTENSION
--
-- Tadeusz Bałaban, "Averaging Operations for Lattice Gauge Theories",
-- Communications in Mathematical Physics 98 (1985), 17--51,
-- DOI: 10.1007/BF01211042; and "Renormalization Group Approach to Lattice
-- Gauge Field Theories. I", Communications in Mathematical Physics 109
-- (1987), 249--301, DOI: 10.1007/BF01215223.  These sources supply the
-- finite averaging/Haar setting.  The variable-pair codec, physical finite
-- cutoff Wilson density, and W1 covariance equality here are DASHI
-- reconstructions and extensions, not source-authored theorems.  This module
-- does not prove literal CMP98 Q, successive-blocking compatibility, or
-- sourceStepIsEquation171Mass, and makes no Clay promotion claim.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Data.Nat.Properties using (*-assoc; *-comm; *-distribˡ-+; +-suc; +-identityʳ)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; subst; trans)

open import DASHI.Foundations.RealAnalysisAxioms using (ℝ)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayOriginalWilsonF19ConcreteWeightExact as Original
import DASHI.Physics.YangMills.YMClayOriginalWilsonPairSpectatorDecoderExact as Split
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.YMClaySUNVariablePhysicalCutoffFamilyExact as Phys
import DASHI.Physics.YangMills.YMClayW1F19IntegratedCovarianceMomentWeldExact as Weld
import DASHI.Physics.YangMills.YMClayW1SourceFamilyNormalizedCovarianceWeldExact as Fam
import DASHI.Physics.YangMills.YMClayW1VariableScaleSourceFamilyExact as Var

twiceDoubleSucc : ∀ n → suc (suc (2 * n)) ≡ 2 * suc n
twiceDoubleSucc n = cong suc (sym (+-suc n (n + 0)))

originalTwiceIsTwoMul : ∀ n → Original.twice n ≡ 2 * n
originalTwiceIsTwoMul zero = refl
originalTwiceIsTwoMul (suc n) =
  trans
    (cong (λ value → suc (suc value)) (originalTwiceIsTwoMul n))
    (twiceDoubleSucc n)

twoPlusFourteenIsSixteen : ∀ p → 2 * p + 14 * p ≡ 16 * p
twoPlusFourteenIsSixteen p =
  trans
    (cong₂ _+_ (*-comm 2 p) (*-comm 14 p))
    (trans
      (sym (*-distribˡ-+ p 2 14))
      (*-comm p 16))

originalTwicePlusFourteenIsSixteen :
  ∀ p → Original.twice p + 14 * p ≡ 16 * p
originalTwicePlusFourteenIsSixteen p =
  trans
    (cong (λ value → value + 14 * p) (originalTwiceIsTwoMul p))
    (twoPlusFourteenIsSixteen p)

fineSideDouble : ∀ m → suc (m + suc m) ≡ 2 * suc m
fineSideDouble m = cong (λ t → suc (m + suc t)) (sym (+-identityʳ m))

polynomialFineSide :
  ∀ m →
  ((suc (m + suc m) * suc (m + suc m)) *
   (suc (m + suc m) * suc (m + suc m))) * 4
    ≡
  (((2 * suc m) * (2 * suc m)) * ((2 * suc m) * (2 * suc m))) * 4
polynomialFineSide m =
  cong (λ side → ((side * side) * (side * side)) * 4) (fineSideDouble m)

multiplySquare : ∀ c x → (c * x) * (c * x) ≡ (c * c) * (x * x)
multiplySquare c x =
  trans
    (*-assoc c x (c * x))
    (trans
      (cong (λ t → c * t)
        (trans
          (sym (*-assoc x c x))
          (trans
            (cong (λ t → t * x) (*-comm x c))
            (*-assoc c x x))))
      (sym (*-assoc c c (x * x))))

twoMulSquare : ∀ a → (2 * a) * (2 * a) ≡ 4 * (a * a)
twoMulSquare = multiplySquare 2

fourSquareTimesFour : ∀ x → ((4 * x) * (4 * x)) * 4 ≡ 16 * (x * x * 4)
fourSquareTimesFour x =
  trans
    (cong (λ square → square * 4) (multiplySquare 4 x))
    (*-assoc 16 (x * x) 4)

sixteenBondCount :
  ∀ a →
  (((2 * a) * (2 * a)) * ((2 * a) * (2 * a))) * 4
    ≡ 16 * ((a * a) * (a * a) * 4)
sixteenBondCount a =
  trans
    (cong (λ square → (square * square) * 4) (twoMulSquare a))
    (fourSquareTimesFour (a * a))

pairCount : Nat → Nat
pairCount m = Codec.originalPositiveBondCount (suc m)

fineCount : Nat → Nat
fineCount m = Codec.originalPositiveBondCount (suc (m + suc m))

spectatorCount : Nat → Nat
spectatorCount m = 14 * pairCount m

pairCountFormula :
  ∀ m →
  pairCount m ≡ ((suc m * suc m) * (suc m * suc m)) * 4
pairCountFormula m =
  Codec.originalPositiveBondCountFormula (suc m)

fineCountFormula :
  ∀ m →
  fineCount m ≡ (((2 * suc m) * (2 * suc m)) * ((2 * suc m) * (2 * suc m))) * 4
fineCountFormula m =
  trans
    (Codec.originalPositiveBondCountFormula (suc (m + suc m)))
    (polynomialFineSide m)

fineCountIsSixteenPairCount :
  ∀ m → fineCount m ≡ 16 * pairCount m
fineCountIsSixteenPairCount m =
  trans
    (fineCountFormula m)
    (trans
      (sixteenBondCount (suc m))
      (cong (λ value → 16 * value) (sym (pairCountFormula m))))

codecLength :
  ∀ m → Original.twice (pairCount m) + spectatorCount m ≡ fineCount m
codecLength m =
  trans
    (originalTwicePlusFourteenIsSixteen (pairCount m))
    (sym (fineCountIsSixteenPairCount m))

substThenUnsubst :
  ∀ {A : Set} {n m : Nat}
    (eq : n ≡ m) (xs : Vec A m) →
  subst (Vec A) eq (subst (Vec A) (sym eq) xs) ≡ xs
substThenUnsubst refl xs = refl

unsubstThenSubst :
  ∀ {A : Set} {n m : Nat}
    (eq : n ≡ m) (xs : Vec A n) →
  subst (Vec A) (sym eq) (subst (Vec A) eq xs) ≡ xs
unsubstThenSubst refl xs = refl

module _ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    (divide : ℝ → ℝ → ℝ)
    where

  Link : Set
  Link = SUN.SUNMatrixElement theory

  Pair : Set
  Pair = Var.Pair theory oneLink bilateral

  joinFineBonds :
    (m : Nat) →
    Vec Pair (pairCount m) →
    Vec Link (spectatorCount m) →
    Vec Link (Codec.originalPositiveBondCount (suc (m + suc m)))
  joinFineBonds m pairs spectators =
    subst (Vec Link) (codecLength m)
      (Original.appendVec (Original.flattenPairs pairs) spectators)

  splitFineBonds :
    (m : Nat) →
    Vec Link (Codec.originalPositiveBondCount (suc (m + suc m))) →
    Torus.Product
      (Vec Pair (pairCount m))
      (Vec Link (spectatorCount m))
  splitFineBonds m links =
    Split.splitOriginalPairsSpectators {A = Link}
      {n = pairCount m} {m = spectatorCount m}
      (subst (Vec Link) (sym (codecLength m)) links)

  splitJoinFineBonds :
    (m : Nat) →
    ∀ pairs spectators →
      splitFineBonds m (joinFineBonds m pairs spectators)
        ≡ Torus.pair pairs spectators
  splitJoinFineBonds m pairs spectators =
    trans
      (cong
        (Split.splitOriginalPairsSpectators {A = Link}
          {n = pairCount m} {m = spectatorCount m})
        (unsubstThenSubst (codecLength m)
          (Original.appendVec (Original.flattenPairs pairs) spectators)))
      (Split.splitJoinedOriginalExactly pairs spectators)

  joinSplitFineBonds :
    (m : Nat) →
    ∀ links →
      joinFineBonds
        m (Torus.first (splitFineBonds m links))
        (Torus.second (splitFineBonds m links))
      ≡ links
  joinSplitFineBonds m links =
    trans
      (cong
        (λ xs → subst (Vec Link) (codecLength m) xs)
        (Split.joinedSplitOriginalExactly {A = Link}
          {n = pairCount m} {m = spectatorCount m}
          (subst (Vec Link) (sym (codecLength m)) links)))
      (substThenUnsubst (codecLength m) links)

  physicalWeight :
    (m : Nat) →
    Vec Pair (pairCount m) →
    Vec Link (spectatorCount m) →
    ℝ
  physicalWeight m pairs spectators =
    Physical.density
      (Phys.physicalFiniteCutoffMeasure
        theory traceData exponential beta oneLink bilateral divide
        (m + suc m))
      (Codec.decodeOriginalBonds (suc (m + suc m))
        (joinFineBonds m pairs spectators))

  module Source =
    Var.Variable theory oneLink bilateral pairCount spectatorCount

  actualVariableWilsonIndexedSourceFamily :
    Fam.W1IndexedSourceFamily Nat Source.Test
  actualVariableWilsonIndexedSourceFamily =
    Source.variableWeightIndexedSourceFamily physicalWeight

  actualVariableWilsonCovarianceAt :
    (normalization : Weld.NormalizedExpectation) →
    (m : Nat) →
    ∀ left right →
      Fam.fineCovariance
        (Fam.W1IndexedSourceFamily.familyAt
          actualVariableWilsonIndexedSourceFamily m)
        normalization left right
        ≡ Fam.coarseCovariance
            (Fam.W1IndexedSourceFamily.familyAt
              actualVariableWilsonIndexedSourceFamily m)
            normalization left right
  actualVariableWilsonCovarianceAt =
    Source.covarianceAt physicalWeight
