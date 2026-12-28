module DASHI.Physics.YangMills.YMClaySU3BorelHaarConditionalPeierlsExact where

------------------------------------------------------------------------
-- PHASE 2B: NORMALIZED BOREL-HAAR FINITE-BLOCK SU(3) CONDITIONAL
-- WILSON/GIBBS LARGE-FIELD ESTIMATE, SMALL-FIELD BOUNDARY BALL,
-- FROBENIUS-DEFICIT IDENTITY, AND EXACT OBSTRUCTIONS
--
-- External sources / provenance:
--   * K. G. Wilson, "Confinement of Quarks", Phys. Rev. D 10 (1974),
--     2445--2459. DOI: 10.1103/PhysRevD.10.2445.
--   * T. Bałaban, "Large Field Renormalization. I. The Basic Step of the
--     R Operation", Commun. Math. Phys. 122 (1989), 175--202.
--     DOI: 10.1007/BF01257412.
--   * T. Bałaban, "Large Field Renormalization. II. Localization,
--     Exponentiation, and Bounds for the R Operation", Commun. Math. Phys.
--     122 (1989), 355--392. DOI: 10.1007/BF01238433.
--   * K. Osterwalder and E. Seiler, "Gauge Field Theories on a Lattice",
--     Ann. Physics 110 (1978), 440--471.
--     DOI: 10.1016/0003-4916(78)90208-7.
--
-- Repository owners reused (same literal SU(3) Wilson/Haar objects):
--   * `YMClaySU3LocalIncidentExteriorDecompositionExact`
--   * `YMClayPhase2BConditionedSU3WilsonActivityExact`
--   * `CompactLieAnalyticPackage` (`NormalizedHaarTheory`)
--   * `YMClayFiniteProductHaarPermutationExact` (`AdmittedHaarProduct`)
--   * `YMClaySUNConcreteUnitaryTraceRangeExact` (`ConcreteMatrix`, `C.ComplexPair`)
--   * `YMClaySUNConcreteUnitaryTraceBridgeExact`
--   * Exact Z_3 center subgroup of SU(3) over BalabanClayGate4PeriodicBondPathBianchiExact
--   * `YMClayPureMathExponentialGeometricExact`
--
-- Scope & claim boundary (DASHI reconstruction + obstructions):
--   1. Uses Borel Haar (`NormalizedHaarTheory` + `AdmittedHaarProduct`) rather
--      than the falsified total functional `OneLinkProductHaar`.
--   2. For ANY finite list `inside` of positive bonds on the 4D periodic torus
--      of arbitrary side `L = suc n` and fixed exterior `U_ext`:
--      - Cancels the exterior Boltzmann factor `exp(-S_ext(U_ext)) > 0`.
--      - Avoids the volume-divergent global bound `Z_L >= exp(-2*beta*|P_L|)`.
--      - Uses a local small-field Haar ball `ballInd` with `S_inc <= S_ball`
--        and positive Haar mass `0 < ballMass <= ∫ ballInd` to derive BOTH
--        the division-free cross-multiplied bound and the normalized ratio bound:
--          P_Borel(large | U_ext) <= exp(-(beta*epsilon)) / (ballMass * exp(-S_ball)).
--   3. Proves the exact `ConcreteMatrix 3` Frobenius identity
--      `frobeniusSq(A - I) = 6 * (1 - Re Tr(A)/3)` and 4-link plaquette
--      triangle inequality, deriving `S_inc <= S_ball` from plaquette/Frobenius
--      small-field conditions with volume-independent count `m <= 6*k`.
--   4. Proves two exact obstructions on the same literal carrier:
--      (a) Frustrated `Z_3 subset SU(3)` exterior links (`frustratedZ3ExteriorActionGap`):
--          without a small-field boundary condition, a large-field link (`omega1`)
--          has strictly lower incident action (`3/2 beta`) than `id3` (`15/2 beta`).
--      (b) `beta * epsilon >= 14` insufficiency (`fourteenThresholdInsufficientAgainstPolynomialBall`):
--          a polynomial Haar-ball denominator `ballMass <= c / beta^4` defeats
--          any fixed `exp(-14)` threshold as `beta -> infinity`, requiring
--          `beta * epsilon >= S_ball + 4k log(beta) + log(16000 / c^k)`.
--   5. Connects the strengthened Borel-Haar conditional bound to the Phase 2B
--      `ConcreteSU3ConditionedRhoTransport` consumer and records the remaining
--      gap `SmallFieldBoundaryToFullTorusPeierlsGap`.
--
-- No postulates are added. `clayYangMillsPromoted` remains `false`.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Empty using (⊥)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (length; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using () renaming (_≤_ to _≤ℕ_; z≤n to z≤ℕn; s≤s to s≤ℕs)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _/_; -_; _≤_; _<_)
import Data.Rational.Properties as ℚP
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; subst; sym; trans)
open import Relation.Nullary using (¬_)

open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; _/ℝ_; -ℝ_; absℝ; _≤ℝ_; _<ℝ_
  ; zeroLtOne; strictToNonnegative; positiveAddRight; addPositive; notLeOfLt
  ; ≤ℝ-refl; ≤ℝ-trans; ≤ℝ-total; +-mono-≤; mulMonotoneNonnegative
  ; addNonnegative; subNonnegative; mulNonnegative
  ; +-identityˡ; +-identityʳ; +-assoc; +-comm
  ; *-comm; *-assoc; *-distribˡ-+; *-distribʳ-+
  ; mulOneʳ; mulZeroʳ; mulZeroˡ; subSelf; subAddCancel; subEqAddNeg
  ; negEqSubZero; negℝ-involutive; negℝ-add; negℝ-sub; negℝ-mulˡ; negℝ-mulʳ; negℝ-mul-neg
  ; negℝ-order; mulSubDistributes; addSubAssoc; subAddDistributes
  ; divℝ-nonnegative; divℝ-le-one; divℝ-positive
  )
open import DASHI.Geometry.Gauge.SUNPrimitives using
  (clayYangMillsPromoted; clayYangMillsPromotedIsFalse)
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  (ProofLevel; Evidence; machineChecked; conditional; conjectural; openTarget)

import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieAnalyticPackage as Analytic
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanClayT2PeriodicBlockPolymerCarrierExact as Periodic
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicOrientedLinkCovarianceExact as Covariance
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicCoordinateClosureExact as Geometry
import DASHI.Physics.YangMills.BalabanClayGate4LiteralPeriodicPlaquetteWitnessExact as Plaquette
import DASHI.Physics.YangMills.BalabanPhysicalBlockFibreSumsExact as Sums
import DASHI.Physics.YangMills.BalabanFiniteTraceGeometricSummabilityPhase2BExact as Phase2BSum
import DASHI.Physics.YangMills.BalabanRootedPolymerWordEntropyExact as Entropy
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceCoreExact as TraceCore
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Variable
import DASHI.Physics.YangMills.YMClaySUNConcreteUnitaryTraceRangeExact as ConcreteRange
import DASHI.Physics.YangMills.YMClaySUNConcreteUnitaryTraceBridgeExact as ConcreteBridge
import DASHI.Physics.YangMills.YMClayPhase2BOriginalWilsonActivityToTraceObstructionExact as Phase2BObs
import DASHI.Physics.YangMills.YMClayPhase2BConditionedSU3WilsonActivityExact as Conditioned
import DASHI.Physics.YangMills.YMClaySU3LocalIncidentExteriorDecompositionExact as LocalExt
import DASHI.Physics.YangMills.YMClayPureMathExponentialGeometricExact as PureMath
import DASHI.Physics.YangMills.YMClaySU3ProductHaarBallIterationExact as BallIter

------------------------------------------------------------------------
-- 1. Elementary ordered-ring helpers on RealAnalysisAxioms.ℝ
------------------------------------------------------------------------

private
  twoℝ : ℝ
  twoℝ = 1ℝ +ℝ 1ℝ

  twoℝNonneg : 0ℝ ≤ℝ twoℝ
  twoℝNonneg = addNonnegative (strictToNonnegative zeroLtOne) (strictToNonnegative zeroLtOne)

  addInvRightℝ : ∀ a → a +ℝ (-ℝ a) ≡ 0ℝ
  addInvRightℝ a = trans (sym (subEqAddNeg a a)) (subSelf a)

  negZeroℝ : (-ℝ 0ℝ) ≡ 0ℝ
  negZeroℝ = trans (negEqSubZero 0ℝ) (subSelf 0ℝ)

  mulOneˡ : ∀ a → 1ℝ *ℝ a ≡ a
  mulOneˡ a = trans (*-comm 1ℝ a) (mulOneʳ a)

  squareNonneg : ∀ a → 0ℝ ≤ℝ (a *ℝ a)
  squareNonneg a with ≤ℝ-total 0ℝ a
  ... | inj₁ 0≤a = mulNonnegative 0≤a 0≤a
  ... | inj₂ a≤0 =
    let
      negNonneg : 0ℝ ≤ℝ -ℝ a
      negNonneg = subst (_≤ℝ (-ℝ a)) negZeroℝ (negℝ-order a≤0)
    in
    subst (0ℝ ≤ℝ_) (negℝ-mul-neg a a) (mulNonnegative negNonneg negNonneg)

  regroup4ℝ : ∀ x1 x2 y1 y2 →
    ((x1 +ℝ x2) +ℝ (y1 +ℝ y2))
    ≡ ((x1 +ℝ y1) +ℝ (x2 +ℝ y2))
  regroup4ℝ x1 x2 y1 y2 =
    trans (+-assoc x1 x2 (y1 +ℝ y2))
      (trans
        (cong (x1 +ℝ_)
          (trans (sym (+-assoc x2 y1 y2))
            (trans (cong (_+ℝ y2) (+-comm x2 y1))
              (+-assoc y1 x2 y2))))
        (sym (+-assoc x1 y1 (x2 +ℝ y2))))

  twoOfℝ : ∀ x → x +ℝ x ≡ twoℝ *ℝ x
  twoOfℝ x =
    sym
      (trans (*-distribʳ-+ 1ℝ 1ℝ x)
        (cong₂ _+ℝ_ (mulOneˡ x) (mulOneˡ x)))

  -- (a + b)^2 + (a - b)^2 = 2 * (a^2 + b^2)
  sumSquaresIdentity : ∀ a b →
    ((a +ℝ b) *ℝ (a +ℝ b)) +ℝ ((a -ℝ b) *ℝ (a -ℝ b))
    ≡ twoℝ *ℝ ((a *ℝ a) +ℝ (b *ℝ b))
  sumSquaresIdentity a b =
    let
      aa = a *ℝ a
      ab = a *ℝ b
      bb = b *ℝ b
      sqPlus : (a +ℝ b) *ℝ (a +ℝ b) ≡ (aa +ℝ ab) +ℝ (ab +ℝ bb)
      sqPlus =
        trans (*-distribʳ-+ a b (a +ℝ b))
          (cong₂ _+ℝ_
            (*-distribˡ-+ a a b)
            (trans (*-distribˡ-+ b a b) (cong (_+ℝ bb) (*-comm b a))))
      sqMinus : (a -ℝ b) *ℝ (a -ℝ b) ≡ (aa +ℝ (-ℝ ab)) +ℝ ((-ℝ ab) +ℝ bb)
      sqMinus =
        trans (cong (_*ℝ (a -ℝ b)) (subEqAddNeg a b))
          (trans (*-distribʳ-+ a (-ℝ b) (a -ℝ b))
            (cong₂ _+ℝ_
              (trans (cong (a *ℝ_) (subEqAddNeg a b))
                (trans (*-distribˡ-+ a a (-ℝ b)) (cong (aa +ℝ_) (negℝ-mulʳ a b))))
              (trans (cong ((-ℝ b) *ℝ_) (subEqAddNeg a b))
                (trans (*-distribˡ-+ (-ℝ b) a (-ℝ b))
                  (cong₂ _+ℝ_
                    (trans (negℝ-mulˡ b a) (cong -ℝ_ (*-comm b a)))
                    (negℝ-mul-neg b b))))))
      cancelPair : ((aa +ℝ ab) +ℝ (aa +ℝ (-ℝ ab))) ≡ (aa +ℝ aa)
      cancelPair =
        trans (regroup4ℝ aa ab aa (-ℝ ab))
          (trans (cong ((aa +ℝ aa) +ℝ_) (addInvRightℝ ab))
            (+-identityʳ (aa +ℝ aa)))
      cancelPairB : ((ab +ℝ bb) +ℝ ((-ℝ ab) +ℝ bb)) ≡ (bb +ℝ bb)
      cancelPairB =
        trans (regroup4ℝ ab bb (-ℝ ab) bb)
          (trans (cong (_+ℝ (bb +ℝ bb)) (addInvRightℝ ab))
            (+-identityˡ (bb +ℝ bb)))
    in
    trans (cong₂ _+ℝ_ sqPlus sqMinus)
      (trans (regroup4ℝ (aa +ℝ ab) (ab +ℝ bb) (aa +ℝ (-ℝ ab)) ((-ℝ ab) +ℝ bb))
        (trans (cong₂ _+ℝ_ cancelPair cancelPairB)
          (trans (cong₂ _+ℝ_ (twoOfℝ aa) (twoOfℝ bb))
            (sym (*-distribˡ-+ twoℝ aa bb)))))

  squareSumLeTwice : ∀ a b →
    (a +ℝ b) *ℝ (a +ℝ b) ≤ℝ twoℝ *ℝ ((a *ℝ a) +ℝ (b *ℝ b))
  squareSumLeTwice a b =
    let
      sq = (a +ℝ b) *ℝ (a +ℝ b)
      step1 : sq ≤ℝ sq +ℝ ((a -ℝ b) *ℝ (a -ℝ b))
      step1 =
        subst (_≤ℝ sq +ℝ ((a -ℝ b) *ℝ (a -ℝ b)))
          (+-identityʳ sq)
          (+-mono-≤ ≤ℝ-refl (squareNonneg (a -ℝ b)))
    in
    subst (sq ≤ℝ_) (sumSquaresIdentity a b) step1

  complexSumNormSqLeTwice : ∀ (z w : ConcreteRange.C.ComplexPair) →
    ConcreteRange.C.normSqC (ConcreteRange.C._+C_ z w)
    ≤ℝ twoℝ *ℝ (ConcreteRange.C.normSqC z +ℝ ConcreteRange.C.normSqC w)
  complexSumNormSqLeTwice (ConcreteRange.C.complex a b) (ConcreteRange.C.complex c d) =
    let
      aa = a *ℝ a
      bb = b *ℝ b
      cc = c *ℝ c
      dd = d *ℝ d
      rhsEq : twoℝ *ℝ ((aa +ℝ cc) +ℝ (bb +ℝ dd)) ≡ twoℝ *ℝ ((aa +ℝ bb) +ℝ (cc +ℝ dd))
      rhsEq = cong (twoℝ *ℝ_) (regroup4ℝ aa cc bb dd)
      distribEq :
        (twoℝ *ℝ (aa +ℝ cc)) +ℝ (twoℝ *ℝ (bb +ℝ dd))
        ≡ twoℝ *ℝ ((aa +ℝ bb) +ℝ (cc +ℝ dd))
      distribEq =
        trans (sym (*-distribˡ-+ twoℝ (aa +ℝ cc) (bb +ℝ dd))) rhsEq
    in
    subst
      (ConcreteRange.C.normSqC (ConcreteRange.C.complex (a +ℝ c) (b +ℝ d)) ≤ℝ_)
      distribEq
      (+-mono-≤ (squareSumLeTwice a c) (squareSumLeTwice b d))

------------------------------------------------------------------------
-- 2. Exact SU(N) Frobenius-squared / Wilson-deficit identity and
--    triangle inequality on `ConcreteMatrix N`
------------------------------------------------------------------------

module ConcreteSUNFrobenius where
  open ConcreteRange
  open ConcreteRange.C

  vecNormSq : ∀ {N : Nat} → (Fin N → ComplexPair) → ℝ
  vecNormSq v = sumFin (λ i → normSqC (v i))

  frobeniusSq : ∀ {N : Nat} → ConcreteMatrix N → ℝ
  frobeniusSq A = sumFin (λ j → vecNormSq (λ i → A i j))

  frobeniusSqNonnegative : ∀ {N : Nat} (A : ConcreteMatrix N) → 0ℝ ≤ℝ frobeniusSq A
  frobeniusSqNonnegative A =
    sumFinNonnegative _ (λ j → sumFinNonnegative _ (λ i → normSqNonnegative (A i j)))

  matrixAdd : ∀ {N : Nat} → ConcreteMatrix N → ConcreteMatrix N → ConcreteMatrix N
  matrixAdd A B i j = A i j +C B i j

  matrixSub : ∀ {N : Nat} → ConcreteMatrix N → ConcreteMatrix N → ConcreteMatrix N
  matrixSub A B i j = complex (re (A i j) -ℝ re (B i j)) (im (A i j) -ℝ im (B i j))

  private
    sumFinAdd : ∀ {N : Nat} (f g : Fin N → ℝ) →
      sumFin (λ i → f i +ℝ g i) ≡ sumFin f +ℝ sumFin g
    sumFinAdd {zero} f g = sym (+-identityˡ 0ℝ)
    sumFinAdd {suc N} f g =
      trans
        (cong ((f Fin.zero +ℝ g Fin.zero) +ℝ_)
          (sumFinAdd (λ k → f (Fin.suc k)) (λ k → g (Fin.suc k))))
        (regroup4ℝ (f Fin.zero) (g Fin.zero)
          (sumFin (λ k → f (Fin.suc k)))
          (sumFin (λ k → g (Fin.suc k))))

    sumFinScale : ∀ {N : Nat} (c : ℝ) (f : Fin N → ℝ) →
      sumFin (λ i → c *ℝ f i) ≡ c *ℝ sumFin f
    sumFinScale {zero} c f = sym (mulZeroʳ c)
    sumFinScale {suc N} c f =
      trans
        (cong (c *ℝ f Fin.zero +ℝ_) (sumFinScale c (λ k → f (Fin.suc k))))
        (sym (*-distribˡ-+ c (f Fin.zero) (sumFin (λ k → f (Fin.suc k)))))

    sumFinZero : ∀ K → sumFin (λ (_ : Fin K) → 0ℝ) ≡ 0ℝ
    sumFinZero zero = refl
    sumFinZero (suc K) = trans (+-identityˡ _) (sumFinZero K)

    sumFinSwap : ∀ {M N : Nat} (f : Fin M → Fin N → ℝ) →
      sumFin (λ i → sumFin (λ j → f i j))
      ≡ sumFin (λ j → sumFin (λ i → f i j))
    sumFinSwap {zero} {N} f = sym (sumFinZero N)
    sumFinSwap {suc M} {N} f =
      trans
        (cong (sumFin (f Fin.zero) +ℝ_)
          (sumFinSwap (λ k j → f (Fin.suc k) j)))
        (sym (sumFinAdd (f Fin.zero) (λ j → sumFin (λ k → f (Fin.suc k) j))))

    normSqConjugate : ∀ z → normSqC (conjugateC z) ≡ normSqC z
    normSqConjugate (complex a b) =
      cong ((a *ℝ a) +ℝ_) (negℝ-mul-neg b b)

  frobeniusSqDagger : ∀ {N : Nat} (A : ConcreteMatrix N) →
    frobeniusSq (concreteDagger A) ≡ frobeniusSq A
  frobeniusSqDagger A =
    trans
      (sumFinCongr (λ j → sumFinCongr (λ i → normSqConjugate (A j i))))
      (sumFinSwap (λ j i → normSqC (A j i)))

  frobeniusSqAddLe : ∀ {N : Nat} (A B : ConcreteMatrix N) →
    frobeniusSq (matrixAdd A B) ≤ℝ twoℝ *ℝ (frobeniusSq A +ℝ frobeniusSq B)
  frobeniusSqAddLe A B =
    let
      colBound : ∀ j →
        vecNormSq (λ i → matrixAdd A B i j)
        ≤ℝ twoℝ *ℝ (vecNormSq (λ i → A i j) +ℝ vecNormSq (λ i → B i j))
      colBound j =
        ≤ℝ-trans
          (sumFinMono (λ i → complexSumNormSqLeTwice (A i j) (B i j)))
          (subst
            (sumFin (λ i → twoℝ *ℝ (normSqC (A i j) +ℝ normSqC (B i j))) ≤ℝ_)
            (trans
              (sumFinScale twoℝ (λ i → normSqC (A i j) +ℝ normSqC (B i j)))
              (cong (twoℝ *ℝ_) (sumFinAdd (λ i → normSqC (A i j)) (λ i → normSqC (B i j)))))
            ≤ℝ-refl)
    in
    ≤ℝ-trans
      (sumFinMono colBound)
      (subst
        (sumFin (λ j → twoℝ *ℝ (vecNormSq (λ i → A i j) +ℝ vecNormSq (λ i → B i j))) ≤ℝ_)
        (trans
          (sumFinScale twoℝ (λ j → vecNormSq (λ i → A i j) +ℝ vecNormSq (λ i → B i j)))
          (cong (twoℝ *ℝ_) (sumFinAdd (λ j → vecNormSq (λ i → A i j)) (λ j → vecNormSq (λ i → B i j)))))
        ≤ℝ-refl)

  private
    normSqSubOne : ∀ z →
      normSqC (complex (re z -ℝ 1ℝ) (im z -ℝ 0ℝ))
      ≡ (normSqC z -ℝ twoℝ *ℝ re z) +ℝ 1ℝ
    normSqSubOne (complex a b) =
      let
        aa = a *ℝ a
        bb = b *ℝ b
        bSub0 : b -ℝ 0ℝ ≡ b
        bSub0 = trans (subEqAddNeg b 0ℝ) (trans (cong (b +ℝ_) negZeroℝ) (+-identityʳ b))
        imEq : (b -ℝ 0ℝ) *ℝ (b -ℝ 0ℝ) ≡ bb
        imEq = cong₂ _*ℝ_ bSub0 bSub0
        reEq : (a -ℝ 1ℝ) *ℝ (a -ℝ 1ℝ) ≡ (aa +ℝ (-ℝ (twoℝ *ℝ a))) +ℝ 1ℝ
        reEq =
          trans (cong (_*ℝ (a -ℝ 1ℝ)) (subEqAddNeg a 1ℝ))
            (trans (*-distribʳ-+ a (-ℝ 1ℝ) (a -ℝ 1ℝ))
              (trans
                (cong₂ _+ℝ_
                  (trans (cong (a *ℝ_) (subEqAddNeg a 1ℝ))
                    (trans (*-distribˡ-+ a a (-ℝ 1ℝ))
                      (cong (aa +ℝ_) (trans (negℝ-mulʳ a 1ℝ) (cong -ℝ_ (mulOneʳ a))))))
                  (trans (cong ((-ℝ 1ℝ) *ℝ_) (subEqAddNeg a 1ℝ))
                    (trans (*-distribˡ-+ (-ℝ 1ℝ) a (-ℝ 1ℝ))
                      (cong₂ _+ℝ_
                        (trans (negℝ-mulˡ 1ℝ a) (cong -ℝ_ (mulOneˡ a)))
                        (trans (negℝ-mul-neg 1ℝ 1ℝ) (mulOneʳ 1ℝ))))))
                (trans
                  (sym (+-assoc (aa +ℝ (-ℝ a)) (-ℝ a) 1ℝ))
                  (cong (_+ℝ 1ℝ)
                    (trans (+-assoc aa (-ℝ a) (-ℝ a))
                      (cong (aa +ℝ_)
                        (trans (sym (negℝ-add a a))
                          (cong -ℝ_ (twoOfℝ a)))))))))
        bbShuffle : (((aa +ℝ (-ℝ (twoℝ *ℝ a))) +ℝ 1ℝ) +ℝ bb) ≡ (((aa +ℝ bb) +ℝ (-ℝ (twoℝ *ℝ a))) +ℝ 1ℝ)
        bbShuffle =
          trans (+-assoc (aa +ℝ (-ℝ (twoℝ *ℝ a))) 1ℝ bb)
            (trans (cong ((aa +ℝ (-ℝ (twoℝ *ℝ a))) +ℝ_) (+-comm 1ℝ bb))
              (trans (sym (+-assoc (aa +ℝ (-ℝ (twoℝ *ℝ a))) bb 1ℝ))
                (cong (_+ℝ 1ℝ)
                  (trans (+-assoc aa (-ℝ (twoℝ *ℝ a)) bb)
                    (trans (cong (aa +ℝ_) (+-comm (-ℝ (twoℝ *ℝ a)) bb))
                      (sym (+-assoc aa bb (-ℝ (twoℝ *ℝ a)))))))))
      in
      trans (cong₂ _+ℝ_ reEq imEq)
        (trans bbShuffle (cong (_+ℝ 1ℝ) (sym (subEqAddNeg (aa +ℝ bb) (twoℝ *ℝ a)))))

    normSqSubZero : ∀ z →
      normSqC (complex (re z -ℝ 0ℝ) (im z -ℝ 0ℝ)) ≡ normSqC z
    normSqSubZero (complex a b) =
      let
        aSub0 = trans (subEqAddNeg a 0ℝ) (trans (cong (a +ℝ_) negZeroℝ) (+-identityʳ a))
        bSub0 = trans (subEqAddNeg b 0ℝ) (trans (cong (b +ℝ_) negZeroℝ) (+-identityʳ b))
      in cong₂ _+ℝ_ (cong₂ _*ℝ_ aSub0 aSub0) (cong₂ _*ℝ_ bSub0 bSub0)

    colSubIdentityNormSq : ∀ {N : Nat} (A : ConcreteMatrix N) (j : Fin N) →
      vecNormSq (λ i → matrixSub A concreteIdentityMatrix i j)
      ≡ (vecNormSq (λ i → A i j) -ℝ twoℝ *ℝ re (A j j)) +ℝ 1ℝ
    colSubIdentityNormSq {zero} A ()
    colSubIdentityNormSq {suc N} A Fin.zero =
      let
        h0 = A Fin.zero Fin.zero
        tSum = sumFin (λ k → normSqC (A (Fin.suc k) Fin.zero))
        raw = cong₂ _+ℝ_
                (normSqSubOne h0)
                (sumFinCongr (λ k → normSqSubZero (A (Fin.suc k) Fin.zero)))
        shuffle : (((normSqC h0 -ℝ twoℝ *ℝ re h0) +ℝ 1ℝ) +ℝ tSum)
                ≡ (((normSqC h0 +ℝ tSum) -ℝ twoℝ *ℝ re h0) +ℝ 1ℝ)
        shuffle =
          trans (+-assoc (normSqC h0 -ℝ twoℝ *ℝ re h0) 1ℝ tSum)
            (trans (cong ((normSqC h0 -ℝ twoℝ *ℝ re h0) +ℝ_) (+-comm 1ℝ tSum))
              (trans (sym (+-assoc (normSqC h0 -ℝ twoℝ *ℝ re h0) tSum 1ℝ))
                (cong (_+ℝ 1ℝ)
                  (trans (cong (_+ℝ tSum) (subEqAddNeg (normSqC h0) (twoℝ *ℝ re h0)))
                    (trans (+-assoc (normSqC h0) (-ℝ (twoℝ *ℝ re h0)) tSum)
                      (trans (cong (normSqC h0 +ℝ_) (+-comm (-ℝ (twoℝ *ℝ re h0)) tSum))
                        (trans (sym (+-assoc (normSqC h0) tSum (-ℝ (twoℝ *ℝ re h0))))
                          (sym (subEqAddNeg (normSqC h0 +ℝ tSum) (twoℝ *ℝ re h0))))))))))
      in trans raw shuffle
    colSubIdentityNormSq {suc N} A (Fin.suc j) =
      let
        ih = colSubIdentityNormSq (λ i k → A (Fin.suc i) (Fin.suc k)) j
        a0j = normSqC (A Fin.zero (Fin.suc j))
        tSum = sumFin (λ k → normSqC (A (Fin.suc k) (Fin.suc j)))
        rjj = twoℝ *ℝ re (A (Fin.suc j) (Fin.suc j))
        shuffle : (a0j +ℝ ((tSum -ℝ rjj) +ℝ 1ℝ))
                ≡ (((a0j +ℝ tSum) -ℝ rjj) +ℝ 1ℝ)
        shuffle =
          trans (sym (+-assoc a0j (tSum -ℝ rjj) 1ℝ))
            (cong (_+ℝ 1ℝ)
              (trans (cong (a0j +ℝ_) (subEqAddNeg tSum rjj))
                (trans (sym (+-assoc a0j tSum (-ℝ rjj)))
                  (sym (subEqAddNeg (a0j +ℝ tSum) rjj)))))
      in
      trans
        (cong₂ _+ℝ_ (normSqSubZero (A Fin.zero (Fin.suc j))) ih)
        shuffle

    sumSubSplit : ∀ {K : Nat} (f g : Fin K → ℝ) →
      sumFin (λ j → f j -ℝ g j) ≡ sumFin f -ℝ sumFin g
    sumSubSplit {zero} f g = sym (subSelf 0ℝ)
    sumSubSplit {suc K} f g =
      trans
        (cong (λ t → (f Fin.zero -ℝ g Fin.zero) +ℝ t)
          (sumSubSplit (λ k → f (Fin.suc k)) (λ k → g (Fin.suc k))))
        (sym (subAddDistributes
          (f Fin.zero) (sumFin (λ k → f (Fin.suc k)))
          (g Fin.zero) (sumFin (λ k → g (Fin.suc k)))))

  -- Exact unitary identity: frobeniusSq(A - I) = 2*N - 2*Re(Tr(A))
  frobeniusSqSubIdentityFromUnitary :
    ∀ {N : Nat} (A : ConcreteMatrix N) →
    concreteMultiply (concreteDagger A) A ≡ concreteIdentityMatrix →
    frobeniusSq (matrixSub A concreteIdentityMatrix)
    ≡ (natToReal N +ℝ natToReal N) -ℝ (twoℝ *ℝ sumFin (λ j → re (A j j)))
  frobeniusSqSubIdentityFromUnitary {N} A unitary =
    let
      step1 =
        sumFinCongr (λ j →
          trans (colSubIdentityNormSq A j)
            (cong (λ col → (col -ℝ twoℝ *ℝ re (A j j)) +ℝ 1ℝ)
              (columnNormEqOne A unitary j)))
      step2 = sumFinCongr (λ j → +-comm (1ℝ -ℝ twoℝ *ℝ re (A j j)) 1ℝ)
      step3 = sumFinAdd (λ _ → 1ℝ) (λ j → 1ℝ -ℝ twoℝ *ℝ re (A j j))
      step4 =
        trans (sumSubSplit (λ _ → 1ℝ) (λ j → twoℝ *ℝ re (A j j)))
          (cong₂ _-ℝ_ (sumFinOnes N) (sumFinScale twoℝ (λ j → re (A j j))))
      step5 =
        addSubAssoc (natToReal N) (natToReal N) (twoℝ *ℝ sumFin (λ j → re (A j j)))
    in
    trans step1
      (trans step2
        (trans step3
          (trans (cong₂ _+ℝ_ (sumFinOnes N) step4) step5)))

  private
    natScaleMulℝ : ∀ k a b → Phase2BObs.natScaleℝ k (a *ℝ b) ≡ a *ℝ Phase2BObs.natScaleℝ k b
    natScaleMulℝ zero a b = sym (mulZeroʳ a)
    natScaleMulℝ (suc k) a b =
      trans (cong ((a *ℝ b) +ℝ_) (natScaleMulℝ k a b))
        (sym (*-distribˡ-+ a b (Phase2BObs.natScaleℝ k b)))

    natScaleCongℝ : ∀ k {a b : ℝ} → a ≡ b → Phase2BObs.natScaleℝ k a ≡ Phase2BObs.natScaleℝ k b
    natScaleCongℝ zero _ = refl
    natScaleCongℝ (suc k) eq = cong₂ _+ℝ_ eq (natScaleCongℝ k eq)

  -- Specialization to N = 3 with normalizer (3 * normalizer = 1):
  --   frobeniusSq (U - I) = 6 * (1 - normalizer * Re Tr(U))
  su3FrobeniusSqSubIdentityEqSixDeficit :
    (theory : SUN.CertifiedSUNMatrixTheory 3 (ConcreteMatrix 3) ComplexPair)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (normalizer : ℝ)
    (agreement : ConcreteBridge.CertifiedSUNConcreteUnitaryTraceAgreement
      {N = 3} theory
      (record
        { normalizedRealTrace = Trace.normalizedRealTrace traceData
        ; traceCyclic = Trace.traceCyclic traceData
        })
      normalizer)
    (normThreeIsOne : normalizer *ℝ (1ℝ +ℝ (1ℝ +ℝ (1ℝ +ℝ 0ℝ))) ≡ 1ℝ)
    (U : SUN.SUNMatrixElement theory) →
    frobeniusSq (matrixSub (SUN.matrix U) concreteIdentityMatrix)
    ≡ Phase2BObs.natScaleℝ 6
        (1ℝ -ℝ Trace.matrixWilsonValue traceData U)
  su3FrobeniusSqSubIdentityEqSixDeficit
      theory traceData normalizer agreement normThreeIsOne U =
    let
      M = SUN.matrix U
      coreTrace = record
        { normalizedRealTrace = Trace.normalizedRealTrace traceData
        ; traceCyclic = Trace.traceCyclic traceData
        }
      unitary =
        ConcreteBridge.concreteUnitaryLeftFromSpecial theory coreTrace normalizer agreement U
      trDiag = sumFin (λ j → re (M j j))
      n3 : natToReal 3 ≡ (1ℝ +ℝ 1ℝ) +ℝ 1ℝ
      n3 = cong (λ x → (x +ℝ 1ℝ) +ℝ 1ℝ) (+-identityˡ 1ℝ)
      three1 : (1ℝ +ℝ (1ℝ +ℝ (1ℝ +ℝ 0ℝ))) ≡ natToReal 3
      three1 =
        trans (cong (1ℝ +ℝ_) (cong (1ℝ +ℝ_) (+-identityʳ 1ℝ)))
          (trans (sym (+-assoc 1ℝ 1ℝ 1ℝ)) (sym n3))
      threeNormIsOne : natToReal 3 *ℝ normalizer ≡ 1ℝ
      threeNormIsOne =
        trans (*-comm (natToReal 3) normalizer)
          (trans (cong (normalizer *ℝ_) (sym three1)) normThreeIsOne)
      sixEqNat3 : Phase2BObs.natScaleℝ 6 1ℝ ≡ natToReal 3 +ℝ natToReal 3
      sixEqNat3 =
        let
          lhs =
            trans
              (cong (λ x → 1ℝ +ℝ (1ℝ +ℝ (1ℝ +ℝ x)))
                (cong (λ x → 1ℝ +ℝ (1ℝ +ℝ x)) (+-identityʳ 1ℝ)))
              (trans (sym (+-assoc 1ℝ 1ℝ (1ℝ +ℝ (1ℝ +ℝ (1ℝ +ℝ 1ℝ)))))
                (trans (sym (+-assoc (1ℝ +ℝ 1ℝ) 1ℝ (1ℝ +ℝ (1ℝ +ℝ 1ℝ))))
                  (cong (((1ℝ +ℝ 1ℝ) +ℝ 1ℝ) +ℝ_) (sym (+-assoc 1ℝ 1ℝ 1ℝ)))))
        in trans lhs (sym (cong₂ _+ℝ_ n3 n3))
      sixTimesX : ∀ x → Phase2BObs.natScaleℝ 6 x ≡ Phase2BObs.natScaleℝ 6 1ℝ *ℝ x
      sixTimesX x =
        sym
          (trans (*-comm (Phase2BObs.natScaleℝ 6 1ℝ) x)
            (trans (sym (natScaleMulℝ 6 x 1ℝ))
              (natScaleCongℝ 6 (mulOneʳ x))))
      sixNat : Phase2BObs.natScaleℝ 6 1ℝ ≡ twoℝ *ℝ natToReal 3
      sixNat =
        trans sixEqNat3
          (sym (trans (*-distribʳ-+ 1ℝ 1ℝ (natToReal 3))
            (cong₂ _+ℝ_ (mulOneˡ (natToReal 3)) (mulOneˡ (natToReal 3)))))
      sixTimesNorm : Phase2BObs.natScaleℝ 6 1ℝ *ℝ (normalizer *ℝ trDiag) ≡ twoℝ *ℝ trDiag
      sixTimesNorm =
        trans (cong (_*ℝ (normalizer *ℝ trDiag)) sixNat)
          (trans (*-assoc twoℝ (natToReal 3) (normalizer *ℝ trDiag))
            (cong (twoℝ *ℝ_)
              (trans (sym (*-assoc (natToReal 3) normalizer trDiag))
                (trans (cong (_*ℝ trDiag) threeNormIsOne)
                  (mulOneˡ trDiag)))))
      tEq : Trace.matrixWilsonValue traceData U ≡ normalizer *ℝ trDiag
      tEq = ConcreteBridge.traceIsConcreteDiagonal agreement M
      sixTimesOneMinus :
        Phase2BObs.natScaleℝ 6 (1ℝ -ℝ Trace.matrixWilsonValue traceData U)
        ≡ (natToReal 3 +ℝ natToReal 3) -ℝ (twoℝ *ℝ trDiag)
      sixTimesOneMinus =
        trans (sixTimesX (1ℝ -ℝ Trace.matrixWilsonValue traceData U))
          (trans (mulSubDistributes (Phase2BObs.natScaleℝ 6 1ℝ) 1ℝ (Trace.matrixWilsonValue traceData U))
            (cong₂ _-ℝ_
              (trans (mulOneʳ (Phase2BObs.natScaleℝ 6 1ℝ)) sixEqNat3)
              (trans (cong (Phase2BObs.natScaleℝ 6 1ℝ *ℝ_) tEq) sixTimesNorm)))
    in
    trans (frobeniusSqSubIdentityFromUnitary M unitary) (sym sixTimesOneMinus)

------------------------------------------------------------------------
-- 3. Finite-block normalized Borel-Haar conditional Gibbs large-field
--    estimate with local small-field Haar ball & exterior cancellation
------------------------------------------------------------------------

module SU3BorelHaarConditionalPeierls
    {Matrix Complex : Set}
    (theory : SUN.CertifiedSUNMatrixTheory 3 Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (traceRange : ∀ (U : SUN.SUNMatrixElement theory) →
      absℝ (Trace.matrixWilsonValue traceData U) ≤ℝ 1ℝ)
    (decayExp : Conditioned.DecayingRealExponential)
    (haar : Analytic.NormalizedHaarTheory (SUN.sunMatrixGroup theory))
  where

  Link : Set
  Link = SUN.SUNMatrixElement theory

  module H = Haar.AdmittedHaarProduct haar
  open LocalExt.SU3LocalIncidentExterior theory traceData public
  open LocalExt.SU3IncidentTraceRangeBounds theory traceData traceRange public

  vecToLinks : ∀ {n : Nat}
    (inside : List (Torus.PositiveBond (suc n))) →
    Vec Link (length inside) → Links n
  vecToLinks [] [] _ = SUN.sunIdentity theory
  vecToLinks (b₀ ∷ bs) (u ∷ us) b with LocalExt.positiveBondDecidableEquality b₀ b
  ... | Torus.yes _ = u
  ... | Torus.no _ = vecToLinks bs us b

  blockPatchedLinks : ∀ {n : Nat}
    (inside : List (Torus.PositiveBond (suc n))) →
    Vec Link (length inside) → Links n → Links n
  blockPatchedLinks inside v U_ext =
    LocalExt.patchLinks inside (vecToLinks inside v) U_ext

  blockGibbsWeight : (n : Nat) (beta : ℝ)
    (inside : List (Torus.PositiveBond (suc n))) →
    Links n → Vec Link (length inside) → ℝ
  blockGibbsWeight n beta inside U_ext v =
    Variable.periodicSUNGibbsDensity theory traceData
      (Conditioned.positive decayExp) n beta
      (blockPatchedLinks inside v U_ext)

  blockIncidentWeight : (n : Nat) (beta : ℝ)
    (inside : List (Torus.PositiveBond (suc n))) →
    Links n → Vec Link (length inside) → ℝ
  blockIncidentWeight n beta inside U_ext v =
    incidentBoltzmann decayExp n beta inside (vecToLinks inside v) U_ext

  blockExteriorFactor : (n : Nat) (beta : ℝ)
    (inside : List (Torus.PositiveBond (suc n))) →
    Links n → ℝ
  blockExteriorFactor n beta inside U_ext =
    exteriorBoltzmann decayExp n beta inside U_ext

  blockExteriorFactorPositive : ∀ n beta inside U_ext →
    0ℝ <ℝ blockExteriorFactor n beta inside U_ext
  blockExteriorFactorPositive n beta inside U_ext =
    Exp.expPositive (Conditioned.positive decayExp)
      (-ℝ exteriorWilsonAction n beta inside U_ext)

  blockGibbsFactorizes : ∀ n beta inside U_ext v →
    blockGibbsWeight n beta inside U_ext v
    ≡ blockExteriorFactor n beta inside U_ext
      *ℝ blockIncidentWeight n beta inside U_ext v
  blockGibbsFactorizes n beta inside U_ext v =
    trans
      (su3BoltzmannFactorization decayExp n beta inside (vecToLinks inside v) U_ext)
      (*-comm
        (blockIncidentWeight n beta inside U_ext v)
        (blockExteriorFactor n beta inside U_ext))

  blockIncidentWeightNonnegative : ∀ n beta inside U_ext v →
    0ℝ ≤ℝ blockIncidentWeight n beta inside U_ext v
  blockIncidentWeightNonnegative n beta inside U_ext v =
    Conditioned.expNonnegativeDec decayExp
      (-ℝ incidentWilsonAction n beta inside (vecToLinks inside v) U_ext)

  record BorelHaarProductLaws : Set₁ where
    field
      oneExt : H.OneExtensional
      oneAdd : H.OneAdd
      oneScale : H.OneScale
      oneNonneg : H.OneNonnegative
      oneStrictPos : H.OneStrictlyPositive
      oneConstIntegrable : ∀ (c : ℝ) → Analytic.Integrable haar (λ _ → c)
      oneConstIntegral : ∀ (c : ℝ) →
        Analytic.integral haar (λ _ → c) (oneConstIntegrable c) ≡ c

  open BorelHaarProductLaws public

  admittedConst : (laws : BorelHaarProductLaws) →
    ∀ k (c : ℝ) → H.ProductAdmitted k (λ _ → c)
  admittedConst laws zero c = _
  admittedConst laws (suc k) c =
    (λ _ → admittedConst laws k c) ,
    oneConstIntegrable laws
      (H.admittedIntegral k (λ _ → c) (admittedConst laws k c))

  admittedConstIntegral : (laws : BorelHaarProductLaws) →
    ∀ k (c : ℝ) →
    H.admittedIntegral k (λ _ → c) (admittedConst laws k c) ≡ c
  admittedConstIntegral laws zero c = refl
  admittedConstIntegral laws (suc k) c =
    trans
      (oneConstIntegral laws
        (H.admittedIntegral k (λ _ → c) (admittedConst laws k c)))
      (admittedConstIntegral laws k c)

  LargeIncidentPlaquetteEvent :
    ∀ {n : Nat} (epsilon : ℝ)
      (inside : List (Torus.PositiveBond (suc n)))
      (U_ext : Links n) (v : Vec Link (length inside)) → Set
  LargeIncidentPlaquetteEvent {n} epsilon inside U_ext v =
    Σ (Plaquette.PeriodicPlaquette n) λ p →
      Σ (p ∈ LocalExt.incidentPlaquettes inside) λ _ →
        epsilon ≤ℝ plaquetteDeficit (blockPatchedLinks inside v U_ext) p

  private
    realSumMapNonneg :
      ∀ {A : Set} (xs : List A) (f : A → ℝ) →
      (∀ x → 0ℝ ≤ℝ f x) →
      0ℝ ≤ℝ Variable.realSumMap xs f
    realSumMapNonneg [] f _ = ≤ℝ-refl
    realSumMapNonneg (x ∷ xs) f nn =
      addNonnegative (nn x) (realSumMapNonneg xs f nn)

    realSumMapLowerBound :
      ∀ {A : Set} (xs : List A) (f : A → ℝ) (epsilon : ℝ) →
      (∀ x → 0ℝ ≤ℝ f x) →
      ∀ {x : A} → x ∈ xs → epsilon ≤ℝ f x →
      epsilon ≤ℝ Variable.realSumMap xs f
    realSumMapLowerBound (x ∷ xs) f epsilon nn (here refl) eps≤fx =
      subst (_≤ℝ f x +ℝ Variable.realSumMap xs f)
        (+-identityʳ epsilon)
        (+-mono-≤ eps≤fx (realSumMapNonneg xs f nn))
    realSumMapLowerBound (y ∷ xs) f epsilon nn (there mem) eps≤fx =
      subst (_≤ℝ f y +ℝ Variable.realSumMap xs f)
        (+-identityˡ epsilon)
        (+-mono-≤ (nn y) (realSumMapLowerBound xs f epsilon nn mem eps≤fx))

  largeIncidentActionLowerBound :
    ∀ {n : Nat} (beta epsilon : ℝ) →
    0ℝ ≤ℝ beta →
    (inside : List (Torus.PositiveBond (suc n)))
    (U_ext : Links n) (v : Vec Link (length inside)) →
    LargeIncidentPlaquetteEvent epsilon inside U_ext v →
    (beta *ℝ epsilon) ≤ℝ incidentWilsonAction n beta inside (vecToLinks inside v) U_ext
  largeIncidentActionLowerBound beta epsilon 0≤beta inside U_ext v (p , p∈inc , eps≤p) =
    let
      patched = blockPatchedLinks inside v U_ext
      defLower =
        realSumMapLowerBound (LocalExt.incidentPlaquettes inside)
          (plaquetteDeficit patched)
          epsilon
          (plaquetteDeficitNonnegative patched)
          p∈inc eps≤p
      actionNonneg =
        mulNonnegative 0≤beta
          (realSumMapNonneg (LocalExt.incidentPlaquettes inside)
            (plaquetteDeficit patched)
            (plaquetteDeficitNonnegative patched))
    in
    caseEps actionNonneg defLower
    where
    caseEps :
      0ℝ ≤ℝ incidentWilsonAction _ beta inside (vecToLinks inside v) U_ext →
      epsilon ≤ℝ Variable.realSumMap (LocalExt.incidentPlaquettes inside)
        (plaquetteDeficit (blockPatchedLinks inside v U_ext)) →
      (beta *ℝ epsilon) ≤ℝ incidentWilsonAction _ beta inside (vecToLinks inside v) U_ext
    caseEps actionNonneg defLower with ≤ℝ-total 0ℝ epsilon
    ... | inj₁ 0≤eps =
      mulMonotoneNonnegative 0≤beta ≤ℝ-refl 0≤eps defLower
    ... | inj₂ eps≤0 =
      let
        negEpsNonneg = subst (_≤ℝ (-ℝ epsilon)) negZeroℝ (negℝ-order eps≤0)
        negProdNonneg = subst (0ℝ ≤ℝ_) (negℝ-mulʳ beta epsilon) (mulNonnegative 0≤beta negEpsNonneg)
        betaEpsLeZero =
          subst ((beta *ℝ epsilon) ≤ℝ_) negZeroℝ
            (subst (_≤ℝ (-ℝ 0ℝ)) (negℝ-involutive (beta *ℝ epsilon))
              (negℝ-order negProdNonneg))
      in ≤ℝ-trans betaEpsLeZero actionNonneg

  private
    sumListMemberUpper : ∀ {A : Set} (xs : List A) (f : A → ℝ) (B : ℝ) →
      (∀ x → x ∈ xs → f x ≤ℝ B) →
      Variable.realSumMap xs f ≤ℝ ConcreteRange.natToReal (length xs) *ℝ B
    sumListMemberUpper [] f B _ = subst (0ℝ ≤ℝ_) (sym (mulZeroˡ B)) ≤ℝ-refl
    sumListMemberUpper (x ∷ xs) f B bound =
      subst (_ ≤ℝ_)
        (sym (trans
          (*-comm (ConcreteRange.natToReal (length xs) +ℝ 1ℝ) B)
          (trans
            (*-distribˡ-+ B (ConcreteRange.natToReal (length xs)) 1ℝ)
            (trans
              (cong₂ _+ℝ_ (*-comm B (ConcreteRange.natToReal (length xs))) (mulOneʳ B))
              (+-comm (ConcreteRange.natToReal (length xs) *ℝ B) B)))))
        (+-mono-≤ (bound x (here refl)) (sumListMemberUpper xs f B (λ y mem → bound y (there mem))))

  -- Small-field incident action bound from plaquette-wise deficit bound `eta`
  incidentActionUpperFromPlaquetteBound :
    ∀ {n : Nat} (beta eta : ℝ) →
    0ℝ ≤ℝ beta →
    (inside : List (Torus.PositiveBond (suc n)))
    (U_ext : Links n) (v : Vec Link (length inside)) →
    (∀ p → p ∈ LocalExt.incidentPlaquettes inside →
      plaquetteDeficit (blockPatchedLinks inside v U_ext) p ≤ℝ eta) →
    incidentWilsonAction n beta inside (vecToLinks inside v) U_ext
    ≤ℝ beta *ℝ (ConcreteRange.natToReal (length (LocalExt.incidentPlaquettes inside)) *ℝ eta)
  incidentActionUpperFromPlaquetteBound beta eta 0≤beta inside U_ext v pBound =
    let
      patched = blockPatchedLinks inside v U_ext
      defNonneg =
        realSumMapNonneg (LocalExt.incidentPlaquettes inside)
          (plaquetteDeficit patched)
          (plaquetteDeficitNonnegative patched)
    in
    mulMonotoneNonnegative 0≤beta ≤ℝ-refl defNonneg
      (sumListMemberUpper (LocalExt.incidentPlaquettes inside) (plaquetteDeficit patched) eta pBound)

  private
    natToRealMono : ∀ {a b : Nat} → a ≤ℕ b → ConcreteRange.natToReal a ≤ℝ ConcreteRange.natToReal b
    natToRealMono {b = b} z≤ℕn = ConcreteRange.natToRealNonnegative b
    natToRealMono (s≤ℕs le) = +-mono-≤ (natToRealMono le) ≤ℝ-refl

  -- Volume-independent single-bond specialization: m <= 6 for every L = suc n >= 1
  singleBondIncidentActionUpperFromPlaquetteBound :
    ∀ {n : Nat} (beta eta : ℝ) →
    0ℝ ≤ℝ beta → 0ℝ ≤ℝ eta →
    (b₀ : Torus.PositiveBond (suc n))
    (U_ext : Links n) (u : Link) →
    (∀ p → p ∈ LocalExt.incidentPlaquettes (b₀ ∷ []) →
      plaquetteDeficit (blockPatchedLinks (b₀ ∷ []) (u ∷ []) U_ext) p ≤ℝ eta) →
    incidentWilsonAction n beta (b₀ ∷ []) (vecToLinks (b₀ ∷ []) (u ∷ [])) U_ext
    ≤ℝ beta *ℝ (ConcreteRange.natToReal 6 *ℝ eta)
  singleBondIncidentActionUpperFromPlaquetteBound beta eta 0≤beta 0≤eta b₀ U_ext u pBound =
    let
      mLeSix = natToRealMono (LocalExt.incidentPlaquettesLengthLeSix b₀)
    in
    ≤ℝ-trans
      (incidentActionUpperFromPlaquetteBound beta eta 0≤beta (b₀ ∷ []) U_ext (u ∷ []) pBound)
      (mulMonotoneNonnegative 0≤beta ≤ℝ-refl
        (mulNonnegative (ConcreteRange.natToRealNonnegative _) 0≤eta)
        (mulMonotoneNonnegative (ConcreteRange.natToRealNonnegative _) mLeSix 0≤eta ≤ℝ-refl))

  record BorelConditionalBlockPeierlsData
      (laws : BorelHaarProductLaws)
      (n : Nat) (beta epsilon : ℝ)
      (inside : List (Torus.PositiveBond (suc n)))
      (U_ext : Links n) : Set₁ where
    field
      betaNonneg : 0ℝ ≤ℝ beta

      largeInd : Vec Link (length inside) → ℝ
      largeIndNonneg : ∀ v → 0ℝ ≤ℝ largeInd v
      largeIndLeOne : ∀ v → largeInd v ≤ℝ 1ℝ
      largeIndSupported : ∀ v →
        (largeInd v ≡ 0ℝ) ⊎ LargeIncidentPlaquetteEvent epsilon inside U_ext v

      ballInd : Vec Link (length inside) → ℝ
      ballIndNonneg : ∀ v → 0ℝ ≤ℝ ballInd v
      ballIndLeOne : ∀ v → ballInd v ≤ℝ 1ℝ
      ballActionBound : ℝ
      ballActionBoundNonneg : 0ℝ ≤ℝ ballActionBound
      ballActionBoundSupported : ∀ v →
        (ballInd v ≡ 0ℝ) ⊎
        (incidentWilsonAction n beta inside (vecToLinks inside v) U_ext ≤ℝ ballActionBound)
      ballMass : ℝ
      ballMassPositive : 0ℝ <ℝ ballMass

      admittedFullNum : H.ProductAdmitted (length inside)
        (λ v → blockGibbsWeight n beta inside U_ext v *ℝ largeInd v)
      admittedFullDen : H.ProductAdmitted (length inside)
        (blockGibbsWeight n beta inside U_ext)
      admittedIncNum : H.ProductAdmitted (length inside)
        (λ v → blockIncidentWeight n beta inside U_ext v *ℝ largeInd v)
      admittedIncDen : H.ProductAdmitted (length inside)
        (blockIncidentWeight n beta inside U_ext)
      admittedBall : H.ProductAdmitted (length inside) ballInd
      admittedBallComplement : H.ProductAdmitted (length inside) (λ v → 1ℝ -ℝ ballInd v)
      admittedIncNumDiff : H.ProductAdmitted (length inside)
        (λ v → Conditioned.expRealDec decayExp (-ℝ (beta *ℝ epsilon))
               -ℝ (blockIncidentWeight n beta inside U_ext v *ℝ largeInd v))
      admittedBallWeighted : H.ProductAdmitted (length inside)
        (λ v → Conditioned.expRealDec decayExp (-ℝ ballActionBound) *ℝ ballInd v)
      admittedBallDenDiff : H.ProductAdmitted (length inside)
        (λ v → blockIncidentWeight n beta inside U_ext v
               -ℝ (Conditioned.expRealDec decayExp (-ℝ ballActionBound) *ℝ ballInd v))

      ballMassLower :
        ballMass ≤ℝ H.admittedIntegral (length inside) ballInd admittedBall

  open BorelConditionalBlockPeierlsData public

  borelFullNumeratorFactorization :
    ∀ {laws n beta epsilon inside U_ext}
      (d : BorelConditionalBlockPeierlsData laws n beta epsilon inside U_ext) →
    H.admittedIntegral (length inside) _ (admittedFullNum d)
    ≡ blockExteriorFactor n beta inside U_ext
      *ℝ H.admittedIntegral (length inside) _ (admittedIncNum d)
  borelFullNumeratorFactorization {laws} {n} {beta} {inside = inside} {U_ext = U_ext} d =
    let
      k = length inside
      ext = blockExteriorFactor n beta inside U_ext
    in
    H.admittedScale (oneScale laws) k ext
      (λ v → blockIncidentWeight n beta inside U_ext v *ℝ largeInd d v)
      (λ v → blockGibbsWeight n beta inside U_ext v *ℝ largeInd d v)
      (admittedIncNum d) (admittedFullNum d)
      (λ v →
        trans
          (cong (_*ℝ largeInd d v) (blockGibbsFactorizes n beta inside U_ext v))
          (*-assoc ext (blockIncidentWeight n beta inside U_ext v) (largeInd d v)))

  borelFullDenominatorFactorization :
    ∀ {laws n beta epsilon inside U_ext}
      (d : BorelConditionalBlockPeierlsData laws n beta epsilon inside U_ext) →
    H.admittedIntegral (length inside) _ (admittedFullDen d)
    ≡ blockExteriorFactor n beta inside U_ext
      *ℝ H.admittedIntegral (length inside) _ (admittedIncDen d)
  borelFullDenominatorFactorization {laws} {n} {beta} {inside = inside} {U_ext = U_ext} d =
    H.admittedScale (oneScale laws) (length inside)
      (blockExteriorFactor n beta inside U_ext)
      (blockIncidentWeight n beta inside U_ext)
      (blockGibbsWeight n beta inside U_ext)
      (admittedIncDen d) (admittedFullDen d)
      (blockGibbsFactorizes n beta inside U_ext)

  borelIncidentNumeratorUpper :
    ∀ {laws n beta epsilon inside U_ext}
      (d : BorelConditionalBlockPeierlsData laws n beta epsilon inside U_ext) →
    H.admittedIntegral (length inside) _ (admittedIncNum d)
    ≤ℝ Conditioned.expRealDec decayExp (-ℝ (beta *ℝ epsilon))
  borelIncidentNumeratorUpper {laws} {n} {beta} {epsilon} {inside} {U_ext} d =
    subst (H.admittedIntegral k _ (admittedIncNum d) ≤ℝ_)
      (admittedConstIntegral laws k tail)
      mon
    where
    k = length inside
    tail = Conditioned.expRealDec decayExp (-ℝ (beta *ℝ epsilon))
    tailNonneg = Conditioned.expNonnegativeDec decayExp (-ℝ (beta *ℝ epsilon))
    pointwise : ∀ v →
      (blockIncidentWeight n beta inside U_ext v *ℝ largeInd d v) ≤ℝ tail
    pointwise v with largeIndSupported d v
    ... | inj₁ zeroEq =
      subst (_≤ℝ tail)
        (sym (trans (cong (blockIncidentWeight n beta inside U_ext v *ℝ_) zeroEq)
          (mulZeroʳ (blockIncidentWeight n beta inside U_ext v))))
        tailNonneg
    ... | inj₂ ev =
      let
        actLower = largeIncidentActionLowerBound beta epsilon (betaNonneg d) inside U_ext v ev
        wLeTail = Conditioned.expNegativeAntitone decayExp actLower
        wNonneg = blockIncidentWeightNonnegative n beta inside U_ext v
      in
      ≤ℝ-trans
        (subst (blockIncidentWeight n beta inside U_ext v *ℝ largeInd d v ≤ℝ_)
          (mulOneʳ (blockIncidentWeight n beta inside U_ext v))
          (mulMonotoneNonnegative wNonneg ≤ℝ-refl (largeIndNonneg d v) (largeIndLeOne d v)))
        wLeTail
    constAd = admittedConst laws k tail
    mon = H.admittedMonotone (oneAdd laws) (oneNonneg laws) k _ _
            (admittedIncNum d) constAd (admittedIncNumDiff d) pointwise

  borelIncidentDenominatorLower :
    ∀ {laws n beta epsilon inside U_ext}
      (d : BorelConditionalBlockPeierlsData laws n beta epsilon inside U_ext) →
    (ballMass d *ℝ Conditioned.expRealDec decayExp (-ℝ ballActionBound d))
    ≤ℝ H.admittedIntegral (length inside) _ (admittedIncDen d)
  borelIncidentDenominatorLower {laws} {n} {beta} {epsilon} {inside} {U_ext} d =
    ≤ℝ-trans scaledMass (subst (_≤ℝ H.admittedIntegral k _ (admittedIncDen d)) scaleEq mon)
    where
    k = length inside
    eBall = Conditioned.expRealDec decayExp (-ℝ ballActionBound d)
    eBallNonneg = Conditioned.expNonnegativeDec decayExp (-ℝ ballActionBound d)
    pointwise : ∀ v →
      (eBall *ℝ ballInd d v) ≤ℝ blockIncidentWeight n beta inside U_ext v
    pointwise v with ballActionBoundSupported d v
    ... | inj₁ zeroEq =
      subst (_≤ℝ blockIncidentWeight n beta inside U_ext v)
        (sym (trans (cong (eBall *ℝ_) zeroEq) (mulZeroʳ eBall)))
        (blockIncidentWeightNonnegative n beta inside U_ext v)
    ... | inj₂ actLe =
      let
        eBallLeW = Conditioned.expNegativeAntitone decayExp actLe
        wNonneg = blockIncidentWeightNonnegative n beta inside U_ext v
      in
      ≤ℝ-trans
        (mulMonotoneNonnegative eBallNonneg eBallLeW (ballIndNonneg d v) ≤ℝ-refl)
        (subst (blockIncidentWeight n beta inside U_ext v *ℝ ballInd d v ≤ℝ_)
          (mulOneʳ (blockIncidentWeight n beta inside U_ext v))
          (mulMonotoneNonnegative wNonneg ≤ℝ-refl (ballIndNonneg d v) (ballIndLeOne d v)))
    mon = H.admittedMonotone (oneAdd laws) (oneNonneg laws) k _ _
            (admittedBallWeighted d) (admittedIncDen d) (admittedBallDenDiff d) pointwise
    scaleEq =
      H.admittedScale (oneScale laws) k eBall
        (ballInd d) _ (admittedBall d) (admittedBallWeighted d) (λ _ → refl)
    scaledMass =
      subst (_≤ℝ (eBall *ℝ H.admittedIntegral k _ (admittedBall d)))
        (*-comm eBall (ballMass d))
        (mulMonotoneNonnegative eBallNonneg ≤ℝ-refl
          (strictToNonnegative (ballMassPositive d))
          (ballMassLower d))

  -- Division-free cross-multiplied normalized Borel-Haar conditional Peierls bound
  -- (cancels exterior factor `exp(-S_ext)` identically; zero division axioms).
  borelConditionalCrossMultipliedPeierlsBound :
    ∀ {laws n beta epsilon inside U_ext}
      (d : BorelConditionalBlockPeierlsData laws n beta epsilon inside U_ext) →
    (ballMass d *ℝ Conditioned.expRealDec decayExp (-ℝ ballActionBound d))
    *ℝ H.admittedIntegral (length inside) _ (admittedFullNum d)
    ≤ℝ
    Conditioned.expRealDec decayExp (-ℝ (beta *ℝ epsilon))
    *ℝ H.admittedIntegral (length inside) _ (admittedFullDen d)
  borelConditionalCrossMultipliedPeierlsBound {laws} {n} {beta} {epsilon} {inside} {U_ext} d =
    let
      k = length inside
      ext = blockExteriorFactor n beta inside U_ext
      extNonneg = strictToNonnegative (blockExteriorFactorPositive n beta inside U_ext)
      incNum = H.admittedIntegral k _ (admittedIncNum d)
      incDen = H.admittedIntegral k _ (admittedIncDen d)
      fullNum = H.admittedIntegral k _ (admittedFullNum d)
      fullDen = H.admittedIntegral k _ (admittedFullDen d)
      ballWt = ballMass d *ℝ Conditioned.expRealDec decayExp (-ℝ ballActionBound d)
      tail = Conditioned.expRealDec decayExp (-ℝ (beta *ℝ epsilon))
      incNumNonneg =
        H.admittedNonnegative (oneNonneg laws) k _ (admittedIncNum d)
          (λ v → mulNonnegative (blockIncidentWeightNonnegative n beta inside U_ext v) (largeIndNonneg d v))
      ballWtNonneg =
        mulNonnegative (strictToNonnegative (ballMassPositive d))
          (Conditioned.expNonnegativeDec decayExp (-ℝ ballActionBound d))
      incCross =
        subst (ballWt *ℝ incNum ≤ℝ_) (*-comm incDen tail)
          (mulMonotoneNonnegative ballWtNonneg
            (borelIncidentDenominatorLower d)
            incNumNonneg
            (borelIncidentNumeratorUpper d))
      scaledByExt =
        mulMonotoneNonnegative extNonneg ≤ℝ-refl
          (mulNonnegative ballWtNonneg incNumNonneg)
          incCross
      lhsEq =
        trans (sym (*-assoc ext ballWt incNum))
          (trans (cong (_*ℝ incNum) (*-comm ext ballWt))
            (trans (*-assoc ballWt ext incNum)
              (cong (ballWt *ℝ_) (sym (borelFullNumeratorFactorization d)))))
      rhsEq =
        trans (sym (*-assoc ext tail incDen))
          (trans (cong (_*ℝ incDen) (*-comm ext tail))
            (trans (*-assoc tail ext incDen)
              (cong (tail *ℝ_) (sym (borelFullDenominatorFactorization d)))))
    in
    subst (_≤ℝ tail *ℝ fullDen) lhsEq
      (subst (ext *ℝ (ballWt *ℝ incNum) ≤ℝ_) rhsEq scaledByExt)

  record PositiveRatioLaws : Set₁ where
    field
      mulPositive : ∀ {a b : ℝ} → 0ℝ <ℝ a → 0ℝ <ℝ b → 0ℝ <ℝ (a *ℝ b)
      ltLeTrans : ∀ {a b c : ℝ} → a <ℝ b → b ≤ℝ c → a <ℝ c
      divOneRight : ∀ (a : ℝ) → a /ℝ 1ℝ ≡ a
      divPositiveCancelLeft : ∀ {c a b : ℝ} → 0ℝ <ℝ c → (c *ℝ a) /ℝ (c *ℝ b) ≡ a /ℝ b
      divMonoLeft : ∀ {a₁ a₂ b : ℝ} → 0ℝ <ℝ b → a₁ ≤ℝ a₂ → a₁ /ℝ b ≤ℝ a₂ /ℝ b
      divMonoRightAntitone : ∀ {a b₁ b₂ : ℝ} → 0ℝ ≤ℝ a → 0ℝ <ℝ b₁ → b₁ ≤ℝ b₂ →
        a /ℝ b₂ ≤ℝ a /ℝ b₁

  open PositiveRatioLaws public

  borelBallWeightLeOne :
    ∀ {laws n beta epsilon inside U_ext}
      (d : BorelConditionalBlockPeierlsData laws n beta epsilon inside U_ext) →
    (ballMass d *ℝ Conditioned.expRealDec decayExp (-ℝ ballActionBound d)) ≤ℝ 1ℝ
  borelBallWeightLeOne {laws} {inside = inside} d =
    let
      k = length inside
      ballIntLeOne =
        subst (H.admittedIntegral k _ (admittedBall d) ≤ℝ_)
          (admittedConstIntegral laws k 1ℝ)
          (H.admittedMonotone (oneAdd laws) (oneNonneg laws) k
            (ballInd d) (λ _ → 1ℝ)
            (admittedBall d) (admittedConst laws k 1ℝ) (admittedBallComplement d)
            (ballIndLeOne d))
      ballMassLeOne = ≤ℝ-trans (ballMassLower d) ballIntLeOne
      expBallLeOne = Conditioned.expNegativeLeOneOfNonneg decayExp (ballActionBoundNonneg d)
    in
    subst ((ballMass d *ℝ Conditioned.expRealDec decayExp (-ℝ ballActionBound d)) ≤ℝ_)
      (mulOneʳ 1ℝ)
      (mulMonotoneNonnegative
        (strictToNonnegative (ballMassPositive d))
        ballMassLeOne
        (Conditioned.expNonnegativeDec decayExp (-ℝ ballActionBound d))
        expBallLeOne)

  borelConditionalNormalizedRatioPeierlsBound :
    ∀ {laws n beta epsilon inside U_ext}
      (rLaws : PositiveRatioLaws)
      (d : BorelConditionalBlockPeierlsData laws n beta epsilon inside U_ext) →
    (H.admittedIntegral (length inside) _ (admittedFullNum d)
     /ℝ H.admittedIntegral (length inside) _ (admittedFullDen d))
    ≤ℝ
    (Conditioned.expRealDec decayExp (-ℝ (beta *ℝ epsilon))
     /ℝ (ballMass d *ℝ Conditioned.expRealDec decayExp (-ℝ ballActionBound d)))
  borelConditionalNormalizedRatioPeierlsBound {laws} {n} {beta} {epsilon} {inside} {U_ext} rLaws d =
    let
      k = length inside
      ext = blockExteriorFactor n beta inside U_ext
      extPos = blockExteriorFactorPositive n beta inside U_ext
      incNum = H.admittedIntegral k _ (admittedIncNum d)
      incDen = H.admittedIntegral k _ (admittedIncDen d)
      ballWt = ballMass d *ℝ Conditioned.expRealDec decayExp (-ℝ ballActionBound d)
      tail = Conditioned.expRealDec decayExp (-ℝ (beta *ℝ epsilon))
      tailNonneg = Conditioned.expNonnegativeDec decayExp (-ℝ (beta *ℝ epsilon))
      ballWtPos =
        mulPositive rLaws (ballMassPositive d)
          (Conditioned.expPositiveDec decayExp (-ℝ ballActionBound d))
      incDenLower = borelIncidentDenominatorLower d
      incDenPos = ltLeTrans rLaws ballWtPos incDenLower
      ratioCancel =
        trans
          (cong₂ _/ℝ_
            (borelFullNumeratorFactorization d)
            (borelFullDenominatorFactorization d))
          (divPositiveCancelLeft rLaws extPos)
      stepNum =
        divMonoLeft rLaws incDenPos (borelIncidentNumeratorUpper d)
      stepDen =
        divMonoRightAntitone rLaws tailNonneg ballWtPos incDenLower
    in
    subst (_≤ℝ tail /ℝ ballWt) (sym ratioCancel) (≤ℝ-trans stepNum stepDen)

------------------------------------------------------------------------
-- 4. Phase 2B Consumer Connection (ConcreteSU3BernoulliWeakCoupling)
------------------------------------------------------------------------

module Phase2BBorelConditionalConsumer
    {linkCount : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory 3
      (ConcreteRange.ConcreteMatrix 3) ConcreteRange.C.ComplexPair)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (normalizer : ℝ)
    (agreement : ConcreteBridge.CertifiedSUNConcreteUnitaryTraceAgreement
      {N = 3} theory (Conditioned.asCoreTraceData traceData) normalizer)
    (e : PureMath.BernoulliRealExponential)
    (n : Nat) (beta : ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (decode : Vec (SUN.SUNMatrixElement theory) linkCount →
      Variable.SUNPeriodicLinks theory n)
    (divide : ℝ → ℝ → ℝ)
    (haar : Analytic.NormalizedHaarTheory (SUN.sunMatrixGroup theory))
  where

  module Weak = Conditioned.ConcreteSU3BernoulliWeakCoupling
    theory traceData normalizer agreement e n beta oneLink decode divide
  module Borel = SU3BorelHaarConditionalPeierls
    theory traceData Weak.concreteSU3TraceRange
    (Conditioned.bernoulliAsDecayingExponential e) haar

  -- Strengthened weak-coupling threshold needed when dividing by a
  -- polynomial-in-beta local Haar ball mass `ballMass ~ c * beta^(-4k)`:
  --   exp(-(beta*epsilon)) / (ballMass * exp(-ballActionBound)) <= 1/16000
  -- (unlike bare `beta * epsilon >= 14`, this explicitly pays the local ball).
  record StrengthenedBorelWeakCouplingThreshold
      {laws : Borel.BorelHaarProductLaws}
      {epsilon : ℝ}
      {inside : List (Torus.PositiveBond (suc n))}
      {U_ext : Weak.Links}
      (d : Borel.BorelConditionalBlockPeierlsData laws n beta epsilon inside U_ext) : Set₁ where
    field
      ratioBelowOneOver16000 :
        (PureMath.exp e (-ℝ (beta *ℝ epsilon))
         /ℝ (Borel.ballMass d *ℝ PureMath.exp e (-ℝ Borel.ballActionBound d)))
        ≤ℝ (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ)

  open StrengthenedBorelWeakCouplingThreshold public

  borelConditionalProbabilityBelowOneOver16000 :
    ∀ {laws epsilon inside U_ext}
      (rLaws : Borel.PositiveRatioLaws)
      (d : Borel.BorelConditionalBlockPeierlsData laws n beta epsilon inside U_ext) →
    StrengthenedBorelWeakCouplingThreshold d →
    (Borel.H.admittedIntegral (length inside) _ (Borel.admittedFullNum d)
     /ℝ Borel.H.admittedIntegral (length inside) _ (Borel.admittedFullDen d))
    ≤ℝ (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ)
  borelConditionalProbabilityBelowOneOver16000 rLaws d thresh =
    ≤ℝ-trans (Borel.borelConditionalNormalizedRatioPeierlsBound rLaws d) (ratioBelowOneOver16000 thresh)

  -- Directly discharges `exp(-(beta*epsilon)) <= 1/16000` and feeds the Phase 2B
  -- `ConcreteSU3ConditionedRhoTransport` consumer from the Borel-Haar conditional
  -- local-ball threshold alone (no separate `14 <= beta * epsilon` premise!).
  borelConditionalExpBoundFromBallThreshold :
    ∀ {laws epsilon inside U_ext}
      (rLaws : Borel.PositiveRatioLaws)
      (d : Borel.BorelConditionalBlockPeierlsData laws n beta epsilon inside U_ext) →
    StrengthenedBorelWeakCouplingThreshold d →
    PureMath.exp e (-ℝ (beta *ℝ epsilon))
    ≤ℝ (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ)
  borelConditionalExpBoundFromBallThreshold {epsilon = epsilon} rLaws d thresh =
    let
      tail = PureMath.exp e (-ℝ (beta *ℝ epsilon))
      tailNonneg = strictToNonnegative (PureMath.expPositive e (-ℝ (beta *ℝ epsilon)))
      ballWt = Borel.ballMass d *ℝ PureMath.exp e (-ℝ Borel.ballActionBound d)
      ballWtPos =
        Borel.mulPositive rLaws (Borel.ballMassPositive d)
          (PureMath.expPositive e (-ℝ Borel.ballActionBound d))
      tailLeDiv : tail ≤ℝ (tail /ℝ ballWt)
      tailLeDiv =
        subst (_≤ℝ (tail /ℝ ballWt)) (Borel.divOneRight rLaws tail)
          (Borel.divMonoRightAntitone rLaws tailNonneg ballWtPos (Borel.borelBallWeightLeOne d))
    in
    ≤ℝ-trans tailLeDiv (ratioBelowOneOver16000 thresh)

  borelConditionalRhoTransport :
    Phase2BObs.natScaleℝ Entropy.eight (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ)
      ≤ℝ Weak.oneOver2000 →
    ∀ {lawsBorel epsilon inside U_ext}
      (rLaws : Borel.PositiveRatioLaws)
      (d : Borel.BorelConditionalBlockPeierlsData lawsBorel n beta epsilon inside U_ext) →
    StrengthenedBorelWeakCouplingThreshold d →
    Weak.ConcreteSU3ConditionedRhoTransport epsilon Weak.oneOver2000
  borelConditionalRhoTransport eightLe2000 rLaws d thresh =
    record
      { expBound = borelConditionalExpBoundFromBallThreshold rLaws d thresh
      ; rhoCalibration = eightLe2000
      ; rhoNonnegative = Weak.oneOver2000Nonnegative
      ; rhoBelowTraceKPThreshold = ≤ℝ-refl
      }

  private
    divCrossLeFromPositiveRatioLaws :
      (rLaws : Borel.PositiveRatioLaws) →
      ∀ {x y z : ℝ} →
      0ℝ <ℝ y → 0ℝ <ℝ z →
      (x *ℝ z) ≤ℝ y →
      (x /ℝ y) ≤ℝ (1ℝ /ℝ z)
    divCrossLeFromPositiveRatioLaws rLaws {x} {y} {z} yPos zPos xz≤y =
      let
        yzPos = Borel.mulPositive rLaws yPos zPos
        zyPos = Borel.mulPositive rLaws zPos yPos
        step1 : (x /ℝ y) ≡ ((z *ℝ x) /ℝ (z *ℝ y))
        step1 = sym (Borel.divPositiveCancelLeft rLaws zPos)
        zx≤y1 : (z *ℝ x) ≤ℝ (y *ℝ 1ℝ)
        zx≤y1 = subst (_≤ℝ (y *ℝ 1ℝ)) (*-comm x z) (subst ((x *ℝ z) ≤ℝ_) (sym (mulOneʳ y)) xz≤y)
        step2 : ((z *ℝ x) /ℝ (z *ℝ y)) ≤ℝ ((y *ℝ 1ℝ) /ℝ (z *ℝ y))
        step2 = Borel.divMonoLeft rLaws zyPos zx≤y1
        step3 : ((y *ℝ 1ℝ) /ℝ (z *ℝ y)) ≡ (1ℝ /ℝ z)
        step3 =
          trans
            (cong ((y *ℝ 1ℝ) /ℝ_) (*-comm z y))
            (Borel.divPositiveCancelLeft rLaws yPos)
      in
      subst (_≤ℝ (1ℝ /ℝ z)) (sym step1) (subst (((z *ℝ x) /ℝ (z *ℝ y)) ≤ℝ_) step3 step2)

    expNatScaleIsPower :
      ∀ (m : Nat) (x : ℝ) →
      PureMath.exp e (Phase2BObs.natScaleℝ m x)
      ≡ Phase2BObs.realPower (PureMath.exp e x) m
    expNatScaleIsPower zero x = PureMath.expZero e
    expNatScaleIsPower (suc m) x =
      trans
        (PureMath.expAdd e x (Phase2BObs.natScaleℝ m x))
        (cong (PureMath.exp e x *ℝ_) (expNatScaleIsPower m x))

    expNegAddInv : ∀ x → (PureMath.exp e (-ℝ x) *ℝ PureMath.exp e x) ≡ 1ℝ
    expNegAddInv x =
      trans (sym (PureMath.expAdd e (-ℝ x) x))
        (trans (cong (PureMath.exp e) (trans (+-comm (-ℝ x) x) (addInvRightℝ x)))
          (PureMath.expZero e))

  record StrengthenedLogThresholdInputs
      {laws : Borel.BorelHaarProductLaws}
      {epsilon : ℝ}
      {inside : List (Torus.PositiveBond (suc n))}
      {U_ext : Weak.Links}
      (d : Borel.BorelConditionalBlockPeierlsData laws n beta epsilon inside U_ext) : Set₁ where
    field
      cPow logBeta logFactor : ℝ
      cPowNonneg : 0ℝ ≤ℝ cPow
      betaNonneg : 0ℝ ≤ℝ beta
      expLogBeta : PureMath.exp e logBeta ≡ beta
      expLogFactorScale :
        (PureMath.exp e logFactor *ℝ cPow) ≡ Phase2BObs.natScaleℝ 16000 1ℝ
      ballMassPolyLower :
        cPow ≤ℝ (Borel.ballMass d *ℝ Phase2BObs.realPower beta (Agda.Builtin.Nat._*_ 4 (length inside)))
      strengthenedLogThreshold :
        (Borel.ballActionBound d
         +ℝ (Phase2BObs.natScaleℝ (Agda.Builtin.Nat._*_ 4 (length inside)) logBeta +ℝ logFactor))
        ≤ℝ (beta *ℝ epsilon)

  open StrengthenedLogThresholdInputs public

  strengthenedThresholdFromLogBound :
    ∀ {laws epsilon inside U_ext}
      (rLaws : Borel.PositiveRatioLaws)
      (d : Borel.BorelConditionalBlockPeierlsData laws n beta epsilon inside U_ext) →
    0ℝ <ℝ Phase2BObs.natScaleℝ 16000 1ℝ →
    StrengthenedLogThresholdInputs d →
    StrengthenedBorelWeakCouplingThreshold d
  strengthenedThresholdFromLogBound {inside = inside} rLaws d pos16000 inp =
    record
      { ratioBelowOneOver16000 =
          divCrossLeFromPositiveRatioLaws rLaws ballWtPos pos16000 crossBound
      }
    where
    k = length inside
    S = Borel.ballActionBound d
    L4k = Phase2BObs.natScaleℝ (Agda.Builtin.Nat._*_ 4 k) (logBeta inp)
    LF = logFactor inp
    rhs = S +ℝ (L4k +ℝ LF)

    ballWt = Borel.ballMass d *ℝ PureMath.exp e (-ℝ S)
    ballWtPos =
      Borel.mulPositive rLaws (Borel.ballMassPositive d)
        (PureMath.expPositive e (-ℝ S))

    expBeta4k : PureMath.exp e L4k ≡ Phase2BObs.realPower beta (Agda.Builtin.Nat._*_ 4 k)
    expBeta4k =
      trans
        (expNatScaleIsPower (Agda.Builtin.Nat._*_ 4 k) (logBeta inp))
        (cong (λ b → Phase2BObs.realPower b (Agda.Builtin.Nat._*_ 4 k)) (expLogBeta inp))

    expNegRhsSplit :
      PureMath.exp e (-ℝ rhs)
      ≡ PureMath.exp e (-ℝ S) *ℝ (PureMath.exp e (-ℝ L4k) *ℝ PureMath.exp e (-ℝ LF))
    expNegRhsSplit =
      trans
        (cong (PureMath.exp e) (negℝ-add S (L4k +ℝ LF)))
        (trans
          (PureMath.expAdd e (-ℝ S) (-ℝ (L4k +ℝ LF)))
          (cong (PureMath.exp e (-ℝ S) *ℝ_)
            (trans
              (cong (PureMath.exp e) (negℝ-add L4k LF))
              (PureMath.expAdd e (-ℝ L4k) (-ℝ LF)))))

    cancelFactor :
      (PureMath.exp e (-ℝ LF) *ℝ (PureMath.exp e LF *ℝ cPow inp)) ≡ cPow inp
    cancelFactor =
      trans
        (sym (*-assoc (PureMath.exp e (-ℝ LF)) (PureMath.exp e LF) (cPow inp)))
        (trans
          (cong (_*ℝ cPow inp) (expNegAddInv LF))
          (mulOneˡ (cPow inp)))

    cancelBeta4k :
      (PureMath.exp e (-ℝ L4k) *ℝ (Borel.ballMass d *ℝ Phase2BObs.realPower beta (Agda.Builtin.Nat._*_ 4 k)))
      ≡ Borel.ballMass d
    cancelBeta4k =
      trans
        (cong (λ p → PureMath.exp e (-ℝ L4k) *ℝ (Borel.ballMass d *ℝ p)) (sym expBeta4k))
        (trans
          (cong (PureMath.exp e (-ℝ L4k) *ℝ_) (*-comm (Borel.ballMass d) (PureMath.exp e L4k)))
          (trans
            (sym (*-assoc (PureMath.exp e (-ℝ L4k)) (PureMath.exp e L4k) (Borel.ballMass d)))
            (trans
              (cong (_*ℝ Borel.ballMass d) (expNegAddInv L4k))
              (mulOneˡ (Borel.ballMass d)))))

    stepAntitone :
      (PureMath.exp e (-ℝ (beta *ℝ _)) *ℝ Phase2BObs.natScaleℝ 16000 1ℝ)
      ≤ℝ (PureMath.exp e (-ℝ rhs) *ℝ (PureMath.exp e LF *ℝ cPow inp))
    stepAntitone =
      subst
        (λ s → (PureMath.exp e (-ℝ (beta *ℝ _)) *ℝ Phase2BObs.natScaleℝ 16000 1ℝ) ≤ℝ (PureMath.exp e (-ℝ rhs) *ℝ s))
        (sym (expLogFactorScale inp))
        (mulMonotoneNonnegative
          (strictToNonnegative (PureMath.expPositive e (-ℝ (beta *ℝ _))))
          (PureMath.expNegativeAntitone e (strengthenedLogThreshold inp))
          (strictToNonnegative pos16000)
          ≤ℝ-refl)

    stepFactor :
      (PureMath.exp e (-ℝ rhs) *ℝ (PureMath.exp e LF *ℝ cPow inp))
      ≡ (PureMath.exp e (-ℝ S) *ℝ (PureMath.exp e (-ℝ L4k) *ℝ cPow inp))
    stepFactor =
      trans
        (cong (_*ℝ (PureMath.exp e LF *ℝ cPow inp)) expNegRhsSplit)
        (trans
          (*-assoc (PureMath.exp e (-ℝ S)) (PureMath.exp e (-ℝ L4k) *ℝ PureMath.exp e (-ℝ LF)) (PureMath.exp e LF *ℝ cPow inp))
          (cong (PureMath.exp e (-ℝ S) *ℝ_)
            (trans
              (*-assoc (PureMath.exp e (-ℝ L4k)) (PureMath.exp e (-ℝ LF)) (PureMath.exp e LF *ℝ cPow inp))
              (cong (PureMath.exp e (-ℝ L4k) *ℝ_) cancelFactor))))

    stepBall :
      (PureMath.exp e (-ℝ S) *ℝ (PureMath.exp e (-ℝ L4k) *ℝ cPow inp))
      ≤ℝ ballWt
    stepBall =
      subst
        (λ rhsWt → (PureMath.exp e (-ℝ S) *ℝ (PureMath.exp e (-ℝ L4k) *ℝ cPow inp)) ≤ℝ rhsWt)
        (*-comm (PureMath.exp e (-ℝ S)) (Borel.ballMass d))
        (mulMonotoneNonnegative
          (strictToNonnegative (PureMath.expPositive e (-ℝ S)))
          ≤ℝ-refl
          (mulNonnegative
            (strictToNonnegative (PureMath.expPositive e (-ℝ L4k)))
            (cPowNonneg inp))
          (subst
            (λ z → (PureMath.exp e (-ℝ L4k) *ℝ cPow inp) ≤ℝ z)
            cancelBeta4k
            (mulMonotoneNonnegative
              (strictToNonnegative (PureMath.expPositive e (-ℝ L4k)))
              ≤ℝ-refl
              (cPowNonneg inp)
              (ballMassPolyLower inp))))

    crossBound :
      (PureMath.exp e (-ℝ (beta *ℝ _)) *ℝ Phase2BObs.natScaleℝ 16000 1ℝ)
      ≤ℝ ballWt
    crossBound =
      ≤ℝ-trans
        (subst ((PureMath.exp e (-ℝ (beta *ℝ _)) *ℝ Phase2BObs.natScaleℝ 16000 1ℝ) ≤ℝ_)
          stepFactor
          stepAntitone)
        stepBall

  borelConditionalRhoTransportFromLogBound :
    Phase2BObs.natScaleℝ Entropy.eight (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ)
      ≤ℝ Weak.oneOver2000 →
    ∀ {lawsBorel epsilon inside U_ext}
      (rLaws : Borel.PositiveRatioLaws)
      (d : Borel.BorelConditionalBlockPeierlsData lawsBorel n beta epsilon inside U_ext) →
    0ℝ <ℝ Phase2BObs.natScaleℝ 16000 1ℝ →
    StrengthenedLogThresholdInputs d →
    Weak.ConcreteSU3ConditionedRhoTransport epsilon Weak.oneOver2000
  borelConditionalRhoTransportFromLogBound eightLe2000 rLaws d pos16000 inp =
    borelConditionalRhoTransport eightLe2000 rLaws d
      (strengthenedThresholdFromLogBound rLaws d pos16000 inp)

  ----------------------------------------------------------------------
  -- One-link SU(3) chart-ball lower bound -> k-link ballMassPolyLower
  -- via `YMClaySU3ProductHaarBallIterationExact.productChartBallLowerBound`.
  --
  -- Consumes a one-link Haar ball bound `c0 * r^8 <= ∫ oneLinkIndicator`
  -- together with product factorization and the weak-coupling radius
  -- calibration `1 <= r^2 * beta` to discharge `ballMassPolyLower` in
  -- `StrengthenedLogThresholdInputs` without assuming `beta^(4k)` directly.
  ----------------------------------------------------------------------

  private
    module BallH = BallIter.Iteration haar

    regroupMul4ℝ : ∀ a b c d →
      ((a *ℝ b) *ℝ (c *ℝ d)) ≡ ((a *ℝ c) *ℝ (b *ℝ d))
    regroupMul4ℝ a b c d =
      trans (*-assoc a b (c *ℝ d))
        (trans
          (cong (a *ℝ_)
            (trans (sym (*-assoc b c d))
              (trans (cong (_*ℝ d) (*-comm b c))
                (*-assoc c b d))))
          (sym (*-assoc a c (b *ℝ d))))

    realPowerOne : ∀ k → Phase2BObs.realPower 1ℝ k ≡ 1ℝ
    realPowerOne zero = refl
    realPowerOne (suc k) = trans (mulOneˡ (Phase2BObs.realPower 1ℝ k)) (realPowerOne k)

    realPowEqRealPower : ∀ x k → BallIter.realPow x k ≡ Phase2BObs.realPower x k
    realPowEqRealPower x zero = refl
    realPowEqRealPower x (suc k) = cong (x *ℝ_) (realPowEqRealPower x k)

    realPowerMul : ∀ a b k →
      Phase2BObs.realPower (a *ℝ b) k
      ≡ Phase2BObs.realPower a k *ℝ Phase2BObs.realPower b k
    realPowerMul a b zero = sym (mulOneʳ 1ℝ)
    realPowerMul a b (suc k) =
      trans
        (cong ((a *ℝ b) *ℝ_) (realPowerMul a b k))
        (regroupMul4ℝ a b (Phase2BObs.realPower a k) (Phase2BObs.realPower b k))

    realPowerAdd : ∀ x m k →
      Phase2BObs.realPower x (Agda.Builtin.Nat._+_ m k)
      ≡ Phase2BObs.realPower x m *ℝ Phase2BObs.realPower x k
    realPowerAdd x zero k = sym (mulOneˡ (Phase2BObs.realPower x k))
    realPowerAdd x (suc m) k =
      trans
        (cong (x *ℝ_) (realPowerAdd x m k))
        (sym (*-assoc x (Phase2BObs.realPower x m) (Phase2BObs.realPower x k)))

    realPowerMulNat : ∀ x m k →
      Phase2BObs.realPower x (Agda.Builtin.Nat._*_ m k)
      ≡ Phase2BObs.realPower (Phase2BObs.realPower x m) k
    realPowerMulNat x zero k = sym (realPowerOne k)
    realPowerMulNat x (suc m) k =
      trans
        (realPowerAdd x k (Agda.Builtin.Nat._*_ m k))
        (trans
          (cong (Phase2BObs.realPower x k *ℝ_) (realPowerMulNat x m k))
          (sym (realPowerMul x (Phase2BObs.realPower x m) k)))

  productBallMassLowerFromOneLink :
    ∀ {inside : List (Torus.PositiveBond (suc n))}
      (ballInd : Vec Borel.Link (length inside) → ℝ)
      (admittedBall : Borel.H.ProductAdmitted (length inside) ballInd)
      (oneLinkIndicator : Borel.Link → ℝ)
      (oneLinkEvidence : Analytic.Integrable haar oneLinkIndicator)
      (c0 r : ℝ) →
    0ℝ ≤ℝ c0 →
    0ℝ ≤ℝ r →
    Borel.H.admittedIntegral (length inside) ballInd admittedBall
    ≡ BallIter.realPow (Analytic.integral haar oneLinkIndicator oneLinkEvidence) (length inside) →
    0ℝ ≤ℝ Analytic.integral haar oneLinkIndicator oneLinkEvidence →
    (c0 *ℝ BallIter.realPow r 8) ≤ℝ Analytic.integral haar oneLinkIndicator oneLinkEvidence →
    BallH.lowerPower c0 r (length inside)
    ≤ℝ Borel.H.admittedIntegral (length inside) ballInd admittedBall
  productBallMassLowerFromOneLink
      ballInd admittedBall oneLinkIndicator oneLinkEvidence c0 r
      0≤c0 0≤r factorization oneMassNonneg oneLower =
    BallH.productChartBallLowerBound
      ballInd admittedBall oneLinkIndicator oneLinkEvidence c0 r
      factorization oneMassNonneg oneLower
      (mulNonnegative 0≤c0 (BallIter.realPowNonnegative 0≤r 8))

  record OneLinkChartBallThresholdInputs
      {laws : Borel.BorelHaarProductLaws}
      {epsilon : ℝ}
      {inside : List (Torus.PositiveBond (suc n))}
      {U_ext : Weak.Links}
      (d : Borel.BorelConditionalBlockPeierlsData laws n beta epsilon inside U_ext) : Set₁ where
    field
      oneLinkIndicator : Borel.Link → ℝ
      oneLinkEvidence : Analytic.Integrable haar oneLinkIndicator
      c0 r logBeta logFactor : ℝ
      c0Nonneg : 0ℝ ≤ℝ c0
      rNonneg : 0ℝ ≤ℝ r
      betaNonneg : 0ℝ ≤ℝ beta
      radiusScaleCalibrated : 1ℝ ≤ℝ (r *ℝ r) *ℝ beta
      oneLinkLower :
        (c0 *ℝ BallIter.realPow r 8)
        ≤ℝ Analytic.integral haar oneLinkIndicator oneLinkEvidence
      productFactorization :
        Borel.H.admittedIntegral (length inside) (Borel.ballInd d) (Borel.admittedBall d)
        ≡ BallIter.realPow (Analytic.integral haar oneLinkIndicator oneLinkEvidence) (length inside)
      ballMassFromProduct :
        BallH.lowerPower c0 r (length inside) ≤ℝ Borel.ballMass d
      expLogBeta : PureMath.exp e logBeta ≡ beta
      expLogFactorScale :
        (PureMath.exp e logFactor *ℝ BallIter.realPow c0 (length inside))
        ≡ Phase2BObs.natScaleℝ 16000 1ℝ
      strengthenedLogThreshold :
        (Borel.ballActionBound d
         +ℝ (Phase2BObs.natScaleℝ (Agda.Builtin.Nat._*_ 4 (length inside)) logBeta +ℝ logFactor))
        ≤ℝ (beta *ℝ epsilon)

  open OneLinkChartBallThresholdInputs public

  strengthenedThresholdFromOneLinkBall :
    ∀ {laws epsilon inside U_ext}
      (d : Borel.BorelConditionalBlockPeierlsData laws n beta epsilon inside U_ext) →
    OneLinkChartBallThresholdInputs d →
    StrengthenedLogThresholdInputs d
  strengthenedThresholdFromOneLinkBall {inside = inside} d inp =
    record
      { cPow = BallIter.realPow (c0 inp) k
      ; logBeta = logBeta inp
      ; logFactor = logFactor inp
      ; cPowNonneg = BallIter.realPowNonnegative (c0Nonneg inp) k
      ; betaNonneg = betaNonneg inp
      ; expLogBeta = expLogBeta inp
      ; expLogFactorScale = expLogFactorScale inp
      ; ballMassPolyLower = polyLower
      ; strengthenedLogThreshold = strengthenedLogThreshold inp
      }
    where
    k = length inside
    c = c0 inp
    rad = r inp
    r2b = (rad *ℝ rad) *ℝ beta
    r8Nonneg = BallIter.realPowNonnegative (rNonneg inp) 8
    c0r8Nonneg = mulNonnegative (c0Nonneg inp) r8Nonneg
    beta4Nonneg = BallIter.realPowNonnegative (betaNonneg inp) 4
    r2bNonneg = mulNonnegative (mulNonnegative (rNonneg inp) (rNonneg inp)) (betaNonneg inp)

    oneLeR2B4 : 1ℝ ≤ℝ BallIter.realPow r2b 4
    oneLeR2B4 =
      subst (_≤ℝ BallIter.realPow r2b 4) (realPowerOne 4)
        (BallIter.realPowMonotone (strictToNonnegative zeroLtOne) (radiusScaleCalibrated inp) r2bNonneg 4)

    r8Beta4Eq :
      (BallIter.realPow rad 8 *ℝ BallIter.realPow beta 4)
      ≡ BallIter.realPow r2b 4
    r8Beta4Eq =
      trans
        (cong₂ _*ℝ_ (realPowEqRealPower rad 8) (realPowEqRealPower beta 4))
        (trans
          (cong (_*ℝ Phase2BObs.realPower beta 4)
            (trans (realPowerMulNat rad 2 4)
              (cong (λ x → Phase2BObs.realPower x 4) (cong (rad *ℝ_) (mulOneʳ rad)))))
          (trans
            (sym (realPowerMul (rad *ℝ rad) beta 4))
            (sym (realPowEqRealPower r2b 4))))

    c0LeScaled :
      c ≤ℝ ((c *ℝ BallIter.realPow rad 8) *ℝ BallIter.realPow beta 4)
    c0LeScaled =
      subst (_≤ℝ ((c *ℝ BallIter.realPow rad 8) *ℝ BallIter.realPow beta 4))
        (mulOneʳ c)
        (subst (c *ℝ 1ℝ ≤ℝ_)
          (trans (cong (c *ℝ_) (sym r8Beta4Eq)) (sym (*-assoc c (BallIter.realPow rad 8) (BallIter.realPow beta 4))))
          (mulMonotoneNonnegative (c0Nonneg inp) ≤ℝ-refl (strictToNonnegative zeroLtOne) oneLeR2B4))

    c0kLeLower :
      BallIter.realPow c k
      ≤ℝ (BallH.lowerPower c rad k *ℝ Phase2BObs.realPower beta (Agda.Builtin.Nat._*_ 4 k))
    c0kLeLower =
      subst (BallIter.realPow c k ≤ℝ_)
        (trans
          (realPowEqRealPower ((c *ℝ BallIter.realPow rad 8) *ℝ BallIter.realPow beta 4) k)
          (trans
            (realPowerMul (c *ℝ BallIter.realPow rad 8) (BallIter.realPow beta 4) k)
            (cong₂ _*ℝ_
              (sym (realPowEqRealPower (c *ℝ BallIter.realPow rad 8) k))
              (trans
                (cong (λ b4 → Phase2BObs.realPower b4 k) (realPowEqRealPower beta 4))
                (sym (realPowerMulNat beta 4 k))))))
        (BallIter.realPowMonotone (c0Nonneg inp) c0LeScaled (mulNonnegative c0r8Nonneg beta4Nonneg) k)

    beta4kNonneg : 0ℝ ≤ℝ Phase2BObs.realPower beta (Agda.Builtin.Nat._*_ 4 k)
    beta4kNonneg =
      subst (0ℝ ≤ℝ_)
        (realPowEqRealPower beta (Agda.Builtin.Nat._*_ 4 k))
        (BallIter.realPowNonnegative (betaNonneg inp) (Agda.Builtin.Nat._*_ 4 k))

    polyLower :
      BallIter.realPow c k
      ≤ℝ (Borel.ballMass d *ℝ Phase2BObs.realPower beta (Agda.Builtin.Nat._*_ 4 k))
    polyLower =
      ≤ℝ-trans c0kLeLower
        (mulMonotoneNonnegative
          (BallIter.realPowNonnegative c0r8Nonneg k)
          (ballMassFromProduct inp)
          beta4kNonneg
          ≤ℝ-refl)

  borelConditionalRhoTransportFromOneLinkBall :
    Phase2BObs.natScaleℝ Entropy.eight (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ)
      ≤ℝ Weak.oneOver2000 →
    ∀ {lawsBorel epsilon inside U_ext}
      (rLaws : Borel.PositiveRatioLaws)
      (d : Borel.BorelConditionalBlockPeierlsData lawsBorel n beta epsilon inside U_ext) →
    0ℝ <ℝ Phase2BObs.natScaleℝ 16000 1ℝ →
    OneLinkChartBallThresholdInputs d →
    Weak.ConcreteSU3ConditionedRhoTransport epsilon Weak.oneOver2000
  borelConditionalRhoTransportFromOneLinkBall eightLe2000 rLaws d pos16000 inp =
    borelConditionalRhoTransportFromLogBound eightLe2000 rLaws d pos16000
      (strengthenedThresholdFromOneLinkBall d inp)

------------------------------------------------------------------------
-- 5. Exact Obstructions on the Literal SU(3) Carrier (Zero Postulates)
------------------------------------------------------------------------

-- Obstruction 1: Arbitrary exterior links can be frustrated in Z_3 subset SU(3)
-- on every 4D periodic torus of side L = suc (suc (suc m)) >= 3.
-- Setting the 5 far edges of p_1..p_5 around b_0 = (origin, axis 0) to `omega1`
-- and all other exterior links to `id3` makes the large-field choice `u = omega1`
-- (plaquette p_0 deficit 3/2 > 0) have strictly LOWER incident action (3/2) than
-- the identity choice `u = id3` (plaquette p_0 deficit 0, total deficit 15/2).

data Z3Center : Set where
  id3 omega1 omega2 : Z3Center

z3Mul : Z3Center → Z3Center → Z3Center
z3Mul id3 g = g
z3Mul g id3 = g
z3Mul omega1 omega1 = omega2
z3Mul omega1 omega2 = id3
z3Mul omega2 omega1 = id3
z3Mul omega2 omega2 = omega1

z3Inv : Z3Center → Z3Center
z3Inv id3 = id3
z3Inv omega1 = omega2
z3Inv omega2 = omega1

private
  z3Assoc : ∀ a b c → z3Mul (z3Mul a b) c ≡ z3Mul a (z3Mul b c)
  z3Assoc id3 b c = refl
  z3Assoc omega1 id3 c = refl
  z3Assoc omega1 omega1 id3 = refl
  z3Assoc omega1 omega1 omega1 = refl
  z3Assoc omega1 omega1 omega2 = refl
  z3Assoc omega1 omega2 id3 = refl
  z3Assoc omega1 omega2 omega1 = refl
  z3Assoc omega1 omega2 omega2 = refl
  z3Assoc omega2 id3 c = refl
  z3Assoc omega2 omega1 id3 = refl
  z3Assoc omega2 omega1 omega1 = refl
  z3Assoc omega2 omega1 omega2 = refl
  z3Assoc omega2 omega2 id3 = refl
  z3Assoc omega2 omega2 omega1 = refl
  z3Assoc omega2 omega2 omega2 = refl

  z3IdL : ∀ a → z3Mul id3 a ≡ a
  z3IdL _ = refl

  z3IdR : ∀ a → z3Mul a id3 ≡ a
  z3IdR id3 = refl
  z3IdR omega1 = refl
  z3IdR omega2 = refl

  z3InvL : ∀ a → z3Mul (z3Inv a) a ≡ id3
  z3InvL id3 = refl
  z3InvL omega1 = refl
  z3InvL omega2 = refl

  z3InvR : ∀ a → z3Mul a (z3Inv a) ≡ id3
  z3InvR id3 = refl
  z3InvR omega1 = refl
  z3InvR omega2 = refl

  z3InvProd : ∀ a b → z3Inv (z3Mul a b) ≡ z3Mul (z3Inv b) (z3Inv a)
  z3InvProd id3 id3 = refl
  z3InvProd id3 omega1 = refl
  z3InvProd id3 omega2 = refl
  z3InvProd omega1 id3 = refl
  z3InvProd omega1 omega1 = refl
  z3InvProd omega1 omega2 = refl
  z3InvProd omega2 id3 = refl
  z3InvProd omega2 omega1 = refl
  z3InvProd omega2 omega2 = refl

  z3InvInv : ∀ a → z3Inv (z3Inv a) ≡ a
  z3InvInv id3 = refl
  z3InvInv omega1 = refl
  z3InvInv omega2 = refl

z3ExactGroup : Bond.ExactLinkGroup Z3Center
z3ExactGroup = record
  { identity = id3
  ; multiply = z3Mul
  ; inverse = z3Inv
  ; multiplyAssociative = z3Assoc
  ; identityLeft = z3IdL
  ; identityRight = z3IdR
  ; inverseLeft = z3InvL
  ; inverseRight = z3InvR
  ; inverseProduct = z3InvProd
  ; inverseInverse = z3InvInv
  }

z3NormalizedTrace : Z3Center → ℚ
z3NormalizedTrace id3 = 1ℚ
z3NormalizedTrace omega1 = - ((+ 1) / 2)
z3NormalizedTrace omega2 = - ((+ 1) / 2)

z3PlaquetteDeficit : Z3Center → ℚ
z3PlaquetteDeficit g = 1ℚ - z3NormalizedTrace g

z3TrivialRealization :
  ∀ n → Bond.PeriodicBondField n Z3Center →
  Bond.PeriodicBondGaugeRealization n Z3Center z3ExactGroup
z3TrivialRealization n links =
  Covariance.literalPeriodicBondGaugeRealization
    z3ExactGroup (Geometry.periodicStepInverseLaws n)
    links (λ _ → id3)

module FrustratedZ3ExteriorCounterexample (m : Nat) where
  nSide : Nat
  nSide = suc (suc (suc m))

  nPred : Nat
  nPred = suc (suc m)

  originSite : Periodic.PeriodicBlock nPred
  originSite =
    Torus.pair (Torus.pair Torus.zeroᵢ Torus.zeroᵢ) (Torus.pair Torus.zeroᵢ Torus.zeroᵢ)

  b₀ : Torus.PositiveBond nSide
  b₀ = Torus.pair originSite Torus.zeroᵢ

  -- Five distinct far exterior bonds of the 5 plaquettes p_1..p_5 incident to b_0
  far1 far2 far3 far4 far5 : Torus.PositiveBond nSide
  far1 = Torus.pair (Bond.negativeStep originSite Plaquette.axis1) Torus.zeroᵢ
  far2 = Torus.pair (Bond.positiveStep originSite Plaquette.axis2) Torus.zeroᵢ
  far3 = Torus.pair (Bond.negativeStep originSite Plaquette.axis2) Torus.zeroᵢ
  far4 = Torus.pair (Bond.positiveStep originSite Plaquette.axis3) Torus.zeroᵢ
  far5 = Torus.pair (Bond.negativeStep originSite Plaquette.axis3) Torus.zeroᵢ

  private
    eqBool : Torus.PositiveBond nSide → Torus.PositiveBond nSide → Bool
    eqBool = LocalExt.bondEqBool {n = nPred}

    orB : Bool → Bool → Bool
    orB = LocalExt.orBool

    isFiveFar : Torus.PositiveBond nSide → Bool
    isFiveFar b =
      orB (eqBool b far1)
        (orB (eqBool b far2)
          (orB (eqBool b far3)
            (orB (eqBool b far4) (eqBool b far5))))

  frustratedExterior : Bond.PeriodicBondField nPred Z3Center
  frustratedExterior b with isFiveFar b
  ... | true = omega1
  ... | false = id3

  patchedSingleBond : Z3Center → Bond.PeriodicBondField nPred Z3Center
  patchedSingleBond u b with eqBool b b₀
  ... | true = u
  ... | false = frustratedExterior b

  incidentZ3Deficit : Z3Center → ℚ
  incidentZ3Deficit u =
    Sums.sumRational (LocalExt.incidentCandidatePlaquettes b₀)
      (λ p → z3PlaquetteDeficit
        (Bond.plaquetteHolonomyFromBonds
          (z3TrivialRealization nPred (patchedSingleBond u)) p))

  primaryPlaquette : Plaquette.PeriodicPlaquette nPred
  primaryPlaquette = Torus.pair originSite Torus.zeroᵢ

  primaryPlaquetteDeficit : Z3Center → ℚ
  primaryPlaquetteDeficit u =
    z3PlaquetteDeficit
      (Bond.plaquetteHolonomyFromBonds
        (z3TrivialRealization nPred (patchedSingleBond u)) primaryPlaquette)

-- Concrete L = 3 (m = 0) machine-checked witness:
--   * primaryPlaquetteDeficit id3    = 0     (small-field on p_0)
--   * primaryPlaquetteDeficit omega1 = 3/2   (large-field on p_0)
--   * incidentZ3Deficit omega1       = 3/2 < 15/2 = incidentZ3Deficit id3
frustratedZ3AtL3PrimarySmallAtId :
  FrustratedZ3ExteriorCounterexample.primaryPlaquetteDeficit 0 id3 ≡ 0ℚ
frustratedZ3AtL3PrimarySmallAtId = refl

frustratedZ3AtL3PrimaryLargeAtOmega1 :
  FrustratedZ3ExteriorCounterexample.primaryPlaquetteDeficit 0 omega1 ≡ (+ 3) / 2
frustratedZ3AtL3PrimaryLargeAtOmega1 = refl

frustratedZ3AtL3IncidentAtOmega1 :
  FrustratedZ3ExteriorCounterexample.incidentZ3Deficit 0 omega1 ≡ (+ 3) / 2
frustratedZ3AtL3IncidentAtOmega1 = refl

frustratedZ3AtL3IncidentAtId :
  FrustratedZ3ExteriorCounterexample.incidentZ3Deficit 0 id3 ≡ (+ 15) / 2
frustratedZ3AtL3IncidentAtId = refl

frustratedZ3ExteriorActionGap :
  FrustratedZ3ExteriorCounterexample.incidentZ3Deficit 0 omega1
  < FrustratedZ3ExteriorCounterexample.incidentZ3Deficit 0 id3
frustratedZ3ExteriorActionGap =
  subst (_< FrustratedZ3ExteriorCounterexample.incidentZ3Deficit 0 id3)
    (ℚP.+-identityʳ ((+ 3) / 2))
    (ℚP.+-mono-≤-< (ℚP.≤-refl {(+ 3) / 2}) (ℚP.positive⁻¹ ((+ 6) / 1)))

-- Small-field exterior contrast on the same L = 3 carrier:
-- when every exterior link is flat `id3` (avoiding `frustratedExterior`),
-- `id3` has strictly lower incident action (0) than `omega1` (9),
-- reversing `frustratedZ3ExteriorActionGap`.
module FlatZ3ExteriorContrast where
  open FrustratedZ3ExteriorCounterexample 0

  flatSingleBond : Z3Center → Bond.PeriodicBondField nPred Z3Center
  flatSingleBond u b with LocalExt.bondEqBool {n = nPred} b b₀
  ... | true = u
  ... | false = id3

  flatIncidentZ3Deficit : Z3Center → ℚ
  flatIncidentZ3Deficit u =
    Sums.sumRational (LocalExt.incidentCandidatePlaquettes b₀)
      (λ p → z3PlaquetteDeficit
        (Bond.plaquetteHolonomyFromBonds
          (z3TrivialRealization nPred (flatSingleBond u)) p))

flatZ3AtL3IncidentAtId :
  FlatZ3ExteriorContrast.flatIncidentZ3Deficit id3 ≡ 0ℚ
flatZ3AtL3IncidentAtId = refl

flatZ3AtL3IncidentAtOmega1 :
  FlatZ3ExteriorContrast.flatIncidentZ3Deficit omega1 ≡ (+ 9) / 1
flatZ3AtL3IncidentAtOmega1 = refl

flatZ3ExteriorActionGap :
  FlatZ3ExteriorContrast.flatIncidentZ3Deficit id3
  < FlatZ3ExteriorContrast.flatIncidentZ3Deficit omega1
flatZ3ExteriorActionGap =
  subst (_< FlatZ3ExteriorContrast.flatIncidentZ3Deficit omega1)
    (sym flatZ3AtL3IncidentAtId)
    (subst (0ℚ <_) (sym flatZ3AtL3IncidentAtOmega1)
      (ℚP.positive⁻¹ ((+ 9) / 1)))

-- Obstruction 2: `beta * epsilon = 14` is insufficient against a polynomial
-- Haar-ball volume denominator `ballMass <= c / beta4` (for SU(3), `beta^4`)
-- as `beta` grows past `(c * exp(14) / 16000)^(1/4)`.
fourteenThresholdInsufficientAgainstPolynomialBall :
  (e : PureMath.BernoulliRealExponential) →
  (beta epsilon ballMass ballExp polyBound : ℝ) →
  (beta *ℝ epsilon) ≡ Phase2BObs.natScaleℝ 14 1ℝ →
  0ℝ <ℝ ballMass →
  0ℝ <ℝ ballExp →
  (PureMath.exp e (-ℝ (beta *ℝ epsilon)) /ℝ (ballMass *ℝ ballExp))
    ≤ℝ (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ) →
  (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ) <ℝ polyBound →
  polyBound ≤ℝ (PureMath.exp e (-ℝ (Phase2BObs.natScaleℝ 14 1ℝ)) /ℝ (ballMass *ℝ ballExp)) →
  ⊥
fourteenThresholdInsufficientAgainstPolynomialBall
    e beta epsilon ballMass ballExp polyBound eq14 _ _ bound ltPoly polyLeRatio =
  let
    ratioEq :
      (PureMath.exp e (-ℝ (Phase2BObs.natScaleℝ 14 1ℝ)) /ℝ (ballMass *ℝ ballExp))
      ≡ (PureMath.exp e (-ℝ (beta *ℝ epsilon)) /ℝ (ballMass *ℝ ballExp))
    ratioEq = cong (λ x → PureMath.exp e (-ℝ x) /ℝ (ballMass *ℝ ballExp)) (sym eq14)
    polyLeThreshold =
      ≤ℝ-trans polyLeRatio (subst (λ lhs → lhs ≤ℝ (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ)) (sym ratioEq) bound)
  in
  notLeOfLt ltPoly polyLeThreshold

------------------------------------------------------------------------
-- 6. Residual Gap & Promotion Boundary
------------------------------------------------------------------------

record SmallFieldBoundaryToFullTorusPeierlsGap : Set₁ where
  field
    -- Lifting from small-field-conditioned local blocks (`U_ext` near flat)
    -- to an unconditional full-torus Phase 2B KP bound still requires either:
    --   (a) Bałaban's maximal connected large-field contour + small-field
    --       collar boundary reduction, or
    --   (b) Osterwalder--Seiler chessboard reflection positivity on SU(3).
    fullTorusUnconditionalTailTarget : Set
    fullTorusUnconditionalTailEvidence :
      Evidence fullTorusUnconditionalTailTarget conjectural

borelConditionalPeierlsLevel : ProofLevel
borelConditionalPeierlsLevel = machineChecked

su3FrobeniusDeficitIdentityLevel : ProofLevel
su3FrobeniusDeficitIdentityLevel = machineChecked

frustratedExteriorObstructionLevel : ProofLevel
frustratedExteriorObstructionLevel = machineChecked

clayYangMillsPromotedRemainsFalse : clayYangMillsPromoted ≡ false
clayYangMillsPromotedRemainsFalse = clayYangMillsPromotedIsFalse
