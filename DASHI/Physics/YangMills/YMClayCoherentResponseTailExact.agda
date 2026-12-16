module DASHI.Physics.YangMills.YMClayCoherentResponseTailExact where

-- P.53 finite rational telescope on the same separated positive response.
-- No continuum or interacting exponential rate claimed; kernel not run.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as QP
import Data.Rational.Tactic.RingSolver as Ring
open import Relation.Binary.PropositionalEquality using (cong; subst; sym; trans)
import DASHI.Physics.YangMills.BalabanYM4CubicCouplingDriftTelescopeExact as C

diff : (Nat → ℚ) → Nat → ℚ
diff k n = k n - k (suc n)

-- Index n denotes n+1 separated placements, including placement zero.
count : Nat → ℚ
count zero = 1ℚ
count (suc n) = count n + 1ℚ

countNN : ∀ n → 0ℚ ≤ count n
countNN zero = QP.nonNegative⁻¹ 1ℚ
countNN (suc n) =
  subst (λ x → x ≤ count (suc n))
    (QP.+-identityˡ 0ℚ)
    (QP.+-mono-≤ (countNN n) (QP.nonNegative⁻¹ 1ℚ))

sumDiff : (Nat → ℚ) → Nat → ℚ
sumDiff k zero = diff k zero
sumDiff k (suc n) = sumDiff k n + diff k (suc n)

telescope : ∀ k n → sumDiff k n ≡ k zero - k (suc n)
telescope k zero = refl
telescope k (suc n) =
  trans (cong (λ x → x + diff k (suc n)) (telescope k n))
    (Ring.solve-∀ (k zero) (k (suc n)) (k (suc (suc n))))

lastBelowSum : ∀ k →
  (∀ j → diff k (suc j) ≤ diff k j) →
  ∀ n → count n * diff k n ≤ sumDiff k n
lastBelowSum k mono zero =
  C.transport-≤ (Ring.solve-∀ (diff k zero)) refl QP.≤-refl
lastBelowSum k mono (suc n) =
  let
    prior = lastBelowSum k mono n
    scaled = C.scaleˡ-nonNeg (countNN n) (mono n)
    added = QP.+-mono-≤ (QP.≤-trans scaled prior) QP.≤-refl
  in
  subst (λ x → x ≤ sumDiff k (suc n))
    (Ring.solve-∀ (count n) (diff k (suc n))) added

-- Nonnegative endpoint is all that is needed for this finite prefix bound.
prefixResponseBound : ∀ k →
  (∀ j → diff k (suc j) ≤ diff k j) →
  ∀ n → 0ℚ ≤ k (suc n) → count n * diff k n ≤ k zero
prefixResponseBound k mono n endNN =
  let
    belowTel = subst (λ x → count n * diff k n ≤ x)
      (telescope k n) (lastBelowSum k mono n)
    lower = k zero - k (suc n)
    endBound : lower ≤ k zero
    endBound = C.transport-≤
      (QP.+-identityʳ lower)
      (Ring.solve-∀ (k zero) (k (suc n)))
      (QP.+-mono-≤ QP.≤-refl endNN)
  in QP.≤-trans belowTel endBound


------------------------------------------------------------------------
-- P.408: denominator-cleared local free curvature reference.
-- Johl Brown / DASHI, ChatGPT-assisted; classical Maxwell differentiation
-- and Wick contraction. Reference obstruction, NOT an interacting bound.
------------------------------------------------------------------------

private
  twoQ fourQ eightQ : ℚ
  twoQ = 1ℚ + 1ℚ
  fourQ = twoQ + twoQ
  eightQ = fourQ + fourQ

  addNN : ∀ {x y : ℚ} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x + y
  addNN {x} {y} xNN yNN =
    subst (λ z → z ≤ x + y) (QP.+-identityˡ 0ℚ)
      (QP.+-mono-≤ xNN yNN)

  twoNN : 0ℚ ≤ twoQ
  twoNN = addNN (QP.nonNegative⁻¹ 1ℚ) (QP.nonNegative⁻¹ 1ℚ)

-- u=t²+|z|², v=(t+s)²+|z|², q=z₁²+z₂².
-- Curvature kernel without π⁻²: (u-2q)/u³.
curvatureNumerator : ℚ → ℚ → ℚ
curvatureNumerator u q = u - twoQ * q

curvatureCore : ℚ → ℚ → ℚ → ℚ
curvatureCore u v q =
  (u * v) * (u + v) - (twoQ * q) * ((u * u + u * v) + v * v)

curvatureClearedDifference : ℚ → ℚ → ℚ → ℚ
curvatureClearedDifference u v q =
  curvatureNumerator u q * ((v * v) * v) -
  curvatureNumerator v q * ((u * u) * u)

curvatureDifferenceFactor : ∀ u v q →
  curvatureClearedDifference u v q ≡ (v - u) * curvatureCore u v q
curvatureDifferenceFactor u v q = Ring.solve-∀ u v q

curvatureCoreMargin : ℚ → ℚ → ℚ → ℚ
curvatureCoreMargin u v q =
  fourQ * curvatureCore u v q - (u * v) * (u + v)

curvatureCoreMarginFactor : ∀ u v q →
  curvatureCoreMargin u v q ≡
    (twoQ * (u - fourQ * q)) * ((u * u + u * v) + v * v) +
    (u * (v - u)) * (v + twoQ * u)
curvatureCoreMarginFactor u v q = Ring.solve-∀ u v q

curvatureCoreMarginNN : ∀ u v q →
  0ℚ ≤ u → 0ℚ ≤ v → 0ℚ ≤ u - fourQ * q → 0ℚ ≤ v - u →
  0ℚ ≤ curvatureCoreMargin u v q
curvatureCoreMarginNN u v q uNN vNN smallQ stepNN =
  subst (λ x → 0ℚ ≤ x) (sym (curvatureCoreMarginFactor u v q))
    (addNN
      (C.mul-nonNeg (C.mul-nonNeg twoNN smallQ)
        (addNN (addNN (C.mul-nonNeg uNN uNN) (C.mul-nonNeg uNN vNN))
          (C.mul-nonNeg vNN vNN)))
      (C.mul-nonNeg (C.mul-nonNeg uNN stepNN)
        (addNN vNN (C.mul-nonNeg twoNN uNN))))

curvatureCoreLower : ∀ u v q →
  0ℚ ≤ u → 0ℚ ≤ v → 0ℚ ≤ u - fourQ * q → 0ℚ ≤ v - u →
  (u * v) * (u + v) ≤ fourQ * curvatureCore u v q
curvatureCoreLower u v q uNN vNN smallQ stepNN =
  C.transport-≤
    (QP.+-identityʳ ((u * v) * (u + v)))
    (Ring.solve-∀ u v q)
    (QP.+-mono-≤ QP.≤-refl
      (curvatureCoreMarginNN u v q uNN vNN smallQ stepNN))

curvatureDifferenceLowerCleared : ∀ u v q →
  0ℚ ≤ u → 0ℚ ≤ v → 0ℚ ≤ u - fourQ * q → 0ℚ ≤ v - u →
  (v - u) * ((u * v) * (u + v)) ≤
    fourQ * curvatureClearedDifference u v q
curvatureDifferenceLowerCleared u v q uNN vNN smallQ stepNN =
  C.transport-≤ refl (Ring.solve-∀ u v q)
    (C.scaleˡ-nonNeg stepNN
      (curvatureCoreLower u v q uNN vNN smallQ stepNN))

curvatureDerivativeMargin : ℚ → ℚ → ℚ
curvatureDerivativeMargin u q =
  (eightQ * (u - twoQ * q)) * (u - (twoQ + 1ℚ) * q) - u * u

curvatureDerivativeMarginFactor : ∀ u q →
  curvatureDerivativeMargin u q ≡
    (u - fourQ * q) *
      (((fourQ + twoQ) + 1ℚ) * (u - fourQ * q) +
       (eightQ + eightQ) * q)
curvatureDerivativeMarginFactor u q = Ring.solve-∀ u q

curvatureDerivativeMarginNN : ∀ u q →
  0ℚ ≤ q → 0ℚ ≤ u - fourQ * q →
  0ℚ ≤ curvatureDerivativeMargin u q
curvatureDerivativeMarginNN u q qNN smallQ =
  let
    fourNN = addNN twoNN twoNN
    eightNN = addNN fourNN fourNN
    sevenNN = addNN (addNN fourNN twoNN) (QP.nonNegative⁻¹ 1ℚ)
    sixteenNN = addNN eightNN eightNN
  in
  subst (λ x → 0ℚ ≤ x) (sym (curvatureDerivativeMarginFactor u q))
    (C.mul-nonNeg smallQ
      (addNN (C.mul-nonNeg sevenNN smallQ)
        (C.mul-nonNeg sixteenNN qNN)))


------------------------------------------------------------------------
-- P.408 transverse Hopf common-phase edge amplitude.
-- Relative rotation r = conjugate(q_i) *q q_(i+1).
-- The common phase edge is left multiplication by (1+r).
-- Existing rational Hopf carrier; no continuum contraction claimed.
------------------------------------------------------------------------

import DASHI.Physics.YangMills.BalabanP33RationalQuaternionWilsonSecondVariationExact as Quat
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as CD
import DASHI.Mathematics.Topology.QuaternionHopfRadiusExact as Hopf

pairPhaseAmplitudeSq : Hopf.QuaternionCarrier → ℚ
pairPhaseAmplitudeSq (Quat.quat a b c d) =
  CD.quaternionNormSq (Quat.quat (1ℚ + a) b c d)

pairPhaseMismatchSq : Hopf.QuaternionCarrier → ℚ
pairPhaseMismatchSq (Quat.quat a b c d) =
  CD.quaternionNormSq (Quat.quat (a - 1ℚ) b c d)

pairPhaseAmplitudeMismatch : ∀ r →
  pairPhaseAmplitudeSq r + pairPhaseMismatchSq r
  ≡ twoQ * (1ℚ + CD.quaternionNormSq r)
pairPhaseAmplitudeMismatch (Quat.quat a b c d) =
  Ring.solve-∀ a b c d

unitPairPhaseAmplitudeMismatch : ∀ r →
  CD.quaternionNormSq r ≡ 1ℚ →
  pairPhaseAmplitudeSq r + pairPhaseMismatchSq r ≡ fourQ
unitPairPhaseAmplitudeMismatch r unit =
  trans (pairPhaseAmplitudeMismatch r)
    (trans (cong (λ x → twoQ * (1ℚ + x)) unit)
      (Ring.solve-∀))


------------------------------------------------------------------------
-- P.408: finite positive-transfer eigenvalue enclosure, denominators
-- cleared. L,LN are the largest eigenvalues; x,xN are matched ordered
-- eigenvalues. The operator comparison is mathematical source in the
-- cylinder note; these rational lemmas do not establish its hypotheses.
------------------------------------------------------------------------

transferRatioLowerCleared : ∀ eps l ln x xn →
  0ℚ ≤ xn → 0ℚ ≤ ln →
  (1ℚ - eps) * l ≤ ln → xn ≤ x →
  ((1ℚ - eps) * xn) * l ≤ x * ln
transferRatioLowerCleared eps l ln x xn xnNN lnNN lower mono =
  QP.≤-trans
    (C.transport-≤ (Ring.solve-∀ eps l xn) refl
      (C.scaleˡ-nonNeg xnNN lower))
    (C.scaleʳ-nonNeg lnNN mono)

transferRatioUpperCleared : ∀ eps l ln x xn →
  0ℚ ≤ xn → 0ℚ ≤ ln → ln ≤ l →
  x ≤ xn + eps * l →
  x * ln ≤ xn * l + (eps * l) * ln
transferRatioUpperCleared eps l ln x xn xnNN lnNN mono step =
  QP.≤-trans
    (C.transport-≤ refl (Ring.solve-∀ xn eps l ln)
      (C.scaleʳ-nonNeg lnNN step))
    (QP.+-mono-≤ (C.scaleˡ-nonNeg xnNN mono) QP.≤-refl)


------------------------------------------------------------------------
-- P.408: dyadic crossing failure-budget coefficient <= 50.
-- With x=8q and t=2x, this is the positive Bernstein expansion of
-- 32 (50-C(x)) (1-x)^3 (1+x)^2, where C is the analytical path budget.
-- Rational certificate only; the original Wilson moment and planar
-- gluing hypotheses are proved/recorded in the existing cylinder note.
------------------------------------------------------------------------

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (_/_)

private
  activationNat : Nat → ℚ
  activationNat n = + n / 1

  activationPow : ℚ → Nat → ℚ
  activationPow x zero = 1ℚ
  activationPow x (suc n) = x * activationPow x n

  activationPowNN : ∀ n {x} → 0ℚ ≤ x → 0ℚ ≤ activationPow x n
  activationPowNN zero xNN = QP.nonNegative⁻¹ 1ℚ
  activationPowNN (suc n) xNN =
    C.mul-nonNeg xNN (activationPowNN n xNN)

  activationTerm : Nat → ℚ → ℚ → Nat → Nat → ℚ
  activationTerm c t d i j =
    activationNat c * (activationPow t i * activationPow d j)

activationBudgetScaledMargin : ℚ → ℚ
activationBudgetScaledMargin t =
  activationNat 832 - activationNat 464 * t
    - activationNat 600 * activationPow t 2
    + activationNat 204 * activationPow t 3
    + activationNat 62 * activationPow t 4
    - activationNat 26 * activationPow t 5

activationBudgetBernstein : ℚ → ℚ
activationBudgetBernstein t =
  activationTerm 832 t (1ℚ - t) 0 5
  + activationTerm 3696 t (1ℚ - t) 1 4
  + activationTerm 5864 t (1ℚ - t) 2 3
  + activationTerm 3940 t (1ℚ - t) 3 2
  + activationTerm 974 t (1ℚ - t) 4 1
  + activationTerm 8 t (1ℚ - t) 5 0

activationBudgetFactor : ∀ t →
  activationBudgetScaledMargin t ≡ activationBudgetBernstein t
activationBudgetFactor t = Ring.solve-∀ t

activationBudgetNN : ∀ t →
  0ℚ ≤ t → 0ℚ ≤ 1ℚ - t → 0ℚ ≤ activationBudgetScaledMargin t
activationBudgetNN t tNN dNN =
  subst (λ x → 0ℚ ≤ x) (sym (activationBudgetFactor t))
    (addNN
      (addNN
        (addNN
          (addNN
            (addNN (term 832 0 5 (QP.nonNegative⁻¹ (activationNat 832)))
                   (term 3696 1 4 (QP.nonNegative⁻¹ (activationNat 3696))))
            (term 5864 2 3 (QP.nonNegative⁻¹ (activationNat 5864))))
          (term 3940 3 2 (QP.nonNegative⁻¹ (activationNat 3940))))
        (term 974 4 1 (QP.nonNegative⁻¹ (activationNat 974))))
      (term 8 5 0 (QP.nonNegative⁻¹ (activationNat 8))))
  where
    term : ∀ c i j → 0ℚ ≤ activationNat c →
      0ℚ ≤ activationTerm c t (1ℚ - t) i j
    term c i j cNN =
      C.mul-nonNeg cNN
        (C.mul-nonNeg (activationPowNN i tNN) (activationPowNN j dNN))


------------------------------------------------------------------------
-- P.408: fixing the identity temporal holonomy adds gauge-charged
-- trace weights to BOTH numerator and denominator. Exact cleared
-- comparison; no assumption on the sign of the normalized difference.
------------------------------------------------------------------------

holonomyChargeRatioDifference : ∀ d0 dc z0 zc →
  (d0 + dc) * z0 - d0 * (z0 + zc) ≡ dc * z0 - d0 * zc
holonomyChargeRatioDifference d0 dc z0 zc = Ring.solve-∀ d0 dc z0 zc


------------------------------------------------------------------------
-- P.408: actual transverse sheet weak-coupling response.
-- A temporal mode of the Dirichlet precision obeys (1-r)^2 = lam*r.
-- A nonzero slow mode of the signed gradient covariance cannot be
-- erased by faster nonnegative magnitude contributions on that sheet.
-- Rational transport only; no assertion of a continuum physical gap.
------------------------------------------------------------------------

sheetRootDefectSqBound : ∀ lam r →
  0ℚ ≤ lam → r ≤ 1ℚ →
  (1ℚ - r) * (1ℚ - r) ≡ lam * r →
  (1ℚ - r) * (1ℚ - r) ≤ lam
sheetRootDefectSqBound lam r lamNN rOne root =
  C.transport-≤ (sym root) (QP.*-identityʳ lam)
    (C.scaleˡ-nonNeg lamNN rOne)

sheetSlowModeSurvives : ∀ a b c r →
  0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ c →
  r ≤ 1ℚ → c ≤ b →
  (1ℚ - r * r) * (a * a) ≤
    (a + b) * (a + b) - (r * a + c) * (r * a + c)
sheetSlowModeSurvives a b c r aNN bNN cNN rOne cb =
  let
    rcBelow : r * c ≤ b
    rcBelow = QP.≤-trans
      (C.transport-≤ refl (Ring.solve-∀ c)
        (C.scaleʳ-nonNeg cNN rOne)) cb

    squares : c * c ≤ b * b
    squares = QP.≤-trans (C.scaleˡ-nonNeg cNN cb)
      (C.scaleʳ-nonNeg bNN cb)

    mixed : (twoQ * a) * (r * c) ≤ (twoQ * a) * b
    mixed = C.scaleˡ-nonNeg (C.mul-nonNeg twoNN aNN) rcBelow

    summed : ((a * a) + (twoQ * a) * (r * c)) + c * c
           ≤ ((a * a) + (twoQ * a) * b) + b * b
    summed = QP.+-mono-≤ (QP.+-mono-≤ QP.≤-refl mixed) squares

    shift = 0ℚ - (r * a + c) * (r * a + c)

    shifted :
      (((a * a) + (twoQ * a) * (r * c)) + c * c) + shift
      ≤ (((a * a) + (twoQ * a) * b) + b * b) + shift
    shifted = QP.+-mono-≤ summed QP.≤-refl
  in C.transport-≤ (Ring.solve-∀ a c r) (Ring.solve-∀ a b c r) shifted


------------------------------------------------------------------------
-- P.408 BA24–26: complete temporal slice RG, dimensionless midpoint
-- kinetic geometry. The conditional integral and action-moment transfer
-- are analytical source, not consequences of rational identities alone.
-- Johl Brown / DASHI, ChatGPT-assisted. No isotropic gap or kernel receipt.
------------------------------------------------------------------------

midpointKinetic : ℚ → ℚ
midpointKinetic r = twoQ * (1ℚ - r)

midpointPairDeficit : ℚ → ℚ → ℚ
midpointPairDeficit r b = twoQ * (1ℚ - r * b)

midpointChordCost : ℚ → ℚ
midpointChordCost r = 1ℚ - r * r

midpointPairMinusKinetic : ∀ r b →
  midpointPairDeficit r b - midpointKinetic r
  ≡ (twoQ * r) * (1ℚ - b)
midpointPairMinusKinetic r b = Ring.solve-∀ r b

midpointPairMinusAlignmentLoss : ∀ r b →
  midpointPairDeficit r b - (1ℚ - b)
  ≡ r * (1ℚ - b) + (1ℚ - r) * (1ℚ + b)
midpointPairMinusAlignmentLoss r b = Ring.solve-∀ r b

midpointKineticMinusChord : ∀ r →
  midpointKinetic r - midpointChordCost r ≡ (1ℚ - r) * (1ℚ - r)
midpointKineticMinusChord r = Ring.solve-∀ r

midpointPairMinusKineticNN : ∀ r b →
  0ℚ ≤ r → 0ℚ ≤ 1ℚ - b →
  0ℚ ≤ midpointPairDeficit r b - midpointKinetic r
midpointPairMinusKineticNN r b rNN bNN =
  subst (λ x → 0ℚ ≤ x) (sym (midpointPairMinusKinetic r b))
    (C.mul-nonNeg (C.mul-nonNeg twoNN rNN) bNN)

midpointPairMinusAlignmentLossNN : ∀ r b →
  0ℚ ≤ r → 0ℚ ≤ 1ℚ - r → 0ℚ ≤ 1ℚ - b → 0ℚ ≤ 1ℚ + b →
  0ℚ ≤ midpointPairDeficit r b - (1ℚ - b)
midpointPairMinusAlignmentLossNN r b rNN rCap bCap bFloor =
  subst (λ x → 0ℚ ≤ x) (sym (midpointPairMinusAlignmentLoss r b))
    (addNN (C.mul-nonNeg rNN bCap) (C.mul-nonNeg rCap bFloor))


------------------------------------------------------------------------
-- BA27–29: the exterior Gram area is preserved along a relative
-- boundary-source interpolation B + t v. This is the denominator-free
-- geometry behind the transverse one-link curvature estimate; it is not
-- the analytical SU(2) conditional variance estimate or an L5 proof.
------------------------------------------------------------------------

relativeSourceGramArea : ∀ b d v t →
  (b + (twoQ * t) * d + (t * t) * v) * v -
    (d + t * v) * (d + t * v)
  ≡ b * v - d * d
relativeSourceGramArea b d v t = Ring.solve-∀ b d v t


------------------------------------------------------------------------
-- BA33–35: scalar square identity underlying the joint spatial-relative
-- and odd-slice coercivity estimate. The compact filling, chart Hessian,
-- and covariance localization remain ordinary analytic source results.
------------------------------------------------------------------------

jointRelativeTemporalSquare : ∀ w u →
  twoQ * ((w - u) * (w - u)) + twoQ * (u * u) - w * w
  ≡ (w - twoQ * u) * (w - twoQ * u)
jointRelativeTemporalSquare w u = Ring.solve-∀ w u
