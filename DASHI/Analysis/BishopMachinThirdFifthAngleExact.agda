module DASHI.Analysis.BishopMachinThirdFifthAngleExact where

-- Johl Brown / DASHI: actual selected third/fifth angle readbacks on
-- the original Machin carrier. Reuse original sine sign, half phase,
-- real cancellation, golden square-root and quadratic factorization.
-- Classical trigonometry and golden identity are not novelty claims.
-- Source-written, exact-head Agda acceptance outstanding.
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ; _/_)
import Data.Rational.Unnormalised as U
import Data.Rational.Unnormalised.Properties as QP
open import Data.Sum.Base using (inj₂)
open import Relation.Nullary.Decidable.Core using (toWitness)
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopMachinPrimitiveThirtyPhaseExact as Thirty
import DASHI.Analysis.BishopMachinTwoPointCayleyCompositionExact as Two
import DASHI.Analysis.BishopMachinHalfPhaseFromImaginaryProductExact as Half
import DASHI.Analysis.BishopMachinTwoPiPeriodFromImaginaryProductExact as Period
import DASHI.Analysis.BishopImaginaryProductPythagoreanReuseExact as Product
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Emb
import DASHI.Analysis.BishopNonzeroMultiplicationCancellationExact as Cancel
import DASHI.Foundations.BishopGoldenRatioCarrierExact as Phi
import DASHI.Foundations.BishopNatSquareRootNonnegativeExact as RootNN
import DASHI.Moonshine.GoldenRatioBishopQuadraticFactorisationBidiExact as Golden
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
open Thirty using (piB; angle; fractionAngle)
open R using (ℝ; _≃_; _+_; _-_; _*_; -_; 0ℝ; 1ℝ)

module Native (inputs : Round11.BishopCutset) where
  module Phase = Thirty.Native inputs
  module End = Phase.Endpoint
  open Phase using (phase; trigPair; phaseRead; phaseCong)

  pairCong : ∀ {x y} → x ≃ y → C._≈C_ (trigPair x) (trigPair y)
  pairCong {x} {y} p = C.≈C-trans (C.≈C-sym (phaseRead x))
    (C.≈C-trans (phaseCong p) (phaseRead y))

  pairAdd : ∀ x y → C._≈C_ (trigPair (x + y)) (C._*C_ (trigPair x) (trigPair y))
  pairAdd x y = C.≈C-trans (C.≈C-sym (phaseRead (x + y)))
    (C.≈C-trans (End.product x y) (C.mulCongruent (phaseRead x) (phaseRead y)))

  pairNeg : ∀ x → C._≈C_ (trigPair (- x)) (C.conjugate (trigPair x))
  pairNeg x = C.≈C-trans (C.≈C-sym (phaseRead (- x)))
    (C.≈C-trans (Two.nativeExpImagNegateIsConjugate inputs x)
      (C.conjugateCongruent (phaseRead x)))

  pairPeriod : ∀ x → C._≈C_ (trigPair (x + Period.twoMachinPi)) (trigPair x)
  pairPeriod x = C.complex-equivalent (End.originalCosinePeriod x) (End.originalSinePeriod x)

  pairComplement : ∀ x y → x ≃ (- y) + Period.twoMachinPi →
    C._≈C_ (trigPair x) (C.conjugate (trigPair y))
  pairComplement x y eq =
    C.≈C-trans (pairCong eq) (C.≈C-trans (pairPeriod (- y)) (pairNeg y))

  pair6 pair12 pair18 pair10 pair20 : C.BishopComplex
  pair6 = trigPair (angle 6)
  pair12 = trigPair (angle 12)
  pair18 = trigPair (angle 18)
  pair10 = trigPair (angle 10)
  pair20 = trigPair (angle 20)

  double6 : C._≈C_ pair12 (C._*C_ pair6 pair6)
  double6 = C.≈C-trans (pairCong (let open RP.ℝ-Solver in
    solve 1 (λ p → (Κ (+ 12 / 15) ⊗ p) ⊜ ((Κ (+ 6 / 15) ⊗ p) ⊕ (Κ (+ 6 / 15) ⊗ p))) RP.≃-refl piB))
    (pairAdd (angle 6) (angle 6))

  triple6 : C._≈C_ pair18 (C._*C_ pair6 pair12)
  triple6 = C.≈C-trans (pairCong (let open RP.ℝ-Solver in
    solve 1 (λ p → (Κ (+ 18 / 15) ⊗ p) ⊜ ((Κ (+ 6 / 15) ⊗ p) ⊕ (Κ (+ 12 / 15) ⊗ p))) RP.≃-refl piB))
    (pairAdd (angle 6) (angle 12))

  opposite12 : C._≈C_ pair18 (C.conjugate pair12)
  opposite12 = pairComplement (angle 18) (angle 12) (let open RP.ℝ-Solver in
    solve 1 (λ p → (Κ (+ 18 / 15) ⊗ p) ⊜ ((⊝ (Κ (+ 12 / 15) ⊗ p)) ⊕ (p ⊕ p))) RP.≃-refl piB)

  double10 : C._≈C_ pair20 (C._*C_ pair10 pair10)
  double10 = C.≈C-trans (pairCong (let open RP.ℝ-Solver in
    solve 1 (λ p → (Κ (+ 20 / 15) ⊗ p) ⊜ ((Κ (+ 10 / 15) ⊗ p) ⊕ (Κ (+ 10 / 15) ⊗ p))) RP.≃-refl piB))
    (pairAdd (angle 10) (angle 10))

  opposite10 : C._≈C_ pair20 (C.conjugate pair10)
  opposite10 = pairComplement (angle 20) (angle 10) (let open RP.ℝ-Solver in
    solve 1 (λ p → (Κ (+ 20 / 15) ⊗ p) ⊜ ((⊝ (Κ (+ 10 / 15) ⊗ p)) ⊕ (p ⊕ p))) RP.≃-refl piB)

  c s c3 s3 : ℝ
  c = C.re pair6
  s = C.im pair6
  c3 = C.re pair10
  s3 = C.im pair10

  sPositive : R._<_ 0ℝ s
  sPositive = Phase.interiorSinePositive (+ 6 / 15)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 6 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 6 / 15) 1ℚᵘ} _)

  s3Positive : R._<_ 0ℝ s3
  s3Positive = Phase.interiorSinePositive (+ 10 / 15)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 10 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 10 / 15) 1ℚᵘ} _)

  thirdProduct : ((c3 + c3) + 1ℝ) * s3 ≃ 0ℝ
  thirdProduct =
    let e = C.imEquivalent (C.≈C-trans (C.≈C-sym double10) opposite10)
        open RP.ℝ-Solver
    in RP.≃-trans
      (solve 2 (λ c s → ((c ⊕ c) ⊕ Κ 1ℚᵘ) ⊗ s ⊜ (c ⊗ s ⊕ s ⊗ c) ⊕ s) RP.≃-refl c3 s3)
      (RP.≃-trans (RP.+-cong e RP.≃-refl)
        (solve 1 (λ s → (⊝ s) ⊕ s ⊜ Κ 0ℚᵘ) RP.≃-refl s3))

  thirdCosine : c3 ≃ R._⋆ (U.- (+ 1 / 2))
  thirdCosine =
    let e = Cancel.nonzeroRightFactorCancellationToZero ((c3 + c3) + 1ℝ) s3 (inj₂ s3Positive) thirdProduct
        open RP.ℝ-Solver
    in RP.≃-trans
      (solve 1 (λ c → c ⊜ ((Κ (+ 1 / 2)) ⊗ ((c ⊕ c) ⊕ Κ 1ℚᵘ)) ⊖ Κ (+ 1 / 2)) RP.≃-refl c3)
      (RP.≃-trans (RP.+-cong (RP.*-cong RP.≃-refl e) RP.≃-refl)
        (solve 0 (((Κ (+ 1 / 2)) ⊗ Κ 0ℚᵘ) ⊖ Κ (+ 1 / 2) ⊜ Κ (U.- (+ 1 / 2))) RP.≃-refl))

  unit6 : c * c + s * s ≃ 1ℝ
  unit6 = Product.round11PythagoreanFromImaginaryProduct inputs End.product (angle 6)

  fifthProduct : ((R._⋆ (+ 4 / 1) * (c * c)) + (c + c) - 1ℝ) * s ≃ 0ℝ
  fifthProduct =
    let
      eq = C.imEquivalent (C.≈C-trans (C.≈C-sym triple6) opposite12)
      raw : (c * (c * s + s * c)) + (s * (c * c - s * s)) ≃ - (c * s + s * c)
      raw = RP.≃-trans
        (RP.≃-symm (RP.+-cong (RP.*-cong RP.≃-refl (C.imEquivalent double6))
          (RP.*-cong RP.≃-refl (C.reEquivalent double6))))
        (RP.≃-trans eq (RP.-‿cong (C.imEquivalent double6)))
      open RP.ℝ-Solver
    in RP.≃-trans
      (solve 2 (λ c s → ((Κ (+ 4 / 1) ⊗ (c ⊗ c)) ⊕ (c ⊕ c) ⊖ Κ 1ℚᵘ) ⊗ s
        ⊜ (((Κ (+ 4 / 1) ⊗ (c ⊗ c)) ⊕ (c ⊕ c)) ⊗ s) ⊖ s) RP.≃-refl c s)
      (RP.≃-trans
        (RP.+-cong RP.≃-refl
          (RP.-‿cong (RP.≃-trans (RP.≃-symm (RP.*-identityˡ s)) (RP.*-cong (RP.≃-symm unit6) RP.≃-refl))))
        (RP.≃-trans
          (solve 2 (λ c s →
            (((Κ (+ 4 / 1) ⊗ (c ⊗ c)) ⊕ (c ⊕ c)) ⊗ s) ⊖ (((c ⊗ c) ⊕ (s ⊗ s)) ⊗ s)
            ⊜ ((c ⊗ ((c ⊗ s) ⊕ (s ⊗ c))) ⊕ (s ⊗ ((c ⊗ c) ⊖ (s ⊗ s)))) ⊕ ((c ⊗ s) ⊕ (s ⊗ c))) RP.≃-refl c s)
          (RP.≃-trans (RP.+-cong raw RP.≃-refl)
            (solve 2 (λ c s → (⊝ ((c ⊗ s) ⊕ (s ⊗ c))) ⊕ ((c ⊗ s) ⊕ (s ⊗ c)) ⊜ Κ 0ℚᵘ) RP.≃-refl c s))))

  fifthQuadratic : (R._⋆ (+ 4 / 1) * (c * c)) + (c + c) - 1ℝ ≃ 0ℝ
  fifthQuadratic = Cancel.nonzeroRightFactorCancellationToZero _ s (inj₂ sPositive) fifthProduct

  halfAngle : ℝ
  halfAngle = fractionAngle (+ 1 / 2)

  halfSame : halfAngle ≃ Half.machinHalfPhase
  halfSame = RP.≃-trans (RP.*-cong RP.≃-refl (RP.≃-symm Half.doubleMachinHalfIsOriginalPi))
    (let open RP.ℝ-Solver in solve 1 (λ h → (Κ (+ 1 / 2) ⊗ (h ⊕ h)) ⊜ h) RP.≃-refl Half.machinHalfPhase)

  halfPair : C._≈C_ (trigPair halfAngle) C.imaginaryUnit
  halfPair = C.≈C-trans (C.≈C-sym (phaseRead halfAngle))
    (C.≈C-trans (phaseCong halfSame)
      (C.≈C-trans End.halfPhase Emb.originalMachinRationalCayleyIsBishopImaginaryUnit))

  complementTenth : C._≈C_ (trigPair (fractionAngle (+ 1 / 10))) (C._*C_ C.imaginaryUnit (C.conjugate pair6))
  complementTenth = C.≈C-trans (pairCong (let open RP.ℝ-Solver in
    solve 1 (λ p → (Κ (+ 1 / 10) ⊗ p) ⊜ ((Κ (+ 1 / 2) ⊗ p) ⊕ (⊝ (Κ (+ 6 / 15) ⊗ p)))) RP.≃-refl piB))
    (C.≈C-trans (pairAdd halfAngle (- angle 6)) (C.mulCongruent halfPair (pairNeg (angle 6))))

  cPositive : R._<_ 0ℝ c
  cPositive =
    RP.<-respʳ-≃
      (RP.≃-trans (C.imEquivalent complementTenth)
        (let open RP.ℝ-Solver in
          solve 2 (λ c s → (Κ 0ℚᵘ ⊗ (⊝ s)) ⊕ (Κ 1ℚᵘ ⊗ c) ⊜ c) RP.≃-refl c s))
      (Phase.interiorSinePositive (+ 1 / 10)
        (toWitness {a? = QP._<?_ 0ℚᵘ (+ 1 / 10)} _)
        (toWitness {a? = QP._<?_ (+ 1 / 10) 1ℚᵘ} _))

  inflation : ℝ
  inflation = 1ℝ + (c + c)

  inflationPolynomial : (inflation * inflation - inflation) - 1ℝ ≃ 0ℝ
  inflationPolynomial = RP.≃-trans (let open RP.ℝ-Solver in
    solve 1 (λ c → (((Κ 1ℚᵘ ⊕ (c ⊕ c)) ⊗ (Κ 1ℚᵘ ⊕ (c ⊕ c))) ⊖ (Κ 1ℚᵘ ⊕ (c ⊕ c))) ⊖ Κ 1ℚᵘ
      ⊜ (Κ (+ 4 / 1) ⊗ (c ⊗ c)) ⊕ (c ⊕ c) ⊖ Κ 1ℚᵘ) RP.≃-refl c) fifthQuadratic

  inflationAboveOne : R._<_ 1ℝ inflation
  inflationAboveOne = RP.<-respˡ-≃ (RP.+-identityʳ 1ℝ)
    (RP.+-monoʳ-< 1ℝ (RP.<-respˡ-≃ (RP.+-identityʳ 0ℝ) (RP.+-mono-< cPositive cPositive)))

  psiBelowHalf : R._≤_ Golden.bishopPsi Phi.half
  psiBelowHalf =
    let
      rootNN = RP.nonNegx⇒0≤x (RootNN.canonicalFloorSquareRootNonnegative 5)
      negRoot = RP.≤-respʳ-≃ (RP.≃-symm RP.0≃-0) (RP.neg-mono-≤ rootNN)
      raw = RP.*-monoˡ-≤-nonNeg (RP.+-monoʳ-≤ Phi.one negRoot)
        (RP.0≤x⇒nonNegx (RP.<⇒≤
          (RP.p<q⇒p⋆<q⋆ 0ℚᵘ (+ 1 / 2) (toWitness {a? = QP._<?_ 0ℚᵘ (+ 1 / 2)} _))))
    in RP.≤-respʳ-≃ (let open RP.ℝ-Solver in
      solve 0 ((Κ (+ 1 / 2) ⊗ (Κ 1ℚᵘ ⊕ Κ 0ℚᵘ)) ⊜ Κ (+ 1 / 2)) RP.≃-refl) raw

  psiBelowInflation : R._<_ Golden.bishopPsi inflation
  psiBelowInflation = RP.≤-<-trans psiBelowHalf
    (RP.<-trans (RP.p<q⇒p⋆<q⋆ (+ 1 / 2) 1ℚᵘ (toWitness {a? = QP._<?_ (+ 1 / 2) 1ℚᵘ} _))
      inflationAboveOne)

  inflationIsPhi : inflation ≃ Phi.bishopPhi
  inflationIsPhi =
    let
      factorZero = RP.≃-trans (Golden.bishopPhiPsiFactorisation inflation) inflationPolynomial
      diffZero = Cancel.nonzeroRightFactorCancellationToZero (inflation - Phi.bishopPhi)
        (inflation - Golden.bishopPsi)
        (inj₂ (RP.x<y⇒0<y-x Golden.bishopPsi inflation psiBelowInflation)) factorZero
      open RP.ℝ-Solver
    in RP.≃-trans (solve 2 (λ x p → x ⊜ (x ⊖ p) ⊕ p) RP.≃-refl inflation Phi.bishopPhi)
      (RP.≃-trans (RP.+-cong diffZero RP.≃-refl) (RP.+-identityˡ Phi.bishopPhi))

  internalInflation : ℝ
  internalInflation = 1ℝ + (C.re pair12 + C.re pair12)

  internalComplement : internalInflation ≃ 1ℝ - inflation
  internalComplement =
    RP.≃-trans (RP.+-cong RP.≃-refl (RP.+-cong (C.reEquivalent double6) (C.reEquivalent double6)))
      (let
        e : (c * c - s * s) + (c * c - s * s) ≃ - inflation
        e = RP.≃-trans
          (let open RP.ℝ-Solver in
            solve 2 (λ c s → ((c ⊗ c) ⊖ (s ⊗ s)) ⊕ ((c ⊗ c) ⊖ (s ⊗ s))
              ⊜ ((Κ (+ 4 / 1) ⊗ (c ⊗ c)) ⊖ (Κ (+ 2 / 1) ⊗ ((c ⊗ c) ⊕ (s ⊗ s))))) RP.≃-refl c s)
          (RP.≃-trans (RP.+-cong RP.≃-refl (RP.-‿cong (RP.*-cong RP.≃-refl unit6)))
            (RP.≃-trans
              (let open RP.ℝ-Solver in
                solve 1 (λ c → (Κ (+ 4 / 1) ⊗ (c ⊗ c)) ⊖ Κ (+ 2 / 1)
                  ⊜ (((Κ (+ 4 / 1) ⊗ (c ⊗ c)) ⊕ (c ⊕ c)) ⊖ Κ 1ℚᵘ) ⊖ (Κ 1ℚᵘ ⊕ (c ⊕ c))) RP.≃-refl c)
              (RP.≃-trans (RP.+-cong fifthQuadratic RP.≃-refl) (RP.+-identityˡ (- inflation)))))
      in RP.+-cong RP.≃-refl e)

  internalIsConjugate : internalInflation ≃ 1ℝ - Phi.bishopPhi
  internalIsConjugate = RP.≃-trans internalComplement (RP.+-cong RP.≃-refl (RP.-‿cong inflationIsPhi))
