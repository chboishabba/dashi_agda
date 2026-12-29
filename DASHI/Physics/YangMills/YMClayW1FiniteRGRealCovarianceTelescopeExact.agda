module DASHI.Physics.YangMills.YMClayW1FiniteRGRealCovarianceTelescopeExact where

------------------------------------------------------------------------
-- SOURCE CALIBRATION / DASHI EXTENSION
--
-- Tadeusz Bałaban, "Averaging Operations for Lattice Gauge Theories",
-- Communications in Mathematical Physics 98 (1985), 17--51,
-- DOI: 10.1007/BF01211042.  Tadeusz Bałaban, "Renormalization Group
-- Approach to Lattice Gauge Field Theories. I", Communications in
-- Mathematical Physics 109 (1987), 249--301, DOI: 10.1007/BF01215223.
-- The finite conditional-expectation identity below is a DASHI reconstruction
-- of the measure-theoretic law of total covariance in the finite source
-- setting.  It proves no literal CMP98 Q and makes no Clay promotion claim.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)

open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ
  ; 0ℝ
  ; _+ℝ_
  ; _-ℝ_
  ; _*ℝ_
  ; -ℝ_
  ; _<ℝ_
  ; subEqAddNeg
  ; subMulDistributes
  )
import DASHI.Physics.Closure.NSPeriodicModeInverseNormScaling as Scaling
open import DASHI.Physics.YangMills.BalabanAxiomaticRealPolynomialSolver using
  ( module RealPolynomialSolver )
open RealPolynomialSolver using (solve; _:=_; _:+_; _:*_; :-_)

record FiniteRGRealCovarianceStep (Fine Coarse : Set) : Set₁ where
  field
    fineMoment : (Fine → ℝ) → ℝ
    coarseMoment : (Coarse → ℝ) → ℝ
    conditional : (Fine → ℝ) → Coarse → ℝ
    totalWeight : ℝ
    totalWeightPositive : 0ℝ <ℝ totalWeight
    fineMomentConditional :
      ∀ observable →
        fineMoment observable ≡ coarseMoment (conditional observable)
    coarseMomentSub :
      ∀ left right →
        coarseMoment (λ coarse → left coarse -ℝ right coarse)
          ≡ coarseMoment left -ℝ coarseMoment right

open FiniteRGRealCovarianceStep public

module _ (inverse : Scaling.OrderedRealInverseAuthority) where

  private
    qAddIdentity :
      ∀ (X A B C R : ℝ) →
        (X *ℝ R) +ℝ (-ℝ ((A *ℝ R) *ℝ (B *ℝ R)))
          ≡ ((C *ℝ R) +ℝ (-ℝ ((A *ℝ R) *ℝ (B *ℝ R))))
            +ℝ ((X *ℝ R) +ℝ (-ℝ (C *ℝ R)))
    qAddIdentity =
      solve 5
        (λ X A B C R →
          (X :* R) :+ (:- ((A :* R) :* (B :* R)))
            := ((C :* R) :+ (:- ((A :* R) :* (B :* R))))
              :+ ((X :* R) :+ (:- (C :* R))))
        refl

    qSubIdentity :
      ∀ (X A B C R : ℝ) →
        X *ℝ R -ℝ (A *ℝ R) *ℝ (B *ℝ R)
          ≡ (C *ℝ R -ℝ (A *ℝ R) *ℝ (B *ℝ R))
            +ℝ (X *ℝ R -ℝ C *ℝ R)
    qSubIdentity X A B C R =
      trans
        (subEqAddNeg (X *ℝ R) ((A *ℝ R) *ℝ (B *ℝ R)))
        (trans
          (qAddIdentity X A B C R)
          (sym
            (cong₂ _+ℝ_
              (subEqAddNeg (C *ℝ R) ((A *ℝ R) *ℝ (B *ℝ R)))
              (subEqAddNeg (X *ℝ R) (C *ℝ R)))))

  module _ {Fine Coarse : Set}
      (step : FiniteRGRealCovarianceStep Fine Coarse) where

    q : ℝ → ℝ
    q value =
      value *ℝ Scaling.reciprocal inverse (totalWeight step)

    normalizedSub :
      ∀ a b →
        q (a -ℝ b) ≡ q a -ℝ q b
    normalizedSub a b =
      subMulDistributes a b (Scaling.reciprocal inverse (totalWeight step))

    fineExpectation : (Fine → ℝ) → ℝ
    fineExpectation observable =
      q (fineMoment step observable)

    coarseExpectation : (Coarse → ℝ) → ℝ
    coarseExpectation observable =
      q (coarseMoment step observable)

    fineCovariance : (Fine → ℝ) → (Fine → ℝ) → ℝ
    fineCovariance left right =
      q (fineMoment step (λ fine → left fine *ℝ right fine))
        -ℝ fineExpectation left *ℝ fineExpectation right

    coarseCovariance : (Coarse → ℝ) → (Coarse → ℝ) → ℝ
    coarseCovariance left right =
      q (coarseMoment step (λ coarse → left coarse *ℝ right coarse))
        -ℝ coarseExpectation left *ℝ coarseExpectation right

    conditionalFibreResidual : (Fine → ℝ) → (Fine → ℝ) → ℝ
    conditionalFibreResidual left right =
      coarseExpectation
        (λ coarse →
          conditional step (λ fine → left fine *ℝ right fine) coarse
            -ℝ conditional step left coarse
              *ℝ conditional step right coarse)

    conditionalFibreResidualIsMomentDifference :
      ∀ left right →
        conditionalFibreResidual left right
          ≡ q (fineMoment step (λ fine → left fine *ℝ right fine))
            -ℝ q (coarseMoment step
              (λ coarse →
                conditional step left coarse
                  *ℝ conditional step right coarse))
    conditionalFibreResidualIsMomentDifference left right =
      trans
        (cong q
          (coarseMomentSub step
            (conditional step (λ fine → left fine *ℝ right fine))
            (λ coarse →
              conditional step left coarse
                *ℝ conditional step right coarse)))
        (trans
          (normalizedSub
            (coarseMoment step
              (conditional step (λ fine → left fine *ℝ right fine)))
            (coarseMoment step
              (λ coarse →
                conditional step left coarse
                  *ℝ conditional step right coarse)))
          (cong
            (λ value →
              q value
                -ℝ q (coarseMoment step
                  (λ coarse →
                    conditional step left coarse
                      *ℝ conditional step right coarse)))
            (sym
              (fineMomentConditional step
                (λ fine → left fine *ℝ right fine)))))

    covarianceDecomposition :
      ∀ left right →
        fineCovariance left right
          ≡ coarseCovariance (conditional step left) (conditional step right)
            +ℝ conditionalFibreResidual left right
    covarianceDecomposition left right =
      trans
        (trans
          (cong
            (λ value →
              q (fineMoment step (λ fine → left fine *ℝ right fine))
                -ℝ q value
                  *ℝ q (fineMoment step right))
            (fineMomentConditional step left))
          (cong
            (λ value →
              q (fineMoment step (λ fine → left fine *ℝ right fine))
                -ℝ q (coarseMoment step (conditional step left))
                  *ℝ q value)
            (fineMomentConditional step right)))
        (trans
          (qSubIdentity
            (fineMoment step (λ fine → left fine *ℝ right fine))
            (coarseMoment step (conditional step left))
            (coarseMoment step (conditional step right))
            (coarseMoment step
              (λ coarse →
                conditional step left coarse
                  *ℝ conditional step right coarse))
            (Scaling.reciprocal inverse (totalWeight step)))
          (sym
            (cong₂ _+ℝ_ refl
              (conditionalFibreResidualIsMomentDifference left right))))
