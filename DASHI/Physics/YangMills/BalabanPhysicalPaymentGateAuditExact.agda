{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanPhysicalPaymentGateAuditExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Physics.YangMills.SameCarrierOriginalWilsonLocalizationExact as Localization

-- Fail-closed status of the literal physical payments. Existing compiler
-- adapters are not inhabitants of these source-specific fields.

record LiteralPhysicalPaymentStatus : Set where
  field
    pointwiseWilsonLocalization : Bool
    pointwiseWilsonLocalizationIsFalse :
      pointwiseWilsonLocalization ≡ false

    localizedShellChargePayment : Bool
    localizedShellChargePaymentIsFalse :
      localizedShellChargePayment ≡ false

    cmp116SameObjectResponse : Bool
    cmp116SameObjectResponseIsFalse :
      cmp116SameObjectResponse ≡ false

    cmp116EnvelopeCalibration : Bool
    cmp116EnvelopeCalibrationIsFalse :
      cmp116EnvelopeCalibration ≡ false

    physicalKPConvergence : Bool
    physicalKPConvergenceIsFalse :
      physicalKPConvergence ≡ false

    osReflectionPositivity : Bool
    osReflectionPositivityIsFalse :
      osReflectionPositivity ≡ false

    transferMatrixConstruction : Bool
    transferMatrixConstructionIsFalse :
      transferMatrixConstruction ≡ false

    continuumScaling : Bool
    continuumScalingIsFalse :
      continuumScaling ≡ false

    localizationSkeleton : Localization.SameCarrierOriginalWilsonLocalization
    exactSourceObligation : String
    promotion : Bool
    promotionIsFalse : promotion ≡ false

canonicalLiteralPhysicalPaymentStatus : LiteralPhysicalPaymentStatus
canonicalLiteralPhysicalPaymentStatus = record
  { pointwiseWilsonLocalization = false
  ; pointwiseWilsonLocalizationIsFalse = refl
  ; localizedShellChargePayment = false
  ; localizedShellChargePaymentIsFalse = refl
  ; cmp116SameObjectResponse = false
  ; cmp116SameObjectResponseIsFalse = refl
  ; cmp116EnvelopeCalibration = false
  ; cmp116EnvelopeCalibrationIsFalse = refl
  ; physicalKPConvergence = false
  ; physicalKPConvergenceIsFalse = refl
  ; osReflectionPositivity = false
  ; osReflectionPositivityIsFalse = refl
  ; transferMatrixConstruction = false
  ; transferMatrixConstructionIsFalse = refl
  ; continuumScaling = false
  ; continuumScalingIsFalse = refl
  ; localizationSkeleton = Localization.canonicalSameCarrierOriginalWilsonLocalization
  ; exactSourceObligation =
      "same original SU(N) Wilson Gibbs source; absolute localization; CMP116 source equality and envelope calibration"
  ; promotion = false
  ; promotionIsFalse = refl
  }
