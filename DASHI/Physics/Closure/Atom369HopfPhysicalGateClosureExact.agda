{-# OPTIONS --safe #-}
module DASHI.Physics.Closure.Atom369HopfPhysicalGateClosureExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

-- Final external-gate ledger. A source URL or benchmark input is not a
-- measurement receipt; every field stays false until the required artifact is
-- supplied and independently checked.

record Atom369PhysicalGateClosure : Set where
  field
    actionDerivedHiggsParameters : Bool
    actionDerivedHiggsParametersIsFalse :
      actionDerivedHiggsParameters ≡ false

    authoritativeHEPDataPayloads : Bool
    authoritativeHEPDataPayloadsIsFalse :
      authoritativeHEPDataPayloads ≡ false

    nvApparatusData : Bool
    nvApparatusDataIsFalse : nvApparatusData ≡ false

    frcTransportStabilityBurnTelemetry : Bool
    frcTransportStabilityBurnTelemetryIsFalse :
      frcTransportStabilityBurnTelemetry ≡ false

    independentExperimentalReceipt : Bool
    independentExperimentalReceiptIsFalse :
      independentExperimentalReceipt ≡ false

    sourceManifest : String
    exactMissingArtifacts : String
    physicalPromotion : Bool
    physicalPromotionIsFalse : physicalPromotion ≡ false

canonicalAtom369PhysicalGateClosure : Atom369PhysicalGateClosure
canonicalAtom369PhysicalGateClosure = record
  { actionDerivedHiggsParameters = false
  ; actionDerivedHiggsParametersIsFalse = refl
  ; authoritativeHEPDataPayloads = false
  ; authoritativeHEPDataPayloadsIsFalse = refl
  ; nvApparatusData = false
  ; nvApparatusDataIsFalse = refl
  ; frcTransportStabilityBurnTelemetry = false
  ; frcTransportStabilityBurnTelemetryIsFalse = refl
  ; independentExperimentalReceipt = false
  ; independentExperimentalReceiptIsFalse = refl
  ; sourceManifest = "Docs/experimental/Atom369HopfPhysicalGateAudit20261227.md"
  ; exactMissingArtifacts =
      "action witness; raw hashed HEPData; NV raw telemetry; FRC raw shot telemetry; independent signed receipt"
  ; physicalPromotion = false
  ; physicalPromotionIsFalse = refl
  }
