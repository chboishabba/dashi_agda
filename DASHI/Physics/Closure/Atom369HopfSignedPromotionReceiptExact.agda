module DASHI.Physics.Closure.Atom369HopfSignedPromotionReceiptExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; _∷_; [])

import DASHI.Physics.Closure.Atom369HopfExperimentalInstantiationExact as Experiment
import DASHI.Physics.Closure.Atom369HopfBackreactionTelemetryExact as Telemetry

------------------------------------------------------------------------
-- Final promotion gate.  The only constructor currently inhabited is the
-- fail-closed receipt; non-zero coupling cannot be promoted by labels.
------------------------------------------------------------------------

record SignedReceiptFields : Set where
  field
    protocolHash : String
    apparatusHash : String
    rawDataHash : String
    calibrationSignature : String
    uncertaintySignature : String
    nullControlSignature : String
    hopfDifferentialSignature : String
    witnessAuthority : String

open SignedReceiptFields public

record PromotionReceipt : Set where
  field
    experiment : Experiment.ExperimentInstantiationGate
    telemetry : Telemetry.TelemetryBalanceGate
    signedFields : SignedReceiptFields
    allSignaturesPresent : Bool
    allSignaturesPresentIsFalse : allSignaturesPresent ≡ false
    independentReproduction : Bool
    independentReproductionIsFalse : independentReproduction ≡ false
    promotesKappa : Bool
    promotesKappaIsFalse : promotesKappa ≡ false
    promotesRphase : Bool
    promotesRphaseIsFalse : promotesRphase ≡ false
    promotionStatus : String
    exactRemainingLemmas : List String

open PromotionReceipt public

canonicalPromotionReceipt : PromotionReceipt
canonicalPromotionReceipt =
  record
    { experiment = Experiment.canonicalExperimentInstantiationGate
    ; telemetry = Telemetry.canonicalTelemetryBalanceGate
    ; signedFields =
        record
          { protocolHash = "UNSUPPLIED"
          ; apparatusHash = "UNSUPPLIED"
          ; rawDataHash = "UNSUPPLIED"
          ; calibrationSignature = "UNSUPPLIED"
          ; uncertaintySignature = "UNSUPPLIED"
          ; nullControlSignature = "UNSUPPLIED"
          ; hopfDifferentialSignature = "UNSUPPLIED"
          ; witnessAuthority = "UNSUPPLIED"
          }
    ; allSignaturesPresent = false
    ; allSignaturesPresentIsFalse = refl
    ; independentReproduction = false
    ; independentReproductionIsFalse = refl
    ; promotesKappa = false
    ; promotesKappaIsFalse = refl
    ; promotesRphase = false
    ; promotesRphaseIsFalse = refl
    ; promotionStatus = "fail-closed: formal surfaces exist; no signed empirical receipt is attached"
    ; exactRemainingLemmas =
        "supply all signed hashes and authority witnesses"
        ∷ "repeat the null and Hopf-on/Hopf-off protocol independently"
        ∷ "promote only after momentum balance and uncertainty closure"
        ∷ []
    }
