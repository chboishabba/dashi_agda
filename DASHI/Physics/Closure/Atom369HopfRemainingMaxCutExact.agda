module DASHI.Physics.Closure.Atom369HopfRemainingMaxCutExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; _∷_; [])

import DASHI.Physics.Closure.Atom369HopfBulkVariationExact as Bulk
import DASHI.Physics.Closure.Atom369HopfSpectralIntertwinerExact as Spectral
import DASHI.Physics.Closure.Atom369HopfExperimentalInstantiationExact as Experiment
import DASHI.Physics.Closure.Atom369HopfBackreactionTelemetryExact as Telemetry
import DASHI.Physics.Closure.Atom369HopfSignedPromotionReceiptExact as Receipt

------------------------------------------------------------------------
-- Aggregate max-cut for every item previously left in the roadmap.
------------------------------------------------------------------------

record RemainingMaxCut : Set where
  field
    bulk : Bulk.Phase9MaxCutDeliverable
    spectral : Spectral.Phase10MaxCutDeliverable
    experiment : Experiment.ExperimentInstantiationGate
    telemetry : Telemetry.TelemetryBalanceGate
    receipt : Receipt.PromotionReceipt
    sameObjectOwner : String
    symbolicSurfacesComplete : Bool
    symbolicSurfacesCompleteIsTrue : symbolicSurfacesComplete ≡ true
    physicalPromotion : Bool
    physicalPromotionIsFalse : physicalPromotion ≡ false
    exactRemainingRoute : List String

open RemainingMaxCut public

canonicalRemainingMaxCut : RemainingMaxCut
canonicalRemainingMaxCut =
  record
    { bulk = Bulk.canonicalPhase9MaxCutDeliverable
    ; spectral = Spectral.canonicalPhase10MaxCutDeliverable
    ; experiment = Experiment.canonicalExperimentInstantiationGate
    ; telemetry = Telemetry.canonicalTelemetryBalanceGate
    ; receipt = Receipt.canonicalPromotionReceipt
    ; sameObjectOwner = "Atom369HopfObject and its single coupled action"
    ; symbolicSurfacesComplete = true
    ; symbolicSurfacesCompleteIsTrue = refl
    ; physicalPromotion = false
    ; physicalPromotionIsFalse = refl
    ; exactRemainingRoute =
        "sourced matter authority receipt"
        ∷ "P_369 invariant-subspace construction and operator equality"
        ∷ "authoritative SI inputs and numerical execution"
        ∷ "receiver/field/boundary momentum telemetry"
        ∷ "signed independent promotion receipt"
        ∷ []
    }
