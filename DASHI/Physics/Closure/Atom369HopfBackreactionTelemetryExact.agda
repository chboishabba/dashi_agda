module DASHI.Physics.Closure.Atom369HopfBackreactionTelemetryExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; _∷_; [])

import DASHI.Physics.Closure.Atom369HopfFieldBackreactionExact as Backreaction

------------------------------------------------------------------------
-- Back-reaction telemetry receipt.  Receiver impulse is not accepted
-- without the compensating field/boundary momentum record.
------------------------------------------------------------------------

record MomentumTelemetry : Set where
  field
    receiverMomentumChange : String
    connectionMomentumFlux : String
    modulusMomentumFlux : String
    metricBoundaryFlux : String
    environmentalMomentumFlux : String
    totalMomentumBalance : String
    clockPhaseTrace : String
    nullControlTrace : String
    hopfOnTrace : String
    hopfOffTrace : String
    uncertaintyBudget : String
    rawDataDigest : String

open MomentumTelemetry public

record TelemetryBalanceGate : Set where
  field
    backreactionSurface : Backreaction.BackreactionConservationGate
    telemetry : MomentumTelemetry
    balanceEquation : String
    receiverAndFieldMeasured : Bool
    receiverAndFieldMeasuredIsFalse : receiverAndFieldMeasured ≡ false
    balanceClosed : Bool
    balanceClosedIsFalse : balanceClosed ≡ false
    exactRemainingLemmas : List String

open TelemetryBalanceGate public

canonicalTelemetryBalanceGate : TelemetryBalanceGate
canonicalTelemetryBalanceGate =
  record
    { backreactionSurface = Backreaction.canonicalBackreactionConservationGate
    ; telemetry =
        record
          { receiverMomentumChange = "UNSUPPLIED"
          ; connectionMomentumFlux = "UNSUPPLIED"
          ; modulusMomentumFlux = "UNSUPPLIED"
          ; metricBoundaryFlux = "UNSUPPLIED"
          ; environmentalMomentumFlux = "UNSUPPLIED"
          ; totalMomentumBalance = "Delta P_receiver + Delta P_field + Delta P_boundary"
          ; clockPhaseTrace = "UNSUPPLIED"
          ; nullControlTrace = "UNSUPPLIED"
          ; hopfOnTrace = "UNSUPPLIED"
          ; hopfOffTrace = "UNSUPPLIED"
          ; uncertaintyBudget = "UNSUPPLIED"
          ; rawDataDigest = "UNSUPPLIED"
          }
    ; balanceEquation = "Delta P_receiver + Delta P_connection + Delta P_Phi + Delta P_boundary = 0"
    ; receiverAndFieldMeasured = false
    ; receiverAndFieldMeasuredIsFalse = refl
    ; balanceClosed = false
    ; balanceClosedIsFalse = refl
    ; exactRemainingLemmas =
        "calibrate receiver force/impulse channel"
        ∷ "measure connection and boundary momentum flux"
        ∷ "close environmental leakage budget"
        ∷ "supply synchronized phase and null-control traces"
        ∷ []
    }
