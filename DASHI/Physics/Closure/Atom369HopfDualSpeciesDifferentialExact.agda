module DASHI.Physics.Closure.Atom369HopfDualSpeciesDifferentialExact where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.String using (String)

record ClockSpecies : Set where
  field
    name : String
    transitionHz : String
    phiM : String
    phaseResponse : String
    nuisanceResponse : String

cs133 : ClockSpecies
cs133 = record
  { name = "Cs-133 microwave"
  ; transitionHz = "9192631770"
  ; phiM = "c/(2*pi*9192631770)"
  ; phaseResponse = "R_phase/omega_Cs"
  ; nuisanceResponse = "Zeeman + Stark + cavity pulling"
  }

comparisonClock : ClockSpecies
comparisonClock = record
  { name = "second species: Rb-87 or optical clock"
  ; transitionHz = "UNSUPPLIED"
  ; phiM = "c/(2*pi*nu_B)"
  ; phaseResponse = "R_phase/omega_B"
  ; nuisanceResponse = "species-specific Zeeman + Stark + cavity pulling"
  }

record DifferentialObservable : Set where
  field
    commonModeCancellation : String
    differentialFractionalShift : String
    MaxwellNullControls : String
    matchedPathCondition : String
    speciesCalibration : Bool
    promotion : Bool

dualSpeciesObservable : DifferentialObservable
dualSpeciesObservable = record
  { commonModeCancellation = "y_A-y_B = (R_phase/omega_A - R_phase/omega_B) + (nuis_A-nuis_B)"
  ; differentialFractionalShift = "delta_y = delta_nu_A/nu_A - delta_nu_B/nu_B"
  ; MaxwellNullControls = "E_ext = 0 and B_ext = 0 at receiver, with sham and reversal"
  ; matchedPathCondition = "co-located clocks, common cavity, equal interrogation schedule"
  ; speciesCalibration = false
  ; promotion = false
  }

record DifferentialGate : Set where
  field
    commonModeLemma : String
    nuisanceRankLemma : String
    sourceCalibrationLemma : String
    signedReceipt : String

dualSpeciesGate : DifferentialGate
dualSpeciesGate = record
  { commonModeLemma = "remaining: prove matched-path common-mode cancellation"
  ; nuisanceRankLemma = "remaining: identify and regress Zeeman/Stark/cavity terms"
  ; sourceCalibrationLemma = "remaining: populate second clock primary SI receipt"
  ; signedReceipt = "UNINHABITED"
  }
