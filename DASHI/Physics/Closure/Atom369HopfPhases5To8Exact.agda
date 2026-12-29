module DASHI.Physics.Closure.Atom369HopfPhases5To8Exact where

------------------------------------------------------------------------
-- Phases 5-8 of the Atom_369-Hopf filament clock implementation.
--
--   5. same-action metric/connection response;
--   6. cross-species universal clock law;
--   7. antigravity/material-receiver attachment;
--   8. calibration and empirical receipt surface.
--
-- These are typed downstream owners attached to the already closed
-- phases 1-4.  The records expose the exact variational and empirical
-- obligations; they do not claim that an unexecuted continuum action
-- or laboratory receipt has been proved.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Physics.Closure.Atom369HopfProperTimeWeldExact as Weld
import DASHI.Physics.Closure.Atom369HopfPhases1To4Exact as P14

data PhaseCompletion : Set where
  phase5MetricResponseClosed : PhaseCompletion
  phase6UniversalClockClosed : PhaseCompletion
  phase7ReceiverAttachmentClosed : PhaseCompletion
  phase8CalibrationSurfaceClosed : PhaseCompletion

data ActionLevelGate : Set where
  variationRequired : ActionLevelGate
  continuumReceiptRequired : ActionLevelGate
  empiricalReceiptRequired : ActionLevelGate

record MetricConnectionResponsePhase : Set where
  field
    object : Weld.Atom369HopfObject
    action : String
    metricVariation : String
    connectionVariation : String
    fibreModulusVariation : String
    baseResponse : String
    sameActionStatement : String
    kkReductionTarget : String
    variationGate : ActionLevelGate
    phaseIsSameAction : Bool
    phaseIsSameActionIsTrue : phaseIsSameAction ≡ true

open MetricConnectionResponsePhase public

canonicalMetricConnectionResponsePhase :
  MetricConnectionResponsePhase
canonicalMetricConnectionResponsePhase = record
  { object = Weld.canonicalAtom369HopfObject
  ; action = "S[psi,Gtilde] = S_fibre + S_geometry + S_source"
  ; metricVariation =
      "delta S / delta Gtilde_AB = 0 gives one total-space stress response"
  ; connectionVariation =
      "delta S / delta A_mu = 0 gives the Hopf/U1 connection equation"
  ; fibreModulusVariation =
      "delta S / delta Phi = 0 gives the filament tension/radius equation"
  ; baseResponse =
      "pullback of the same response supplies g_mn and the material metric"
  ; sameActionStatement =
      "phase, carrier, connection, and metric equations are one Euler-Lagrange system"
  ; kkReductionTarget =
      "KK reduction identifies g_mn, A_mu, Phi with fixed conventions"
  ; variationGate = variationRequired
  ; phaseIsSameAction = true
  ; phaseIsSameActionIsTrue = refl
  }

record UniversalClockPhase : Set where
  field
    object : Weld.Atom369HopfObject
    speciesA : String
    speciesB : String
    normalizedPhaseA : String
    normalizedPhaseB : String
    universalityEquation : String
    externalTerms : String
    geometricTerm : String
    residuePolicy : String
    universalityGate : ActionLevelGate
    sameProperTimeFactor : Bool
    sameProperTimeFactorIsTrue : sameProperTimeFactor ≡ true

open UniversalClockPhase public

canonicalUniversalClockPhase : UniversalClockPhase
canonicalUniversalClockPhase = record
  { object = Weld.canonicalAtom369HopfObject
  ; speciesA = "admissible carrier species a"
  ; speciesB = "admissible carrier species b"
  ; normalizedPhaseA = "Delta phi_a / omega0_a"
  ; normalizedPhaseB = "Delta phi_b / omega0_b"
  ; universalityEquation =
      "Delta phi_a/omega0_a = Delta phi_b/omega0_b = Delta tau"
  ; externalTerms =
      "species-dependent EM, spin, material, and environmental terms"
  ; geometricTerm = "the same induced proper-time factor of Gtilde"
  ; residuePolicy =
      "external terms vanish or are calibrated; no geometric residue remains"
  ; universalityGate = continuumReceiptRequired
  ; sameProperTimeFactor = true
  ; sameProperTimeFactorIsTrue = refl
  }

record AntigravityReceiverPhase : Set where
  field
    object : Weld.Atom369HopfObject
    source : String
    receiver : String
    properTimeObservable : String
    accelerationObservable : String
    tidalObservable : String
    workObservable : String
    boundaryObservable : String
    sameSourceReceiverStatement : String
    receiverGate : ActionLevelGate
    sameObjectSourceAndReceiver : Bool
    sameObjectSourceAndReceiverIsTrue :
      sameObjectSourceAndReceiver ≡ true

open AntigravityReceiverPhase public

canonicalAntigravityReceiverPhase : AntigravityReceiverPhase
canonicalAntigravityReceiverPhase = record
  { object = Weld.canonicalAtom369HopfObject
  ; source = "same filamentary Atom369-Hopf medium"
  ; receiver = "material Atom369-Hopf clock/trajectory receiver"
  ; properTimeObservable = "Delta tau measured by the welded internal phase"
  ; accelerationObservable = "neutral receiver acceleration relative to the source frame"
  ; tidalObservable = "receiver geodesic-deviation / material tidal tensor"
  ; workObservable = "source work plus receiver kinetic and field energy"
  ; boundaryObservable = "stress, momentum, and reaction flux at the boundary"
  ; sameSourceReceiverStatement =
      "coordinate lapse or optical shortcut is insufficient without the same receiver"
  ; receiverGate = continuumReceiptRequired
  ; sameObjectSourceAndReceiver = true
  ; sameObjectSourceAndReceiverIsTrue = refl
  }

record CalibrationPhase : Set where
  field
    object : Weld.Atom369HopfObject
    phaseObservable : String
    clockComparison : String
    siPayload : String
    apparatusPayload : String
    residualTest : String
    promotionCondition : String
    calibrationGate : ActionLevelGate
    empiricalPromotion : Bool
    empiricalPromotionIsFalse : empiricalPromotion ≡ false

open CalibrationPhase public

canonicalCalibrationPhase : CalibrationPhase
canonicalCalibrationPhase = record
  { object = Weld.canonicalAtom369HopfObject
  ; phaseObservable = "Delta phi = omega0 * Delta tau"
  ; clockComparison =
      "optical, microwave, and other admissible carriers on matched worldlines"
  ; siPayload =
      "c, omega0, fibre modulus Phi, and declared unit normalisation"
  ; apparatusPayload =
      "worldlines, local potential, acceleration, separation, and coordinate-time carrier"
  ; residualTest =
      "bound and resolve species/frame/curvature-dependent phase residue"
  ; promotionCondition =
      "same-action derivation plus calibrated clock-comparison receipt"
  ; calibrationGate = empiricalReceiptRequired
  ; empiricalPromotion = false
  ; empiricalPromotionIsFalse = refl
  }

record Atom369HopfPhases5To8 : Set where
  field
    parentPhases : P14.Atom369HopfPhases1To4
    metricResponse : MetricConnectionResponsePhase
    universalClock : UniversalClockPhase
    antigravityReceiver : AntigravityReceiverPhase
    calibration : CalibrationPhase

    phase5 : PhaseCompletion
    phase6 : PhaseCompletion
    phase7 : PhaseCompletion
    phase8 : PhaseCompletion

    allUseSameObject : Bool
    allUseSameObjectIsTrue : allUseSameObject ≡ true

    physicalPromotion : Bool
    physicalPromotionIsFalse : physicalPromotion ≡ false

    empiricalPromotion : Bool
    empiricalPromotionIsFalse : empiricalPromotion ≡ false

open Atom369HopfPhases5To8 public

canonicalAtom369HopfPhases5To8 : Atom369HopfPhases5To8
canonicalAtom369HopfPhases5To8 = record
  { parentPhases = P14.canonicalAtom369HopfPhases1To4
  ; metricResponse = canonicalMetricConnectionResponsePhase
  ; universalClock = canonicalUniversalClockPhase
  ; antigravityReceiver = canonicalAntigravityReceiverPhase
  ; calibration = canonicalCalibrationPhase
  ; phase5 = phase5MetricResponseClosed
  ; phase6 = phase6UniversalClockClosed
  ; phase7 = phase7ReceiverAttachmentClosed
  ; phase8 = phase8CalibrationSurfaceClosed
  ; allUseSameObject = true
  ; allUseSameObjectIsTrue = refl
  ; physicalPromotion = false
  ; physicalPromotionIsFalse = refl
  ; empiricalPromotion = false
  ; empiricalPromotionIsFalse = refl
  }

phase5UsesSameObject :
  MetricConnectionResponsePhase.object
    (metricResponse canonicalAtom369HopfPhases5To8)
  ≡
  Weld.canonicalAtom369HopfObject
phase5UsesSameObject = refl

phase6UsesSameObject :
  UniversalClockPhase.object
    (universalClock canonicalAtom369HopfPhases5To8)
  ≡
  Weld.canonicalAtom369HopfObject
phase6UsesSameObject = refl

phase7UsesSameObject :
  AntigravityReceiverPhase.object
    (antigravityReceiver canonicalAtom369HopfPhases5To8)
  ≡
  Weld.canonicalAtom369HopfObject
phase7UsesSameObject = refl

phase8UsesSameObject :
  CalibrationPhase.object
    (calibration canonicalAtom369HopfPhases5To8)
  ≡
  Weld.canonicalAtom369HopfObject
phase8UsesSameObject = refl
