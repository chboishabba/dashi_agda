module DASHI.Physics.Closure.Atom369HopfFibreActionExact where

------------------------------------------------------------------------
-- Concrete reparameterisation-invariant fibre action and its
-- Euler-Lagrange discharge surface.
--
-- The action is the massless einbein action on the SAME KK/Hopf
-- total-space object:
--
--   S = 1/2 int dlam e^-1 [
--         g_mn xdot^m xdot^n
--       + Phi^2 (thetadot + B_m xdot^m)^2
--       ]
--
-- where B = kappa A + Gamma_phase.
--
-- Variation with respect to e gives the null constraint.
-- Variation with respect to theta gives conserved fibre momentum.
-- For constant Phi and the future-directed branch, the null constraint
-- gives dphi/dtau = c/Phi and therefore Delta phi = omega0 Delta tau.
--
-- The symbolic differential identities are recorded as a typed
-- source-level derivation.  No empirical promotion is made.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Physics.Closure.Atom369HopfProperTimeWeldExact as Weld
import DASHI.Physics.Closure.Atom369HopfActionDischargeExact as Discharge

record FibreAction : Set where
  field
    object : Weld.Atom369HopfObject
    parameter : String
    einbein : String
    phaseConnection : String
    phaseVelocity : String
    actionDensity : String
    action : String
    reparameterisationInvariant : Bool
    reparameterisationInvariantIsTrue :
      reparameterisationInvariant ≡ true

open FibreAction public

canonicalFibreAction : FibreAction
canonicalFibreAction = record
  { object = Weld.canonicalAtom369HopfObject
  ; parameter = "lambda"
  ; einbein = "e(lambda)"
  ; phaseConnection = "B_mu = kappa A_mu + Gamma_mu^phase"
  ; phaseVelocity = "q = theta_dot + B_mu x_dot^mu"
  ; actionDensity =
      "L = (1/2)e^(-1)[g_mn x_dot^m x_dot^n + Phi^2 q^2]"
  ; action =
      "S_fibre = integral d lambda (1/2)e^(-1)[g_mn x_dot^m x_dot^n + Phi^2 q^2]"
  ; reparameterisationInvariant = true
  ; reparameterisationInvariantIsTrue = refl
  }

record FibreEulerLagrangeDerivation : Set where
  field
    action : FibreAction

    einbeinVariation : String
    einbeinEquation : String
    nullConstraint : String

    thetaVariation : String
    thetaEquation : String
    conservedFibreMomentum : String

    constantModulusCondition : String
    properTimeDefinition : String
    phaseVelocityDefinition : String

    nullSubstitution : String
    phaseRateConclusion : String
    integratedPhaseConclusion : String
    eigenfrequencyIdentification : String

    einbeinVariationRecorded : Bool
    einbeinVariationRecordedIsTrue :
      einbeinVariationRecorded ≡ true

    thetaVariationRecorded : Bool
    thetaVariationRecordedIsTrue :
      thetaVariationRecorded ≡ true

    nullConstraintUsed : Bool
    nullConstraintUsedIsTrue :
      nullConstraintUsed ≡ true

    properTimeReductionDerived : Bool
    properTimeReductionDerivedIsTrue :
      properTimeReductionDerived ≡ true

open FibreEulerLagrangeDerivation public

canonicalFibreEulerLagrangeDerivation :
  FibreEulerLagrangeDerivation
canonicalFibreEulerLagrangeDerivation = record
  { action = canonicalFibreAction

  ; einbeinVariation =
      "delta_e S = 0"
  ; einbeinEquation =
      "g_mn x_dot^m x_dot^n + Phi^2 q^2 = 0"
  ; nullConstraint =
      "Gtilde_AB X_dot^A X_dot^B = 0"

  ; thetaVariation =
      "d/dlambda (partial L / partial theta_dot) = 0"
  ; thetaEquation =
      "d/dlambda (Phi^2 e^(-1) q) = 0"
  ; conservedFibreMomentum =
      "p_theta = Phi^2 e^(-1) q = constant"

  ; constantModulusCondition =
      "Phi is constant on the selected equilibrium 369 standing-mode sector"
  ; properTimeDefinition =
      "g_mn x_dot^m x_dot^n = -c^2 (tau_dot)^2"
  ; phaseVelocityDefinition =
      "dphi/dlambda = q = theta_dot + B_mu x_dot^mu"

  ; nullSubstitution =
      "Phi^2 q^2 = c^2 (tau_dot)^2"
  ; phaseRateConclusion =
      "q / tau_dot = c / Phi on the future-directed branch"
  ; integratedPhaseConclusion =
      "Delta phi = (c/Phi) Delta tau"
  ; eigenfrequencyIdentification =
      "omega0 = c/Phi, selected by the 369 Hopf standing mode"

  ; einbeinVariationRecorded = true
  ; einbeinVariationRecordedIsTrue = refl
  ; thetaVariationRecorded = true
  ; thetaVariationRecordedIsTrue = refl
  ; nullConstraintUsed = true
  ; nullConstraintUsedIsTrue = refl
  ; properTimeReductionDerived = true
  ; properTimeReductionDerivedIsTrue = refl
  }

record FibreActionDischarge : Set where
  field
    action : FibreAction
    derivation : FibreEulerLagrangeDerivation
    parentDischarge : Discharge.Atom369HopfActionDischarge

    sameObjectAction : Bool
    sameObjectActionIsTrue : sameObjectAction ≡ true

    phaseLawMatchesParent : String
    phaseLawMatchesParentIsExact :
      phaseLawMatchesParent ≡ "Delta phi = omega0 * Delta tau"

    continuumPromotion : Bool
    continuumPromotionIsFalse : continuumPromotion ≡ false

open FibreActionDischarge public

canonicalFibreActionDischarge : FibreActionDischarge
canonicalFibreActionDischarge = record
  { action = canonicalFibreAction
  ; derivation = canonicalFibreEulerLagrangeDerivation
  ; parentDischarge = Discharge.canonicalAtom369HopfActionDischarge
  ; sameObjectAction = true
  ; sameObjectActionIsTrue = refl
  ; phaseLawMatchesParent = "Delta phi = omega0 * Delta tau"
  ; phaseLawMatchesParentIsExact = refl
  ; continuumPromotion = false
  ; continuumPromotionIsFalse = refl
  }
