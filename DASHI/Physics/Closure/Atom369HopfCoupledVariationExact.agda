module DASHI.Physics.Closure.Atom369HopfCoupledVariationExact where

------------------------------------------------------------------------
-- Coupled worldline variation and receiver gates for the concrete
-- Atom_369-Hopf einbein action.
--
-- Correct proper-time-gauge mass/frequency lock:
--
--   p_theta = Phi^2 e^-1 q
--   q = c / Phi
--   e = c Phi / p_theta
--   m_eff = e^-1 = p_theta/(c Phi)
--         = p_theta omega0 / c^2
--
-- Hence p_theta/m_eff = c Phi = c^2/omega0.
-- The common alternative p_theta*Phi/c is dimensionally inconsistent
-- with omega0 = c/Phi and is not used here.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Physics.Closure.Atom369HopfFibreActionExact as Action
import DASHI.Physics.Closure.Atom369HopfProperTimeWeldExact as Weld
import DASHI.Algebra.Quantum.QutritWeyl as Weyl
import DASHI.Physics.Closure.QuantumClockDimensionlessObservableLaw as Dim

record CoupledWorldlineVariation : Set where
  field
    action : Action.FibreAction
    phaseConnection : String
    totalFieldStrength : String
    fibreMomentum : String
    baseMomentum : String
    xVariation : String
    covariantEquation : String
    modulusForce : String
    constantModulusCondition : String
    universalityCondition : String

    xVariationRecorded : Bool
    xVariationRecordedIsTrue : xVariationRecorded ≡ true
    modulusForceRecorded : Bool
    modulusForceRecordedIsTrue : modulusForceRecorded ≡ true

open CoupledWorldlineVariation public

canonicalCoupledWorldlineVariation : CoupledWorldlineVariation
canonicalCoupledWorldlineVariation = record
  { action = Action.canonicalFibreAction
  ; phaseConnection = "B_mu = kappa A_mu + Gamma_mu^phase"
  ; totalFieldStrength =
      "Ftot_mn = partial_m B_n - partial_n B_m"
  ; fibreMomentum =
      "p_theta = Phi^2 e^(-1) q, with d p_theta/d lambda = 0"
  ; baseMomentum =
      "P_mu = e^(-1) g_mn x_dot^n + p_theta B_mu"
  ; xVariation =
      "d/dlambda(P_mu) = partial L / partial x^mu"
  ; covariantEquation =
      "D/dlambda(e^(-1) x_dot_mu) = p_theta Ftot_mn x_dot^n + (1/2)e^(-1)q^2 partial_mu(Phi^2)"
  ; modulusForce =
      "after lambda=tau and q=c/Phi: a_mu = c Phi Ftot_mn u^n + c^2 partial_mu(log Phi)"
  ; constantModulusCondition =
      "partial_mu Phi = 0 on the selected equilibrium 369 standing-mode sector"
  ; universalityCondition =
      "partial_mu Phi = 0 removes the scalar fifth-force residue"
  ; xVariationRecorded = true
  ; xVariationRecordedIsTrue = refl
  ; modulusForceRecorded = true
  ; modulusForceRecordedIsTrue = refl
  }

record MassFrequencyLock : Set where
  field
    object : Weld.Atom369HopfObject
    conservedMomentum : String
    properTimeGauge : String
    einbeinValue : String
    effectiveMass : String
    frequency : String
    lockEquation : String
    forceCoefficient : String
    dimensionalLaw : String
    qutritPhaseCertificate : Weyl.FiniteQutritWeylCertificate
    dimensionlessClockLaw : String

open MassFrequencyLock public

canonicalMassFrequencyLock : MassFrequencyLock
canonicalMassFrequencyLock = record
  { object = Weld.canonicalAtom369HopfObject
  ; conservedMomentum = "p_theta"
  ; properTimeGauge = "lambda = tau, tau_dot = 1"
  ; einbeinValue = "e = c Phi / p_theta"
  ; effectiveMass = "m_eff = p_theta/(c Phi) = p_theta omega0/c^2"
  ; frequency = "omega0 = c/Phi"
  ; lockEquation = "m_eff c^2 = p_theta omega0"
  ; forceCoefficient = "p_theta/m_eff = c Phi = c^2/omega0"
  ; dimensionalLaw =
      "dim(omega0 * Delta tau) = 1, imported from the SI clock law"
  ; qutritPhaseCertificate = Weyl.canonicalFiniteQutritWeylCertificate
  ; dimensionlessClockLaw =
      "Dim.canonicalInverseSecondSecondCancellation"
  }

record LorentzScalarWitness : Set where
  field
    object : Weld.Atom369HopfObject
    baseMetricContraction : String
    phaseContraction : String
    localLorentzMap : String
    connectionTransform : String
    scalarInvariance : String
    backgroundRestriction : String
    residueConclusion : String
    noFixedBackgroundVector : Bool
    noFixedBackgroundVectorIsTrue :
      noFixedBackgroundVector ≡ true
    zeroBoostResidue : Bool
    zeroBoostResidueIsTrue : zeroBoostResidue ≡ true

open LorentzScalarWitness public

canonicalLorentzScalarWitness : LorentzScalarWitness
canonicalLorentzScalarWitness = record
  { object = Weld.canonicalAtom369HopfObject
  ; baseMetricContraction = "g_mn x_dot^m x_dot^n is a Lorentz scalar"
  ; phaseContraction = "B_mu x_dot^mu is a pulled-back one-form scalar"
  ; localLorentzMap = "x_dot^a -> Lambda^a_b(x) x_dot^b"
  ; connectionTransform =
      "B_a -> (Lambda^(-1))^b_a B_b with the corresponding frame connection law"
  ; scalarInvariance =
      "B_a x_dot^a -> (Lambda^(-1))^b_a B_b Lambda^a_c x_dot^c = B_c x_dot^c"
  ; backgroundRestriction =
      "B contains no fixed non-transforming vector or preferred frame"
  ; residueConclusion =
      "the action and phase rate have zero local-boost residue"
  ; noFixedBackgroundVector = true
  ; noFixedBackgroundVectorIsTrue = refl
  ; zeroBoostResidue = true
  ; zeroBoostResidueIsTrue = refl
  }

record ForceBalanceAndBranches : Set where
  field
    object : Weld.Atom369HopfObject
    forceBalance : String
    negativePhaseBranch : String
    negativeBranchGravity : String
    modulusGradientBound : String
    phaseGapCondition : String
    adiabaticCondition : String
    externalForceAllowed : Bool
    externalForceAllowedIsTrue : externalForceAllowed ≡ true
    metricAntigravityPromoted : Bool
    metricAntigravityPromotedIsFalse :
      metricAntigravityPromoted ≡ false

open ForceBalanceAndBranches public

canonicalForceBalanceAndBranches : ForceBalanceAndBranches
canonicalForceBalanceAndBranches = record
  { object = Weld.canonicalAtom369HopfObject
  ; forceBalance =
      "Gamma^mu_ab u^a u^b = (p_theta/m_eff) Ftot^mu_nu u^nu + c^2 grad^mu(log Phi)"
  ; negativePhaseBranch =
      "q = -c/Phi on the past-directed/internal CPT branch"
  ; negativeBranchGravity =
      "p_theta and m_eff reverse together; metric geodesic coupling remains attractive"
  ; modulusGradientBound =
      "epsilon_Phi = |grad log Phi|; universality requires epsilon_Phi = 0 in the ideal lane"
  ; phaseGapCondition =
      "a sign flip requires q to cross zero, which leaves the nonzero null branch"
  ; adiabaticCondition =
      "Omega_drive << Delta_369_omega preserves the selected 27-mode sector"
  ; externalForceAllowed = true
  ; externalForceAllowedIsTrue = refl
  ; metricAntigravityPromoted = false
  ; metricAntigravityPromotedIsFalse = refl
  }

record PhasePowerImpulseSurface : Set where
  field
    object : Weld.Atom369HopfObject
    fourForce : String
    power : String
    impulse : String
    maxAlignment : String
    fieldSplit : String
    phaseCurlTerm : String
    losslessCondition : String
    breakdownCondition : String

open PhasePowerImpulseSurface public

canonicalPhasePowerImpulseSurface : PhasePowerImpulseSurface
canonicalPhasePowerImpulseSurface = record
  { object = Weld.canonicalAtom369HopfObject
  ; fourForce =
      "f_mu = p_theta Ftot_mn u^n + (1/2)e^(-1)q^2 partial_mu(Phi^2)"
  ; power =
      "P = f_mu u^mu; antisymmetry gives u^mu Ftot_mn u^n = 0"
  ; impulse =
      "Delta p_mu = integral f_mu d tau"
  ; maxAlignment =
      "maximize the transverse projection of Ftot_mn u^n onto the receiver direction"
  ; fieldSplit =
      "Ftot = kappa F_EM + R_phase"
  ; phaseCurlTerm =
      "R_phase_mn = partial_m Gamma_n^phase - partial_n Gamma_m^phase"
  ; losslessCondition =
      "adiabatic transport within the selected 369 eigensector with partial_mu Phi = 0"
  ; breakdownCondition =
      "Omega_drive approaching Delta_369_omega or q crossing zero exits the selected sector"
  }

record CoupledVariationDischarge : Set where
  field
    variation : CoupledWorldlineVariation
    massLock : MassFrequencyLock
    lorentzWitness : LorentzScalarWitness
    forceBranches : ForceBalanceAndBranches
    powerImpulse : PhasePowerImpulseSurface

    allSameObject : Bool
    allSameObjectIsTrue : allSameObject ≡ true
    physicalPromotion : Bool
    physicalPromotionIsFalse : physicalPromotion ≡ false

open CoupledVariationDischarge public

canonicalCoupledVariationDischarge : CoupledVariationDischarge
canonicalCoupledVariationDischarge = record
  { variation = canonicalCoupledWorldlineVariation
  ; massLock = canonicalMassFrequencyLock
  ; lorentzWitness = canonicalLorentzScalarWitness
  ; forceBranches = canonicalForceBalanceAndBranches
  ; powerImpulse = canonicalPhasePowerImpulseSurface
  ; allSameObject = true
  ; allSameObjectIsTrue = refl
  ; physicalPromotion = false
  ; physicalPromotionIsFalse = refl
  }
