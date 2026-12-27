module DASHI.Physics.Closure.Atom369HopfContinuumGalerkinExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; _∷_; [])

import DASHI.Physics.Closure.Atom369HopfSIInstantiationExact as SI
import DASHI.Physics.Closure.Atom369HopfSpectralIntertwinerExact as Existing
import DASHI.Algebra.Quantum.QutritWeyl as Weyl

------------------------------------------------------------------------
-- Conditional physical S1(Phi) -> 27 Galerkin operator.
--
-- The finite C3^3 owners are reused.  The operator and formulas below
-- are the declared continuum candidate.  The physical unitary Galerkin
-- equality remains a proof obligation, not a relabelled finite result.
------------------------------------------------------------------------

record ContinuumOperator : Set where
  field
    fibreDomain : String
    coordinateConvention : String
    operator : String
    periodicPotential : String
    crossAxisCoupling : String
    covariantDerivative : String
    translationOperators : String
    translationRelations : String
    qutritWeylRealisation : String
    declaredOperatorSymmetry : Bool
    declaredOperatorSymmetryIsTrue : declaredOperatorSymmetry ≡ true

open ContinuumOperator public

canonicalContinuumOperator : ContinuumOperator
canonicalContinuumOperator =
  record
    { fibreDomain = "T3(Phi) = S1(Phi) x S1(Phi) x S1(Phi)"
    ; coordinateConvention = "s_alpha = Phi theta_alpha, theta_alpha in [0,2 pi)"
    ; operator =
        "L369 = sum_alpha[-c^2/Phi^2 (D_theta_alpha)^2 + V3(theta_alpha)] + Jcross sum_alpha<beta cos(3(theta_alpha-theta_beta))"
    ; periodicPotential = "V3(theta) = V0 [1 - cos(3 theta)]"
    ; crossAxisCoupling =
        "Jcross sum_alpha<beta cos(3(theta_alpha-theta_beta))"
    ; covariantDerivative =
        "D_theta_alpha = partial_theta_alpha + i kappa Phi A_alpha"
    ; translationOperators =
        "T_alpha psi(theta) = psi(theta + 2 pi e_alpha/3)"
    ; translationRelations =
        "T_alpha^3 = I, T_alpha T_beta = T_beta T_alpha"
    ; qutritWeylRealisation =
        "X_alpha is the three-well translation; Z_alpha is the phase character; Z_alpha X_alpha = omega X_alpha Z_alpha"
    ; declaredOperatorSymmetry = true
    ; declaredOperatorSymmetryIsTrue = refl
    }

record GalerkinProjection : Set where
  field
    wannierBasis : String
    subspace : String
    projector : String
    finiteHamiltonian : String
    finiteDimension : String
    finiteDimensionIs27 : Bool
    finiteDimensionIs27IsTrue : finiteDimensionIs27 ≡ true
    reusedFiniteOwner : String
    projectedEquality : String
    projectedEqualityInhabited : Bool
    projectedEqualityInhabitedIsFalse :
      projectedEqualityInhabited ≡ false

open GalerkinProjection public

canonicalGalerkinProjection : GalerkinProjection
canonicalGalerkinProjection =
  record
    { wannierBasis =
        "w_k(theta_alpha), k=0,1,2, normalized lowest-well Wannier basis"
    ; subspace =
        "V27 = span{w_k1(theta1) w_k2(theta2) w_k3(theta3)}"
    ; projector = "P27 : L2(T3(Phi)) -> V27"
    ; finiteHamiltonian =
        "H27 = sum_alpha[epsilon0 I - t_hop(exp(i 2 pi kappa Phi A_alpha/3) X_alpha + h.c.)] + Jtilde sum_alpha<beta(Z_alpha Z_beta^dagger + h.c.)"
    ; finiteDimension = "3 x 3 x 3 = 27"
    ; finiteDimensionIs27 = true
    ; finiteDimensionIs27IsTrue = refl
    ; reusedFiniteOwner =
        "existing Base369 C3^3 spectral/character/intertwiner owners"
    ; projectedEquality =
        "P27 L369 P27 = H27 with an orthogonal/unitary identification to the existing finite carrier"
    ; projectedEqualityInhabited = false
    ; projectedEqualityInhabitedIsFalse = refl
    }

record ConditionalClosedForm : Set where
  field
    modulationDepth : String
    carrierFrequency : String
    wellFrequency : String
    bandGap : String
    hoppingRate : String
    ternaryGap : String
    lockBandwidth : String
    criticalConnection : String
    adiabaticCondition : String
    formulaStatus : String

open ConditionalClosedForm public

canonicalConditionalClosedForm : ConditionalClosedForm
canonicalConditionalClosedForm =
  record
    { modulationDepth = "eta = V0 / omega0^2"
    ; carrierFrequency = "omega0 = c/Phi = 2 pi nu_Cs"
    ; wellFrequency = "omega_well = 3 omega0 sqrt(eta/2)"
    ; bandGap =
        "Delta omega_band = 3 omega0 sqrt(eta/2) - 9 omega0/4 in the harmonic regime"
    ; hoppingRate =
        "t_hop = (8/sqrt(pi)) omega0 eta^(3/4) exp[-(8/3) sqrt(2 eta)]"
    ; ternaryGap =
        "Delta omega_369 = 3 t_hop"
    ; lockBandwidth =
        "Delta omega_lock = 2 Omega_drive sqrt(1 - (gamma_dec/Omega_drive)^2), for Omega_drive > gamma_dec"
    ; criticalConnection =
        "B_crit = 3/(4 kappa Phi) = 3 omega0/(4 kappa c), under the declared cell-twist convention"
    ; adiabaticCondition =
        "gamma_dec < Omega_drive and Delta omega_lock << Delta omega_369"
    ; formulaStatus =
        "closed conditional formulas; physical values require eta, drive, damping, kappa, and the inhabited Galerkin equality"
    }

record ContinuumGalerkinGate : Set where
  field
    si : SI.SIInstantiationSurface
    existingFinite : Existing.Existing369SpectralWeld
    operator : ContinuumOperator
    projection : GalerkinProjection
    formulas : ConditionalClosedForm
    operatorDeclared : Bool
    operatorDeclaredIsTrue : operatorDeclared ≡ true
    finiteWeylAttached : Bool
    finiteWeylAttachedIsTrue : finiteWeylAttached ≡ true
    physicalGalerkinClosed : Bool
    physicalGalerkinClosedIsFalse : physicalGalerkinClosed ≡ false
    exactRemainingLemmas : List String

open ContinuumGalerkinGate public

canonicalContinuumGalerkinGate : ContinuumGalerkinGate
canonicalContinuumGalerkinGate =
  record
    { si = SI.canonicalSIInstantiationSurface
    ; existingFinite = Existing.canonicalExisting369SpectralWeld
    ; operator = canonicalContinuumOperator
    ; projection = canonicalGalerkinProjection
    ; formulas = canonicalConditionalClosedForm
    ; operatorDeclared = true
    ; operatorDeclaredIsTrue = refl
    ; finiteWeylAttached = true
    ; finiteWeylAttachedIsTrue = refl
    ; physicalGalerkinClosed = false
    ; physicalGalerkinClosedIsFalse = refl
    ; exactRemainingLemmas =
        "prove self-adjoint domain and boundary conditions for L369"
        ∷ "construct normalized Wannier basis and orthogonal P27"
        ∷ "prove P27 L369 P27 equals the reused finite H27"
        ∷ "validate the harmonic/WKB approximations against the exact Mathieu spectrum"
        ∷ []
    }
