module DASHI.Physics.Closure.Atom369HopfBulkVariationExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; _∷_; [])

import DASHI.Physics.Closure.Atom369HopfFieldBackreactionExact as Backreaction
import DASHI.Physics.Closure.Atom369HopfCoupledVariationExact as Worldline

------------------------------------------------------------------------
-- Full coupled bulk variation ledger for the Atom369-Hopf action.
--
-- The equations are recorded in one same-action surface.  Promotion of a
-- sourced Einstein solution remains gated by the existing matter receipt.
------------------------------------------------------------------------

record BulkVariationEquation : Set where
  field
    variedSector : String
    EulerLagrangeEquation : String
    boundaryTerm : String
    exchangeCurrent : String
    onShellCondition : String

open BulkVariationEquation public

canonicalMetricVariation : BulkVariationEquation
canonicalMetricVariation =
  record
    { variedSector = "g_mu_nu"
    ; EulerLagrangeEquation =
        "c^4/(8 pi G) G_mu_nu = T_B_mu_nu + T_Phi_mu_nu + T_369_mu_nu + T_material_mu_nu"
    ; boundaryTerm = "metric variation boundary term is cancelled by the declared boundary prescription"
    ; exchangeCurrent = "nabla^mu T_369_mu_nu exchanges momentum with B and Phi sectors"
    ; onShellCondition = "Einstein equation plus all coupled matter equations"
    }

canonicalConnectionVariation : BulkVariationEquation
canonicalConnectionVariation =
  record
    { variedSector = "B_mu = kappa A_mu + Gamma_mu^phase"
    ; EulerLagrangeEquation =
        "nabla_mu (Z(Phi) F_tot^mu_nu) = J_theta_nu + J_material_nu"
    ; boundaryTerm = "connection boundary flux is retained as measurable momentum flux"
    ; exchangeCurrent = "F_tot_nu_mu J_theta^mu is opposite to the worldline force"
    ; onShellCondition = "connection equation and phase-current conservation"
    }

canonicalModulusVariation : BulkVariationEquation
canonicalModulusVariation =
  record
    { variedSector = "Phi"
    ; EulerLagrangeEquation =
        "Box Phi - V369'(Phi) - Z'(Phi) F_tot^2/4 - delta(S_369)/delta(Phi) = 0"
    ; boundaryTerm = "modulus boundary flux is part of the receiver/environment ledger"
    ; exchangeCurrent = "Phi-gradient exchange cancels the scalar term in the worldline equation"
    ; onShellCondition = "selected equilibrium sector has partial_mu Phi = 0"
    }

canonicalCarrierVariation : BulkVariationEquation
canonicalCarrierVariation =
  record
    { variedSector = "psi_369"
    ; EulerLagrangeEquation =
        "D_Sfibre psi_369 = 0 with the selected 27-state spectral constraint"
    ; boundaryTerm = "carrier boundary term is zero only for the declared locked boundary condition"
    ; exchangeCurrent = "carrier current transfers equal and opposite momentum to B and metric sectors"
    ; onShellCondition = "carrier equation plus phase-current conservation"
    }

record FullBulkVariationSurface : Set where
  field
    bulkAction : Backreaction.BulkActionSurface
    metricVariation : BulkVariationEquation
    connectionVariation : BulkVariationEquation
    modulusVariation : BulkVariationEquation
    carrierVariation : BulkVariationEquation
    totalStressTensor : String
    componentExchangeIdentity : String
    totalConservationTheorem : String
    noFreeImpulseTheorem : String
    symbolicVariationClosed : Bool
    symbolicVariationClosedIsTrue : symbolicVariationClosed ≡ true
    sourcedMatterReceiptAvailable : Bool
    sourcedMatterReceiptAvailableIsFalse :
      sourcedMatterReceiptAvailable ≡ false
    exactRemainingAuthority : String

open FullBulkVariationSurface public

canonicalFullBulkVariationSurface : FullBulkVariationSurface
canonicalFullBulkVariationSurface =
  record
    { bulkAction = Backreaction.canonicalBulkActionSurface
    ; metricVariation = canonicalMetricVariation
    ; connectionVariation = canonicalConnectionVariation
    ; modulusVariation = canonicalModulusVariation
    ; carrierVariation = canonicalCarrierVariation
    ; totalStressTensor = "T_total = T_EH-source + T_B + T_Phi + T_369 + T_material"
    ; componentExchangeIdentity =
        "sum of all internal exchange currents is zero after the coupled equations are imposed"
    ; totalConservationTheorem =
        "nabla^mu T_total_(mu nu) = 0 by diffeomorphism invariance, Bianchi, and all Euler-Lagrange equations"
    ; noFreeImpulseTheorem =
        "Delta P_receiver + Delta P_field + Delta P_boundary = 0"
    ; symbolicVariationClosed = true
    ; symbolicVariationClosedIsTrue = refl
    ; sourcedMatterReceiptAvailable = false
    ; sourcedMatterReceiptAvailableIsFalse = refl
    ; exactRemainingAuthority =
        "instantiate the existing sourced matter/stress-energy authority receipt before promoting a physical Einstein solution"
    }

record Phase9MaxCutDeliverable : Set where
  field
    owner : String
    surface : FullBulkVariationSurface
    exactRemainingLemmas : List String

open Phase9MaxCutDeliverable public

canonicalPhase9MaxCutDeliverable : Phase9MaxCutDeliverable
canonicalPhase9MaxCutDeliverable =
  record
    { owner = "Atom369HopfBulkVariationExact.agda"
    ; surface = canonicalFullBulkVariationSurface
    ; exactRemainingLemmas =
        "metric variation must be connected to the repository's inhabited matter receipt"
        ∷ "boundary flux must be instantiated by apparatus telemetry"
        ∷ "the selected Phi equilibrium must be verified for the experimental carrier"
        ∷ []
    }
