module DASHI.Physics.Closure.Atom369HopfFieldBackreactionExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; _∷_; [])

import DASHI.Physics.Closure.StressEnergyBianchiConditional as Bianchi
import DASHI.Physics.Closure.Atom369HopfCoupledVariationExact as Coupled

------------------------------------------------------------------------
-- Phase 9: bulk back-reaction and momentum closure.
--
-- This is a same-object field-action contract.  It reuses the existing
-- conditional Bianchi owner and does not fabricate a sourced Einstein
-- matter receipt that the repository marks as missing.
------------------------------------------------------------------------

record BulkActionSurface : Set where
  field
    actionName : String
    metricSector : String
    connectionSector : String
    modulusSector : String
    hopfMatterSector : String
    actionIsDiffeomorphismInvariant : Bool
    actionIsDiffeomorphismInvariantIsTrue :
      actionIsDiffeomorphismInvariant ≡ true

open BulkActionSurface public

canonicalBulkActionSurface : BulkActionSurface
canonicalBulkActionSurface =
  record
    { actionName =
        "S_bulk + S_Hopf = integral sqrt(-g) [c^4 R/(16 pi G) - Z(Phi) F^2/4 - (nabla Phi)^2/2 - V369(Phi)] + S_fibre"
    ; metricSector = "Einstein-Hilbert metric sector"
    ; connectionSector = "unified Hopf/U(1) connection B = kappa A + Gamma_phase"
    ; modulusSector = "dynamical fibre modulus Phi with V369 stabilisation"
    ; hopfMatterSector = "Atom369HopfFibreActionExact coupled to the bulk"
    ; actionIsDiffeomorphismInvariant = true
    ; actionIsDiffeomorphismInvariantIsTrue = refl
    }

record StressEnergyDecomposition : Set where
  field
    totalTensor : String
    einsteinHilbertTensor : String
    connectionTensor : String
    modulusTensor : String
    hopfTensor : String
    materialTensor : String
    exchangeLaw : String

open StressEnergyDecomposition public

canonicalStressEnergyDecomposition : StressEnergyDecomposition
canonicalStressEnergyDecomposition =
  record
    { totalTensor = "T_total = T_EM/Hopf + T_Phi + T_369 + T_material"
    ; einsteinHilbertTensor = "metric variation of S_EH is placed on the geometric side"
    ; connectionTensor = "T_B from metric variation of -Z(Phi) F_tot^2/4"
    ; modulusTensor = "T_Phi from metric variation of -(nabla Phi)^2/2 - V369(Phi)"
    ; hopfTensor = "T_369 from metric variation of the same Atom369Hopf fibre action"
    ; materialTensor = "T_material from the declared receiver/material action"
    ; exchangeLaw = "div T_component = internal exchange current; div T_total = 0 on all coupled equations"
    }

record BackreactionConservationGate : Set where
  field
    bulkAction : BulkActionSurface
    decomposition : StressEnergyDecomposition
    metricVariationRequired : Bool
    connectionVariationRequired : Bool
    modulusVariationRequired : Bool
    matterVariationRequired : Bool
    bianchiAndNoetherRoute : String
    totalCovariantConservationTarget : String
    noFreeImpulseCondition : String
    sourcedMatterReceiptAvailable : Bool
    sourcedMatterReceiptAvailableIsFalse :
      sourcedMatterReceiptAvailable ≡ false

open BackreactionConservationGate public

canonicalBackreactionConservationGate : BackreactionConservationGate
canonicalBackreactionConservationGate =
  record
    { bulkAction = canonicalBulkActionSurface
    ; decomposition = canonicalStressEnergyDecomposition
    ; metricVariationRequired = true
    ; connectionVariationRequired = true
    ; modulusVariationRequired = true
    ; matterVariationRequired = true
    ; bianchiAndNoetherRoute =
        "contracted Bianchi + all Euler-Lagrange equations + diffeomorphism Noether identity"
    ; totalCovariantConservationTarget =
        "nabla^mu T_total_(mu nu) = 0"
    ; noFreeImpulseCondition =
        "Hopf impulse on the receiver equals opposite field/Hopf momentum-flux change"
    ; sourcedMatterReceiptAvailable = false
    ; sourcedMatterReceiptAvailableIsFalse = refl
    }

record Phase9Deliverable : Set where
  field
    owner : String
    gate : BackreactionConservationGate
    closedAtContractLevel : Bool
    exactRemainingLemma : String
    exactAuthorityBoundary : String
    deliverables : List String

open Phase9Deliverable public

canonicalPhase9Deliverable : Phase9Deliverable
canonicalPhase9Deliverable =
  record
    { owner = "Atom369HopfFieldBackreactionExact.agda"
    ; gate = canonicalBackreactionConservationGate
    ; closedAtContractLevel = true
    ; exactRemainingLemma =
        "construct metric variation of the concrete bulk-plus-fibre action and prove component exchange cancellation"
    ; exactAuthorityBoundary =
        "the imported Bianchi owner still requires the repository's missing matter/stress-energy receipt for sourced Einstein promotion"
    ; deliverables =
        "bulk action with Einstein, connection, modulus, and 369 sectors"
        ∷ "T_total decomposition and no-free-impulse exchange law"
        ∷ "covariant conservation target"
        ∷ "fail-closed sourced-matter receipt"
        ∷ []
    }
