module DASHI.Physics.Closure.NSCriticalConeAristotleRouteHypergraph2026Exact where

open import DASHI.Core.Prelude
open import Agda.Builtin.String using (String)

import DASHI.Reasoning.AristotleMCGSHypergraphExact as Aristotle
import DASHI.Core.ProofSearchLeastPrivilegeAdmissionExact as Admission

------------------------------------------------------------------------
-- NS CRITICAL-CONE ARISTOTLE ROUTE HYPERGRAPH
--
-- Repository-native search representation of the current Round285 frontier.
-- No theorem below is attributed to Aristotle/Harmonic Team or to an NS source;
-- Aristotle supplies only the generic AND/OR hypergraph semantics.
--
-- Important semantic guard: in Aristotle an empty target list is a successful
-- terminal action.  Therefore unresolved analytic leaves and rejected routes
-- below are NEVER encoded with targets = [].
------------------------------------------------------------------------

-- Exact historical frontier declarations; retained without theorem promotion.
round285BoundedAlmostPeriodicPersistentBadRouteRejected : Bool
round285BoundedAlmostPeriodicPersistentBadRouteRejected = true

round285ThresholdEscapingProfileRouteStillAdmissible : Bool
round285ThresholdEscapingProfileRouteStillAdmissible = true

round285DirectPhysicalCoherentDebtRouteHighestAlpha : Bool
round285DirectPhysicalCoherentDebtRouteHighestAlpha = true

round285DeepFarLowAndHHRegionsSeparatedAsEDPayable : Bool
round285DeepFarLowAndHHRegionsSeparatedAsEDPayable = true

round285NovelDirectObjectIsParabolicCriticalCone : Bool
round285NovelDirectObjectIsParabolicCriticalCone = true

round285IntegratedAndRelativeConsumersBothAdmissible : Bool
round285IntegratedAndRelativeConsumersBothAdmissible = true

round285IntegratedAndRelativeConsumersTotallyOrderedByStrength : Bool
round285IntegratedAndRelativeConsumersTotallyOrderedByStrength = false

round285ConstantBandLocalizationSufficesForCriticalCone : Bool
round285ConstantBandLocalizationSufficesForCriticalCone = false

round285PhysicalCriticalConeSignedCovarianceClosed : Bool
round285PhysicalCriticalConeSignedCovarianceClosed = false

round285PackageAClosed : Bool
round285PackageAClosed = false

round285ClayPromotion : Bool
round285ClayPromotion = false

round285BoundedAlmostPeriodicPersistentBadRouteRejectedIsTrue :
  round285BoundedAlmostPeriodicPersistentBadRouteRejected ≡ true
round285BoundedAlmostPeriodicPersistentBadRouteRejectedIsTrue = refl

round285DirectPhysicalCoherentDebtRouteHighestAlphaIsTrue :
  round285DirectPhysicalCoherentDebtRouteHighestAlpha ≡ true
round285DirectPhysicalCoherentDebtRouteHighestAlphaIsTrue = refl

round285IntegratedAndRelativeConsumersTotallyOrderedByStrengthIsFalse :
  round285IntegratedAndRelativeConsumersTotallyOrderedByStrength ≡ false
round285IntegratedAndRelativeConsumersTotallyOrderedByStrengthIsFalse = refl

round285PhysicalCriticalConeSignedCovarianceClosedIsFalse :
  round285PhysicalCriticalConeSignedCovarianceClosed ≡ false
round285PhysicalCriticalConeSignedCovarianceClosedIsFalse = refl

data NSState : Set where
  packageA : NSState
  criticalConeSignedCovariance : NSState
  integratedSignedBudgetLeaf : NSState
  relativeAbsorptionLeaf : NSState
  thresholdEscapeProfileLeaf : NSState
  rejectedBoundedCompactRoute : NSState


data NSAction : Set where
  directCriticalCone : NSAction
  integratedBudgetRoute : NSAction
  relativeAbsorptionRoute : NSAction
  profileRoute : NSAction
  boundedCompactAttempt : NSAction


source : NSAction → NSState
source directCriticalCone = packageA
source integratedBudgetRoute = criticalConeSignedCovariance
source relativeAbsorptionRoute = criticalConeSignedCovariance
source profileRoute = packageA
source boundedCompactAttempt = packageA

targets : NSAction → List NSState
targets directCriticalCone = criticalConeSignedCovariance ∷ []
targets integratedBudgetRoute = integratedSignedBudgetLeaf ∷ []
targets relativeAbsorptionRoute = relativeAbsorptionLeaf ∷ []
targets profileRoute = thresholdEscapeProfileLeaf ∷ []
-- Self-blocking: Round285 has already rejected this route for the declared
-- persistent-badness predicate.  It must not become a false terminal success.
targets boundedCompactAttempt = rejectedBoundedCompactRoute ∷ []

nsCriticalConeHypergraph : Aristotle.SearchHypergraph
nsCriticalConeHypergraph = record
  { State = NSState
  ; Action = NSAction
  ; source = source
  ; targets = targets
  }

------------------------------------------------------------------------
-- Route admission is explicit and inherits the authoritative R285 cut.
------------------------------------------------------------------------

routeDisposition : NSAction → Admission.RouteDisposition
routeDisposition directCriticalCone = Admission.admitted
routeDisposition integratedBudgetRoute = Admission.admitted
routeDisposition relativeAbsorptionRoute = Admission.admitted
routeDisposition profileRoute = Admission.admitted
routeDisposition boundedCompactAttempt = Admission.rejected Admission.noGoCollision

boundedCompactRejectedByCurrentFrontier :
  round285BoundedAlmostPeriodicPersistentBadRouteRejected ≡ true
boundedCompactRejectedByCurrentFrontier =
  round285BoundedAlmostPeriodicPersistentBadRouteRejectedIsTrue

directRouteIsHighestAlpha :
  round285DirectPhysicalCoherentDebtRouteHighestAlpha ≡ true
directRouteIsHighestAlpha =
  round285DirectPhysicalCoherentDebtRouteHighestAlphaIsTrue

criticalConeLeafStillOpen :
  round285PhysicalCriticalConeSignedCovarianceClosed ≡ false
criticalConeLeafStillOpen =
  round285PhysicalCriticalConeSignedCovarianceClosedIsFalse

------------------------------------------------------------------------
-- The two direct sufficient consumers are intentionally separate OR branches.
-- Round285 explicitly says they are both admissible but not totally ordered by
-- strength.  The hypergraph therefore does not collapse one into the other.
------------------------------------------------------------------------

integratedAndRelativeAreSeparateActions :
  integratedBudgetRoute ≡ relativeAbsorptionRoute → ⊥
integratedAndRelativeAreSeparateActions ()

record NSRouteHypergraphBoundary : Set where
  constructor nsRouteHypergraphBoundary
  field
    unresolvedLeafUsesEmptyTargets : Bool
    unresolvedLeafUsesEmptyTargetsIsFalse : unresolvedLeafUsesEmptyTargets ≡ false
    rejectedRouteUsesEmptyTargets : Bool
    rejectedRouteUsesEmptyTargetsIsFalse : rejectedRouteUsesEmptyTargets ≡ false
    integratedAndRelativeCollapsedToOneRoute : Bool
    integratedAndRelativeCollapsedToOneRouteIsFalse :
      integratedAndRelativeCollapsedToOneRoute ≡ false
    knownNoGoMayBeRetriedAsIfAdmitted : Bool
    knownNoGoMayBeRetriedAsIfAdmittedIsFalse : knownNoGoMayBeRetriedAsIfAdmitted ≡ false
    directPhysicalCriticalConeRemainsHighestAlpha : Bool
    directPhysicalCriticalConeRemainsHighestAlphaIsTrue :
      directPhysicalCriticalConeRemainsHighestAlpha ≡ true

canonicalNSRouteHypergraphBoundary : NSRouteHypergraphBoundary
canonicalNSRouteHypergraphBoundary =
  nsRouteHypergraphBoundary
    false refl
    false refl
    false refl
    false refl
    true refl

highestAlphaReading : String
highestAlphaReading =
  "Attack the physical signed covariance on the parabolic critical cone. Keep integrated signed-budget and strict relative-absorption consumers as incomparable OR branches; retain the bounded compact persistent-bad route as a proved no-go, not an assumption to be weakened."
