module DASHI.Physics.Optics.AsphericCausticManipulationExact where

open import DASHI.Core.Prelude
open import Agda.Builtin.String using (String)

import DASHI.Physics.Foundations.TrajectoryProjectionCausticExact as Caustic
import DASHI.Physics.Foundations.BidirectionallyAdmissibleHistoryFibreExact as Bidi
import DASHI.Physics.Optics.CausticFreeformSourceAtlasExact as Sources
import DASHI.Physics.Optics.AsphericSagSurfaceNormalExact as Sag
import DASHI.Physics.Optics.CatastropheDiffractionNormalFormExact as Diffraction

------------------------------------------------------------------------
-- ANALYSIS / DESIGN BOUNDARY
--
-- Existing repo caustic owner: projection-critical/focused observation.
-- New layer: optical surface geometry + ray/flux map + target illumination.
-- A shaped/aspheric/freeform surface becomes a caustic-design solution only
-- when the producer supplies the relevant ray/flux and integrability receipts.
------------------------------------------------------------------------

data OpticalSurfaceClass : Set where
  sphericalSurface : OpticalSurfaceClass
  conicSurface : OpticalSurfaceClass
  asphericSurface : OpticalSurfaceClass
  freeformSurface : OpticalSurfaceClass
  deformableSurface : OpticalSurfaceClass

record OpticalSurfaceGeometry (SurfacePoint Normal : Set) : Set₁ where
  constructor optical-surface-geometry
  field
    surfaceClass : OpticalSurfaceClass
    point : SurfacePoint → Set
    normalAt : SurfacePoint → Normal
    geometryCalibration : String

open OpticalSurfaceGeometry public

record CausticRayMap
    (SourceRay SurfacePoint TargetPoint Flux : Set) : Set₁ where
  constructor caustic-ray-map
  field
    sourceToSurface : SourceRay → SurfacePoint
    surfaceToTarget : SourceRay → TargetPoint
    sourceFlux : SourceRay → Flux
    targetFlux : TargetPoint → Flux
    transportLaw : String

open CausticRayMap public

record FreeformCausticDesignReceipt
    {SourceRay SurfacePoint TargetPoint Normal Flux : Set}
    (surface : OpticalSurfaceGeometry SurfacePoint Normal)
    (rayMap : CausticRayMap SourceRay SurfacePoint TargetPoint Flux) : Set₁ where
  constructor freeform-caustic-design-receipt
  field
    sourceAuthority : String
    targetIlluminationSpecification : String
    fluxConservationReceipt : String
    normalFieldIntegrabilityReceipt : String
    visibilityOrOcclusionReceipt : String
    refractionOrReflectionLawReceipt : String
    designSource : Sources.CausticFreeformSourceBoundary

open FreeformCausticDesignReceipt public

record AnalyticCausticReceipt
    {History Observation Scalar : Set}
    (project : History → Observation) : Set₁ where
  constructor analytic-caustic-receipt
  field
    jacobianDeterminant : History → Scalar
    criticalHistory : History
    projectedObservation : Observation
    projectionLaw : projectedObservation ≡ project criticalHistory
    jacobianDegeneracyReceipt : String
    catastropheClassificationReceipt : String

open AnalyticCausticReceipt public

record DesignedCausticManipulation
    {SourceRay SurfacePoint TargetPoint Normal Flux Observation : Set}
    (surface : OpticalSurfaceGeometry SurfacePoint Normal)
    (rayMap : CausticRayMap SourceRay SurfacePoint TargetPoint Flux) : Set₁ where
  constructor designed-caustic-manipulation
  field
    design : FreeformCausticDesignReceipt surface rayMap
    targetObservation : Observation
    predictedTargetPattern : Observation
    predictionMatchesTarget : predictedTargetPattern ≡ targetObservation
    validationOrResidualEvidence : String

open DesignedCausticManipulation public

------------------------------------------------------------------------
-- Same-object welds to explicit asphere geometry and local diffraction.
------------------------------------------------------------------------

record AsphericDesignGeometryWeld
    {Scalar SurfacePoint Normal : Set}
    {algebra : Sag.AsphericSagAlgebra Scalar}
    (sag : Sag.RotationalAsphereSagReceipt algebra)
    (normal : Sag.AsphereNormalReceipt sag)
    (surface : OpticalSurfaceGeometry SurfacePoint Normal) : Set₁ where
  constructor aspheric-design-geometry-weld
  field
    surfacePointForSag : SurfacePoint
    surfaceIsAspheric : surfaceClass surface ≡ asphericSurface
    normalIsSameObject : normalAt surface surfacePointForSag ≡ Sag.surfaceNormal normal
    sagGeometryRealisation : String

open AsphericDesignGeometryWeld public

record GeometricToWaveCausticWeld
    {History Observation Scalar : Set}
    {project : History → Observation}
    (analytic : AnalyticCausticReceipt {Scalar = Scalar} project) : Set₁ where
  constructor geometric-to-wave-caustic-weld
  field
    geometricClass : Diffraction.GeometricCausticClassification
    sameCriticalityReading : String
    waveReceipt : Diffraction.CatastropheDiffractionReceipt geometricClass

open GeometricToWaveCausticWeld public

------------------------------------------------------------------------
-- Non-promotion boundaries.
------------------------------------------------------------------------

data AsphericSurfaceAutomaticallyCreatesCaustic : Set where
asphericSurfaceDoesNotAutomaticallyCreateCaustic :
  AsphericSurfaceAutomaticallyCreatesCaustic → ⊥
asphericSurfaceDoesNotAutomaticallyCreateCaustic ()

data BrightPatternProvesDesignedCaustic : Set where
brightPatternDoesNotProveDesignedCaustic : BrightPatternProvesDesignedCaustic → ⊥
brightPatternDoesNotProveDesignedCaustic ()

data FiniteProjectionCausticIsContinuumJacobianTheorem : Set where
finiteProjectionCausticIsNotContinuumJacobianTheorem :
  FiniteProjectionCausticIsContinuumJacobianTheorem → ⊥
finiteProjectionCausticIsNotContinuumJacobianTheorem ()

data FreeformDesignReceiptIsFullWaveDiffractionSolution : Set where
freeformDesignReceiptIsNotFullWaveDiffractionSolution :
  FreeformDesignReceiptIsFullWaveDiffractionSolution → ⊥
freeformDesignReceiptIsNotFullWaveDiffractionSolution ()


-- Sun, Deng, Zhang, Double-Freeform Lens Design for Angular-Spatial
-- Control of Light Fields (2026), arXiv:2604.00831. Their paired OT
-- ray targets and physical optimization are distinct from this
-- DASHI finite nonfactorability theorem.
module PairedDetectorFlux where
  open import Data.Nat.Base using () renaming (_+_ to _+n_)
  import Data.Nat.Properties as N

  data Spot : Set where
    low high : Spot

  Ray : Set
  Ray = Spot × (Spot × Nat)

  firstLow : List Ray → Nat
  firstLow [] = 0
  firstLow ((low , (_ , w)) ∷ rs) = w +n firstLow rs
  firstLow ((high , (_ , _)) ∷ rs) = firstLow rs

  secondLow : List Ray → Nat
  secondLow [] = 0
  secondLow ((_ , (low , w)) ∷ rs) = w +n secondLow rs
  secondLow ((_ , (high , _)) ∷ rs) = secondLow rs

  jointLow : List Ray → Nat
  jointLow [] = 0
  jointLow ((low , (low , w)) ∷ rs) = w +n jointLow rs
  jointLow ((low , (high , _)) ∷ rs) = jointLow rs
  jointLow ((high , _) ∷ rs) = jointLow rs

  firstLowSecondHigh : List Ray → Nat
  firstLowSecondHigh [] = 0
  firstLowSecondHigh ((low , (high , w)) ∷ rs) = w +n firstLowSecondHigh rs
  firstLowSecondHigh ((low , (low , _)) ∷ rs) = firstLowSecondHigh rs
  firstLowSecondHigh ((high , _) ∷ rs) = firstLowSecondHigh rs

  marginalFromJoint : ∀ rs →
    firstLow rs ≡ jointLow rs +n firstLowSecondHigh rs
  marginalFromJoint [] = refl
  marginalFromJoint ((low , (low , w)) ∷ rs) =
    trans (cong (λ x → w +n x) (marginalFromJoint rs))
      (sym (N.+-assoc w (jointLow rs) (firstLowSecondHigh rs)))
  marginalFromJoint ((low , (high , w)) ∷ rs) =
    trans (cong (λ x → w +n x) (marginalFromJoint rs))
      (trans (sym (N.+-assoc w (jointLow rs) (firstLowSecondHigh rs)))
        (trans (cong (λ x → x +n firstLowSecondHigh rs) (N.+-comm w (jointLow rs)))
          (N.+-assoc (jointLow rs) w (firstLowSecondHigh rs))))
  marginalFromJoint ((high , _) ∷ rs) = marginalFromJoint rs

  parallel crossing : List Ray
  parallel = (low , (low , 1)) ∷ (high , (high , 1)) ∷ []
  crossing = (low , (high , 1)) ∷ (high , (low , 1)) ∷ []

  sameFirst : firstLow parallel ≡ firstLow crossing
  sameFirst = refl
  sameSecond : secondLow parallel ≡ secondLow crossing
  sameSecond = refl
  differentJoint : jointLow parallel ≡ jointLow crossing → ⊥
  differentJoint ()

  noMarginalOnlyJoint : (g : Nat → Nat → Nat) →
    (∀ rs → g (firstLow rs) (secondLow rs) ≡ jointLow rs) → ⊥
  noMarginalOnlyJoint g law =
    differentJoint (trans (sym (law parallel))
      (trans (cong₂ g sameFirst sameSecond) (law crossing)))
