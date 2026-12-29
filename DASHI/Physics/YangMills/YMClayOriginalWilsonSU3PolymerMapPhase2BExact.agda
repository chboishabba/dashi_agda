module DASHI.Physics.YangMills.YMClayOriginalWilsonSU3PolymerMapPhase2BExact where

------------------------------------------------------------------------
-- PHASE 2B: SAME-OBJECT ORIGINAL-WILSON SU(3) POLYMER MAP
--
-- External source boundary:
--   * Roman Kotecký and David Preiss, "Cluster Expansion for Abstract
--     Polymer Models", Communications in Mathematical Physics 103 (1986),
--     491--498. DOI: 10.1007/BF01211762.
--   * Roberto Fernández and Aldo Procacci, "Cluster Expansion for Abstract
--     Polymer Models. New Bounds from an Old Approach", Communications in
--     Mathematical Physics 274 (2007), 123--140.
--     DOI: 10.1007/s00220-007-0279-2; arXiv:math-ph/0605041.
--
-- Those sources motivate the KP obligation surface only.  The carrier,
-- activity, shared-link incompatibility, and marked partition below are a
-- DASHI reconstruction of the selected original-Wilson modules, not a claim
-- that either paper proves this concrete SU(3) instantiation.  The residual
-- record is intentionally uninhabited here: enumeration, source-independent
-- cluster support, and the uniform KP bound remain separate analytic work.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Nat using (Nat; suc)
open import Data.List.Base using (List; _++_)
open import Data.Vec.Base using (Vec)

open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 1ℝ; _+ℝ_; _*ℝ_)
open import DASHI.Geometry.Gauge.SUNPrimitives using
  (clayYangMillsPromoted; clayYangMillsPromotedIsFalse)
open import DASHI.Physics.YangMills.YMSourceAuthoritySurface using
  (SourceAuthorityDetails; SourceAuthorityId; VerificationStatus; ClaimRole;
   balaban-cmp-095; openTarget; consequence-proof)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Wilson
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicProductHaarExact as Product
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClayOriginalWilsonPhysicalActivityDecompositionExact as Physical
import DASHI.Physics.YangMills.BalabanClayT2PeriodicBlockPolymerCarrierExact as Periodic
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanLiteralTwoWilsonRealMarkedPolymerExpansionExact as Bridge
import DASHI.Physics.Foundations.CMP119AntigravityRealGibbsDensityPositiveExact as Exp

------------------------------------------------------------------------
-- The concrete map.  Its activity is the selected Wilson activity itself;
-- links remain the integration variable and are not hidden in a proxy norm.
------------------------------------------------------------------------

module OriginalWilsonSU3Map
    {Matrix Complex : Set} {linkCount : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory 3 Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (n : Nat) (beta : ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (decode : Vec (SUN.SUNMatrixElement theory) linkCount →
      Wilson.SUNPeriodicLinks theory n)
    (divide : ℝ → ℝ → ℝ)
  where

  open Product.GroupProduct
    (SUN.sunMatrixGroup theory)
    (Trace.matrixWilsonValue traceData)
    (Trace.sunTraceClass traceData)
    exponential n beta oneLink decode divide public

  Carrier : Set
  Carrier = Periodic.PeriodicPolymer n

  Links : Set
  Links = Wilson.GroupPeriodicLinks (SUN.sunMatrixGroup theory) n

  activity : Carrier → Links → ℝ
  activity = Physical.physicalWilsonActivity
    theory traceData exponential n beta oneLink decode divide

  incompatible : Carrier → Carrier → Set
  incompatible = Physical.physicalWilsonIncompatible
    theory traceData exponential n beta oneLink decode divide

  incompatibleSymmetric : ∀ {left right : Carrier} →
    incompatible left right → incompatible right left
  incompatibleSymmetric {left} {right} witness =
    Physical.physicalWilsonIncompatibilitySymmetric
      theory traceData exponential n beta oneLink decode divide
      {left = left} {right = right} witness

  activityAppendFactorization : ∀ (expAdd : ∀ left right →
    Exp.expReal exponential (left +ℝ right)
    ≡ Exp.expReal exponential left *ℝ Exp.expReal exponential right)
    (left right : Carrier) (links : Links) →
    activity (left ++ right) links
    ≡ activity left links *ℝ activity right links
  activityAppendFactorization = Physical.physicalWilsonActivityAppendFactorization
    theory traceData exponential n beta oneLink decode divide

  markedPartition : (Links → ℝ) → (Links → ℝ) → ℝ → ℝ → ℝ
  markedPartition = Product.GroupProduct.periodicProductMarkedPartition
    (SUN.sunMatrixGroup theory)
    (Trace.matrixWilsonValue traceData)
    (Trace.sunTraceClass traceData)
    exponential n beta oneLink decode divide

  markedPartitionIsActualActivityIntegral : ∀ (left right : Links → ℝ)
    (s t : ℝ) →
    markedPartition left right s t
    ≡ periodicProductHaar
      (λ links →
        activity (Torus.elements
          (Torus.periodicTorus4Finite (suc n))) links
        *ℝ ((1ℝ +ℝ s *ℝ left links)
          *ℝ (1ℝ +ℝ t *ℝ right links)))
  markedPartitionIsActualActivityIntegral =
    Physical.physicalWilsonMarkedPartitionIsActivityIntegral
      theory traceData exponential n beta oneLink decode divide

------------------------------------------------------------------------
-- Exact remaining KP obligations for this same object.
--
-- `kpAt` is deliberately an argument: this leaf does not invent a KP data
-- structure whose fields merely repeat the desired conclusion.  Once a
-- consumer supplies its concrete KP interpretation of the map above, these
-- fields identify precisely what still has to be proved.
------------------------------------------------------------------------

record SameObjectKPResidualObligations
    {Observable Source Cluster Volume Polymer : Set}
    (volumeOfCutoff : Nat → Volume)
    (kpAt : Nat → Observable → Observable → Source → Source →
      Bridge.RealKoteckyPreissTwoWeightData Polymer Cluster Volume)
    : Set₂ where
  field
    -- Finite enumeration of the actual cluster carrier at every cutoff and
    -- marked-source choice.
    enumeration : ∀ cutoff left right sourceLeft sourceRight →
      Bridge.EnumeratedRealKPClusterFamily
        (kpAt cutoff left right sourceLeft sourceRight)

    -- The cluster support/list is independent of the two source values on
    -- the common neighbourhood; this is the exact support transport needed
    -- before a marked coefficient can be compared across sources.
    commonClusters : Nat → Observable → Observable → List Cluster
    sourceIndependentClusterSupport :
      ∀ cutoff left right sourceLeft sourceRight →
      Bridge.clusters
        (enumeration cutoff left right sourceLeft sourceRight)
        (volumeOfCutoff cutoff)
      ≡ commonClusters cutoff left right

    -- Uniform KP smallness for the same actual activity/incompatibility,
    -- before any logarithmic expansion is consumed.
    uniformKPBound : ∀ cutoff left right sourceLeft sourceRight →
      Bridge.RealKoteckyPreissTwoWeightCondition
        (kpAt cutoff left right sourceLeft sourceRight)

------------------------------------------------------------------------
-- Typed provenance and promotion boundary.
------------------------------------------------------------------------

originalWilsonSU3MapSource : SourceAuthorityDetails
originalWilsonSU3MapSource = record
  { sourceAuthorityId = balaban-cmp-095
  ; theoremLocator = "original-Wilson physical activity -> KP input; Phase 2B DASHI reconstruction"
  ; claimRole = consequence-proof
  ; verificationStatus = openTarget
  ; noClayPromotion = clayYangMillsPromotedIsFalse
  }

clayYangMillsPromotedRemainsFalse : clayYangMillsPromoted ≡ false
clayYangMillsPromotedRemainsFalse = clayYangMillsPromotedIsFalse
