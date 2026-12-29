module DASHI.Physics.YangMills.BalabanLiteralTwoWilsonRealMarkedPolymerExpansionExact where

------------------------------------------------------------------------
-- Real-valued marked polymer expansion interface (bridge).
--
-- Source provenance (external):
--   * Roman Kotecký and David Preiss,
--     "Cluster Expansion for Abstract Polymer Models",
--     Communications in Mathematical Physics 103 (1986), 491--498.
--     DOI: 10.1007/BF01211762.
--   * Roberto Fernández and Aldo Procacci,
--     "Cluster Expansion for Abstract Polymer Models. New Bounds from an Old
--     Approach", Communications in Mathematical Physics 274 (2007), 123--140.
--     DOI: 10.1007/s00220-007-0279-2; arXiv:math-ph/0605041.
--
-- DASHI reconstruction/extension note:
--   The existing ℚ-specialized consumer
--   `BalabanLiteralTwoWilsonMarkedPolymerExpansionExact` hardcodes ℚ as the
--   scalar carrier.  The selected periodic Wilson source
--   (`YMClayOriginalWilsonPhysicalActivityDecompositionExact`) produces an
--   actual real-valued activity/partition identity in ℝ.  This module is the
--   smallest concrete bridge: a real-valued KP/cluster-expansion interface
--   with the same exact log-partition/list-expansion theorem shape, proved
--   from existing definitions (no postulates, no proxy activity).
--
--   This module does NOT instantiate the physical Wilson source as a KP
--   family.  The first non-derivable fields for such an instantiation are
--   genuine analytic hypotheses (cluster enumeration, KP condition /
--   published KP theorem, and source-derivative calculus/vanishing on the
--   physical common neighbourhood); see
--   `PhysicalWilsonRealKPInstantiationGap` below for exact types/paths.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (cong; trans)

open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; 1ℝ; _+ℝ_; _*ℝ_)

import DASHI.Physics.Foundations.CMP119AntigravityRealGibbsDensityPositiveExact as Exp
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicProductHaarExact as Product
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Variable
import DASHI.Physics.YangMills.YMClayOriginalWilsonPhysicalActivityDecompositionExact as Physical
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanClayT5KoteckyPreissTwoWeightPrimaryExact as KP

------------------------------------------------------------------------
-- Real-valued finite cluster sums (mirror of TwoMark.sumℚ).
------------------------------------------------------------------------

sumℝ : List ℝ → ℝ
sumℝ [] = 0ℝ
sumℝ (x ∷ xs) = x +ℝ sumℝ xs

map : ∀ {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs

------------------------------------------------------------------------
-- Real-valued KP data/conclusion/theorem (ℝ specialization of the
-- scalar-parametric KP interface).
------------------------------------------------------------------------

RealKoteckyPreissTwoWeightData : (Polymer Cluster FiniteVolume : Set) → Set₁
RealKoteckyPreissTwoWeightData Polymer Cluster FiniteVolume =
  KP.KoteckyPreissTwoWeightData Polymer ℝ Cluster FiniteVolume

RealKoteckyPreissTwoWeightCondition :
  ∀ {Polymer Cluster FiniteVolume} →
  RealKoteckyPreissTwoWeightData Polymer Cluster FiniteVolume → Set
RealKoteckyPreissTwoWeightCondition = KP.KoteckyPreissTwoWeightCondition

RealKoteckyPreissTwoWeightConclusion :
  ∀ {Polymer Cluster FiniteVolume} →
  RealKoteckyPreissTwoWeightData Polymer Cluster FiniteVolume → Set₁
RealKoteckyPreissTwoWeightConclusion = KP.KoteckyPreissTwoWeightConclusion

RealPublishedKoteckyPreissTwoWeightTheorem :
  ∀ {Polymer Cluster FiniteVolume} →
  RealKoteckyPreissTwoWeightData Polymer Cluster FiniteVolume → Set₁
RealPublishedKoteckyPreissTwoWeightTheorem = KP.PublishedKoteckyPreissTwoWeightTheorem

------------------------------------------------------------------------
-- Real-valued enumerated cluster family.
------------------------------------------------------------------------

record EnumeratedRealKPClusterFamily
    {Polymer Cluster FiniteVolume : Set}
    (kp : RealKoteckyPreissTwoWeightData Polymer Cluster FiniteVolume)
    : Set₁ where
  field
    clusters : FiniteVolume → List Cluster

    clusterExpansionSumIsEnumeration :
      ∀ volume →
      KP.clusterExpansionSum kp volume
      ≡
      sumℝ (map (KP.clusterFunctional kp) (clusters volume))

open EnumeratedRealKPClusterFamily public

enumeratedRealLogPartitionExpansion :
  ∀ {Polymer Cluster FiniteVolume}
    {kp : RealKoteckyPreissTwoWeightData Polymer Cluster FiniteVolume}
    (enumerated : EnumeratedRealKPClusterFamily kp)
    (conclusion : KP.KoteckyPreissTwoWeightConclusion kp)
    volume →
  KP.logarithm kp (KP.partitionFunction kp volume)
  ≡
  sumℝ (map (KP.clusterFunctional kp) (clusters enumerated volume))
enumeratedRealLogPartitionExpansion {kp = kp} enumerated conclusion volume =
  trans
    (KP.logarithmClusterExpansion conclusion volume)
    (clusterExpansionSumIsEnumeration enumerated volume)

------------------------------------------------------------------------
-- Real-valued source-parameterized two-Wilson KP family.
------------------------------------------------------------------------

record TwoWilsonSourceParameterizedRealKP
    (Observable Source Polymer Cluster Volume : Set) : Set₂ where
  field
    volumeOfCutoff : Nat → Volume

    kpAt :
      Nat → Observable → Observable → Source → Source →
      RealKoteckyPreissTwoWeightData Polymer Cluster Volume

    enumeratedAt :
      ∀ cutoff left right sourceLeft sourceRight →
      EnumeratedRealKPClusterFamily
        (kpAt cutoff left right sourceLeft sourceRight)

    publishedAt :
      ∀ cutoff left right sourceLeft sourceRight →
      RealPublishedKoteckyPreissTwoWeightTheorem
        (kpAt cutoff left right sourceLeft sourceRight)

    conditionAt :
      ∀ cutoff left right sourceLeft sourceRight →
      RealKoteckyPreissTwoWeightCondition
        (kpAt cutoff left right sourceLeft sourceRight)

    commonClusters :
      Nat → Observable → Observable → List Cluster

    clusterEnumerationSameAcrossSources :
      ∀ cutoff left right sourceLeft sourceRight →
      clusters
        (enumeratedAt cutoff left right sourceLeft sourceRight)
        (volumeOfCutoff cutoff)
      ≡ commonClusters cutoff left right

    touchesLeft touchesRight :
      Nat → Observable → Observable → Cluster → Bool

    clusterFunctionalMissingLeftIndependent :
      ∀ cutoff left right cluster →
      touchesLeft cutoff left right cluster ≡ false →
      ∀ sourceLeft₁ sourceLeft₂ sourceRight →
      KP.clusterFunctional
        (kpAt cutoff left right sourceLeft₁ sourceRight)
        cluster
      ≡
      KP.clusterFunctional
        (kpAt cutoff left right sourceLeft₂ sourceRight)
        cluster

    clusterFunctionalMissingRightIndependent :
      ∀ cutoff left right cluster →
      touchesRight cutoff left right cluster ≡ false →
      ∀ sourceLeft sourceRight₁ sourceRight₂ →
      KP.clusterFunctional
        (kpAt cutoff left right sourceLeft sourceRight₁)
        cluster
      ≡
      KP.clusterFunctional
        (kpAt cutoff left right sourceLeft sourceRight₂)
        cluster

open TwoWilsonSourceParameterizedRealKP public

markedLogPartition :
  ∀ {Observable Source Polymer Cluster Volume} →
  TwoWilsonSourceParameterizedRealKP Observable Source Polymer Cluster Volume →
  Nat → Observable → Observable → Source → Source → ℝ
markedLogPartition family cutoff left right sourceLeft sourceRight =
  let kp = kpAt family cutoff left right sourceLeft sourceRight in
  KP.logarithm kp
    (KP.partitionFunction kp (volumeOfCutoff family cutoff))

markedClusterTerm :
  ∀ {Observable Source Polymer Cluster Volume} →
  TwoWilsonSourceParameterizedRealKP Observable Source Polymer Cluster Volume →
  Nat → Observable → Observable → Cluster → Source → Source → ℝ
markedClusterTerm family cutoff left right cluster sourceLeft sourceRight =
  KP.clusterFunctional
    (kpAt family cutoff left right sourceLeft sourceRight)
    cluster

pointwiseMarkedKPConclusion :
  ∀ {Observable Source Polymer Cluster Volume}
    (family :
      TwoWilsonSourceParameterizedRealKP
        Observable Source Polymer Cluster Volume)
    cutoff left right sourceLeft sourceRight →
  RealKoteckyPreissTwoWeightConclusion
    (kpAt family cutoff left right sourceLeft sourceRight)
pointwiseMarkedKPConclusion family cutoff left right sourceLeft sourceRight =
  KP.conclusionFromCondition
    (publishedAt family cutoff left right sourceLeft sourceRight)
    (conditionAt family cutoff left right sourceLeft sourceRight)

-- The named-consumer theorem shape, specialized to ℝ.
markedLogPartitionExpansionExact :
  ∀ {Observable Source Polymer Cluster Volume}
    (family :
      TwoWilsonSourceParameterizedRealKP
        Observable Source Polymer Cluster Volume)
    cutoff left right sourceLeft sourceRight →
  markedLogPartition family cutoff left right sourceLeft sourceRight
  ≡
  sumℝ
    (map
      (λ cluster →
        markedClusterTerm family cutoff left right cluster sourceLeft sourceRight)
      (commonClusters family cutoff left right))
markedLogPartitionExpansionExact family cutoff left right sourceLeft sourceRight =
  let
    kp = kpAt family cutoff left right sourceLeft sourceRight
    enumerated = enumeratedAt family cutoff left right sourceLeft sourceRight
    conclusion =
      pointwiseMarkedKPConclusion
        family cutoff left right sourceLeft sourceRight

    sourceExpansion =
      enumeratedRealLogPartitionExpansion
        enumerated conclusion (volumeOfCutoff family cutoff)

    clustersEqual =
      clusterEnumerationSameAcrossSources
        family cutoff left right sourceLeft sourceRight
  in
  trans sourceExpansion
    (cong
      (λ clusters →
        sumℝ
          (map
            (λ cluster →
              markedClusterTerm family cutoff left right cluster
                sourceLeft sourceRight)
            clusters))
      clustersEqual)

------------------------------------------------------------------------
-- Physical Wilson partition input (from the decomposition owner).
--
-- This is the concrete, source-attributed left-hand side that a real KP
-- family would have to expand: the actual periodic-product Haar marked
-- partition whose density is the actual complete Wilson activity.
------------------------------------------------------------------------

module PhysicalPartitionInput
    {Matrix Complex : Set} {N linkCount : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (n : Nat) (beta : ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (decode :
      Vec (SUN.SUNMatrixElement theory) linkCount →
      Variable.SUNPeriodicLinks theory n)
    (divide : ℝ → ℝ → ℝ)
  where

  open Product.GroupProduct
    (SUN.sunMatrixGroup theory)
    (Trace.matrixWilsonValue traceData)
    (Trace.sunTraceClass traceData)
    exponential n beta oneLink decode divide public

  physicalWilsonActivity =
    Physical.physicalWilsonActivity
      theory traceData exponential n beta oneLink decode divide

  physicalWilsonIncompatible =
    Physical.physicalWilsonIncompatible
      theory traceData exponential n beta oneLink decode divide

  physicalWilsonIncompatibilitySymmetric =
    Physical.physicalWilsonIncompatibilitySymmetric
      theory traceData exponential n beta oneLink decode divide

  physicalWilsonActivityAppendFactorization =
    Physical.physicalWilsonActivityAppendFactorization
      theory traceData exponential n beta oneLink decode divide

  -- The exact real partition object required as the log-partition input.
  physicalMarkedPartition :
    (Variable.GroupPeriodicLinks (SUN.sunMatrixGroup theory) n → ℝ) →
    (Variable.GroupPeriodicLinks (SUN.sunMatrixGroup theory) n → ℝ) →
    ℝ → ℝ → ℝ
  physicalMarkedPartition = periodicProductMarkedPartition

  -- Same object identity: the marked partition is the Haar integral of the
  -- actual complete Wilson activity times the two Wilson marks.
  physicalMarkedPartitionIsActualWilsonActivityIntegral =
    Physical.physicalWilsonMarkedPartitionIsActivityIntegral
      theory traceData exponential n beta oneLink decode divide

------------------------------------------------------------------------
-- Exact gap to a physical instantiation (no weakening / no postulate).
--
-- To instantiate `TwoWilsonSourceParameterizedRealKP` with the physical
-- periodic Wilson source, a caller must additionally supply the genuine
-- analytic/cluster-expansion hypotheses below.  These are NOT derivable
-- from the existing decomposition definitions alone: the decomposition
-- provides the activity/incompatibility/marked-partition identity, while
-- KP requires a proved cluster expansion + condition for that same object.
------------------------------------------------------------------------

record PhysicalWilsonRealKPInstantiationGap
    {Observable Source Cluster Volume : Set}
    {Polymer : Set}
    (volumeOfCutoff : Nat → Volume)
    (kpAt :
      Nat → Observable → Observable → Source → Source →
      RealKoteckyPreissTwoWeightData Polymer Cluster Volume)
    : Set₂ where
  field
    -- Analytic hypothesis: published KP theorem for the physical polymer gas.
    publishedAt :
      ∀ cutoff left right sourceLeft sourceRight →
      RealPublishedKoteckyPreissTwoWeightTheorem
        (kpAt cutoff left right sourceLeft sourceRight)

    -- Analytic hypothesis: KP smallness/condition for the physical activity.
    conditionAt :
      ∀ cutoff left right sourceLeft sourceRight →
      RealKoteckyPreissTwoWeightCondition
        (kpAt cutoff left right sourceLeft sourceRight)

    -- Enumeration hypothesis: finite cluster carrier for the same physical gas.
    enumeratedAt :
      ∀ cutoff left right sourceLeft sourceRight →
      EnumeratedRealKPClusterFamily
        (kpAt cutoff left right sourceLeft sourceRight)

    -- Source-neighbourhood/regularity hypothesis: common-cluster stability
    -- and missing-mark independence needed by the marked differentiation step.
    commonClusters : Nat → Observable → Observable → List Cluster
    clusterEnumerationSameAcrossSources :
      ∀ cutoff left right sourceLeft sourceRight →
      clusters
        (enumeratedAt cutoff left right sourceLeft sourceRight)
        (volumeOfCutoff cutoff)
      ≡ commonClusters cutoff left right
