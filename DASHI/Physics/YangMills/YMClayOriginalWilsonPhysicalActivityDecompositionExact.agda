module DASHI.Physics.YangMills.YMClayOriginalWilsonPhysicalActivityDecompositionExact where

------------------------------------------------------------------------
-- ACTUAL WILSON ACTIVITY DECOMPOSITION INPUT TO THE KP CONSUMER
--
-- The KP consumer ultimately requires the source-dependent partition identity
--
--   log Z(s,t) = sum_Y Phi_Y(s,t),
--
-- followed by the mixed marked coefficient identity.  This owner assembles
-- only the physical left-hand partition input from the selected Wilson source:
-- the actual polymer activity, the actual shared-link incompatibility, its
-- action/product factorization, and the literal two-mark activity integral.
-- It does not assert the logarithmic KP expansion or its localization bounds.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Nat using (Nat; suc)
open import Data.Vec.Base using (Vec)
open import Data.List.Base using (_++_)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 1ℝ; _+ℝ_; _*ℝ_)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Wilson
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicProductHaarExact as Product
import DASHI.Physics.YangMills.BalabanClayT2PeriodicBlockPolymerCarrierExact as Periodic
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bianchi
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.Foundations.CMP119AntigravityRealGibbsDensityPositiveExact as Exp

module _
    {Matrix Complex : Set} {N linkCount : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (n : Nat) (beta : ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (decode :
      Vec (SUN.SUNMatrixElement theory) linkCount →
      Wilson.SUNPeriodicLinks theory n)
    (divide : ℝ → ℝ → ℝ)
  where

  open Product.GroupProduct
    (SUN.sunMatrixGroup theory)
    (Trace.matrixWilsonValue traceData)
    (Trace.sunTraceClass traceData)
    exponential n beta oneLink decode divide public

  -- The exact physical activity used by the partition identity.
  physicalWilsonActivity :
    Periodic.PeriodicPolymer n →
    Wilson.GroupPeriodicLinks (SUN.sunMatrixGroup theory) n → ℝ
  physicalWilsonActivity =
    Wilson.periodicGroupWilsonPolymerActivity
      (SUN.sunMatrixGroup theory)
      (Trace.matrixWilsonValue traceData)
      (Trace.sunTraceClass traceData)
      exponential n beta

  -- The physical incompatibility relation is shared positive-bond support,
  -- not an abstract relation chosen after the activity was defined.
  physicalWilsonIncompatible :
    Periodic.PeriodicPolymer n →
    Periodic.PeriodicPolymer n → Set
  physicalWilsonIncompatible = Bianchi.WilsonPolymerPositiveBondIncompatible

  physicalWilsonIncompatibilitySymmetric :
    ∀ {left right : Periodic.PeriodicPolymer n} →
    physicalWilsonIncompatible left right →
    physicalWilsonIncompatible right left
  physicalWilsonIncompatibilitySymmetric {left} {right} witness =
    Bianchi.wilsonPolymerPositiveBondIncompatibilitySymmetric
      {left = left} {right = right} witness

  physicalWilsonActivityAppendFactorization :
    ∀ (expAdd : ∀ left right →
      Exp.expReal exponential (left +ℝ right)
      ≡ Exp.expReal exponential left *ℝ Exp.expReal exponential right)
      (left right : Periodic.PeriodicPolymer n)
      (links : Wilson.GroupPeriodicLinks (SUN.sunMatrixGroup theory) n) →
    physicalWilsonActivity (left ++ right) links
    ≡ physicalWilsonActivity left links *ℝ physicalWilsonActivity right links
  physicalWilsonActivityAppendFactorization expAdd left right links =
    Wilson.periodicGroupWilsonPolymerActivityAppendIsProduct
      (SUN.sunMatrixGroup theory)
      (Trace.matrixWilsonValue traceData)
      (Trace.sunTraceClass traceData)
      exponential expAdd n beta left right links

  -- The marked integral identity is the actual partition input to any later
  -- KP source.  The same activity, not a proxy, multiplies the two physical
  -- Wilson marks.
  physicalWilsonMarkedPartitionIsActivityIntegral :
    ∀ (left right : Wilson.GroupPeriodicLinks
        (SUN.sunMatrixGroup theory) n → ℝ) (s t : ℝ) →
    periodicProductMarkedPartition left right s t
    ≡ periodicProductHaar
        (λ links →
          physicalWilsonActivity
            (Torus.elements
              (Torus.periodicTorus4Finite (suc n))) links
          *ℝ
          ((1ℝ +ℝ s *ℝ left links)
            *ℝ (1ℝ +ℝ t *ℝ right links)))
  physicalWilsonMarkedPartitionIsActivityIntegral left right s t =
    periodicProductMarkedPartitionIsCompleteWilsonActivityIntegral
      left right s t

