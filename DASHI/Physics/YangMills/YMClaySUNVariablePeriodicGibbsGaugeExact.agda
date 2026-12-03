module DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact where

------------------------------------------------------------------------
-- ALL FINITE PERIODIC 4D SIZES: ORIGINAL SU(N) WILSON/GIBBS GAUGE THEOREM
--
-- R443/R445 max-cut: the earlier n=3 fixed side-four matrix-SUN action
-- does not describe a changing-cutoff family. The ORIGINAL native Balaban
-- PeriodicBondField n, finite enumeration, six positive planes, native
-- oriented-link gauge cancellation and SU(N) trace class function already
-- work FOR EVERY n. This module instantiates them at every n, with a
-- literal exact finite sum over all periodic sites and all six planes.
--
-- This is NOT a continuum measure: at each n the continuous product-Haar
-- functional, physical beta(a), moments, cutoff compatibility and UV/IR
-- convergence still require real mathematical producers.
--
-- Sources: Wilson (1974), DOI 10.1103/PhysRevD.10.2445;
-- Balaban (1985), CMP 98 DOI 10.1007/BF01211042, CMP 99
-- DOI 10.1007/BF01466594; originals own the group/geometry.
-- DASHI contributes the exact real matrix-link n-parametric wiring.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; -ℝ_; _<ℝ_)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieLatticeGauge as Gauge
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanClayT2PeriodicBlockPolymerCarrierExact as Periodic
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicOrientedLinkCovarianceExact as Covariance
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicCoordinateClosureExact as Geometry
import DASHI.Physics.YangMills.BalabanClayGate4LiteralPeriodicPlaquetteWitnessExact as Plaquette
import DASHI.Physics.YangMills.YMClaySUNPeriodicWilsonDensityCoreExact as Density
import DASHI.Physics.YangMills.YMClaySide4C3CoreExact as Side4
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical

realSumMap :
  ∀ {A : Set} (values : List A) (f : A → ℝ) → ℝ
realSumMap [] f = 0ℝ
realSumMap (value ∷ values) f = f value +ℝ realSumMap values f

realSumMapCong :
  ∀ {A : Set} (values : List A) {f g : A → ℝ} →
    (∀ value → f value ≡ g value) →
    realSumMap values f ≡ realSumMap values g
realSumMapCong [] equality = refl
realSumMapCong (value ∷ values) equality =
  cong₂ _+ℝ_ (equality value) (realSumMapCong values equality)

-- The same native finite action for any actual group and its class function.
GroupPeriodicLinks :
  ∀ {Carrier : Set}
    (groupHere : Core.Group Carrier) →
    Nat → Set
GroupPeriodicLinks {Carrier = Carrier} groupHere n =
  Bond.PeriodicBondField n (Carrier)

GroupPeriodicGauge :
  ∀ {Carrier : Set}
    (groupHere : Core.Group Carrier) →
    Nat → Set
GroupPeriodicGauge {Carrier = Carrier} groupHere n =
  Bond.PeriodicSiteGauge n (Carrier)

periodicGroupRealization :
  ∀ {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (n : Nat)
    (links : GroupPeriodicLinks groupHere n)
    (gamma : GroupPeriodicGauge groupHere n) →
  Bond.PeriodicBondGaugeRealization n
    (Carrier) (Density.periodicGroupLinkGroup groupHere)
periodicGroupRealization groupHere n links gamma =
  Covariance.literalPeriodicBondGaugeRealization
    (Density.periodicGroupLinkGroup groupHere)
    (Geometry.periodicStepInverseLaws n)
    links gamma

periodicGroupGaugeTransform :
  ∀ {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (n : Nat) →
  GroupPeriodicLinks groupHere n →
  GroupPeriodicGauge groupHere n →
  GroupPeriodicLinks groupHere n
periodicGroupGaugeTransform groupHere n links gamma =
  Bond.transformedBond (periodicGroupRealization groupHere n links gamma)

periodicGroupPositivePlaquette :
  ∀ {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (n : Nat)
    (links : GroupPeriodicLinks groupHere n) →
  Plaquette.PeriodicPlaquette n → Carrier
periodicGroupPositivePlaquette groupHere n links p =
  Bond.plaquetteHolonomyFromBonds
    (periodicGroupRealization groupHere n links (λ _ → Core.identity groupHere))
    p

periodicGroupPositivePlaquetteGaugeTrace :
  ∀ {Carrier Scalar : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → Scalar)
    (classValue : Gauge.ClassFunction groupHere value)
    (n : Nat)
    (links : GroupPeriodicLinks groupHere n)
    (gamma : GroupPeriodicGauge groupHere n)
    (p : Plaquette.PeriodicPlaquette n) →
  value
    (periodicGroupPositivePlaquette groupHere n
      (periodicGroupGaugeTransform groupHere n links gamma) p)
  ≡ value
      (periodicGroupPositivePlaquette groupHere n links p)
periodicGroupPositivePlaquetteGaugeTrace
    groupHere value classValue n links gamma p =
  trans
    (cong (value)
      (Bond.plaquetteGaugeCancellation
        (Geometry.periodicPlaquetteClosure n)
        (periodicGroupRealization groupHere n links gamma) p))
    (Gauge.conjugationInvariant classValue
      (gamma (Torus.first p))
      (periodicGroupPositivePlaquette groupHere n links p))

periodicGroupSixDeficit :
  ∀ {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (n : Nat) →
  GroupPeriodicLinks groupHere n → ℝ
periodicGroupSixDeficit groupHere value classValue n links =
  realSumMap
    (Torus.elements (Torus.periodicTorus4Finite (suc n)))
    (λ site →
      realSumMap (Plaquette.ownedPeriodicPlaquettes site)
        (λ p → 1ℝ -ℝ
          value
            (periodicGroupPositivePlaquette groupHere n links p)))

periodicGroupSixDeficitGaugeInvariant :
  ∀ {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (n : Nat)
    (links : GroupPeriodicLinks groupHere n)
    (gamma : GroupPeriodicGauge groupHere n) →
  periodicGroupSixDeficit groupHere value classValue n
    (periodicGroupGaugeTransform groupHere n links gamma)
  ≡ periodicGroupSixDeficit groupHere value classValue n links
periodicGroupSixDeficitGaugeInvariant groupHere value classValue n links gamma =
  realSumMapCong
    (Torus.elements (Torus.periodicTorus4Finite (suc n)))
    (λ site →
      realSumMapCong (Plaquette.ownedPeriodicPlaquettes site)
        (λ p → cong (λ x → 1ℝ -ℝ x)
          (periodicGroupPositivePlaquetteGaugeTrace
            groupHere value classValue n links gamma p)))

periodicGroupWilsonAction :
  ∀ {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (n : Nat) (beta : ℝ) →
  GroupPeriodicLinks groupHere n → ℝ
periodicGroupWilsonAction groupHere value classValue n beta links =
  beta *ℝ periodicGroupSixDeficit groupHere value classValue n links

periodicGroupWilsonActionGaugeInvariant :
  ∀ {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (n : Nat) (beta : ℝ)
    (links : GroupPeriodicLinks groupHere n)
    (gamma : GroupPeriodicGauge groupHere n) →
  periodicGroupWilsonAction groupHere value classValue n beta
    (periodicGroupGaugeTransform groupHere n links gamma)
  ≡ periodicGroupWilsonAction groupHere value classValue n beta links
periodicGroupWilsonActionGaugeInvariant groupHere value classValue n beta links gamma =
  cong (beta *ℝ_)
    (periodicGroupSixDeficitGaugeInvariant groupHere value classValue n links gamma)

periodicGroupGibbsDensity :
  ∀ {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (exponential : Exp.StrictPositiveRealExponential)
    (n : Nat) (beta : ℝ) →
  GroupPeriodicLinks groupHere n → ℝ
periodicGroupGibbsDensity groupHere value classValue exponential n beta links =
  Exp.expReal exponential
    (-ℝ periodicGroupWilsonAction groupHere value classValue n beta links)

periodicGroupGibbsDensityGaugeInvariant :
  ∀ {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (exponential : Exp.StrictPositiveRealExponential)
    (n : Nat) (beta : ℝ)
    (links : GroupPeriodicLinks groupHere n)
    (gamma : GroupPeriodicGauge groupHere n) →
  periodicGroupGibbsDensity groupHere value classValue exponential n beta
    (periodicGroupGaugeTransform groupHere n links gamma)
  ≡ periodicGroupGibbsDensity groupHere value classValue exponential n beta links
periodicGroupGibbsDensityGaugeInvariant
    groupHere value classValue exponential n beta links gamma =
  cong (λ action → Exp.expReal exponential (-ℝ action))
    (periodicGroupWilsonActionGaugeInvariant
      groupHere value classValue n beta links gamma)

-- Selected physical n-dependent finite measure constructor. The Haar
-- integral remains an explicit *per-n physical input*, not counting
-- rational points or assuming arbitrary selected measures are Haar.
periodicGroupFiniteGibbsMeasure :
  ∀ {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (exponential : Exp.StrictPositiveRealExponential)
    (n : Nat) (beta : ℝ)
    (productHaar : (GroupPeriodicLinks groupHere n → ℝ) → ℝ)
    (divide : ℝ → ℝ → ℝ) →
  Physical.PhysicalFiniteYMMeasure (GroupPeriodicLinks groupHere n) ℝ
periodicGroupFiniteGibbsMeasure groupHere value classValue exponential n beta productHaar divide =
  Physical.physicalFiniteMeasure
    (periodicGroupGibbsDensity groupHere value classValue exponential n beta)
    productHaar
    _*ℝ_
    divide
    (productHaar (periodicGroupGibbsDensity groupHere value classValue exponential n beta))

SUNPeriodicLinks :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex) →
    Nat → Set
SUNPeriodicLinks theory n =
  GroupPeriodicLinks (SUN.sunMatrixGroup theory) n


SUNPeriodicGauge :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex) →
    Nat → Set
SUNPeriodicGauge theory n =
  GroupPeriodicGauge (SUN.sunMatrixGroup theory) n


periodicSUNRealization :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (n : Nat)
    (links : SUNPeriodicLinks theory n)
    (gamma : SUNPeriodicGauge theory n) →
  Bond.PeriodicBondGaugeRealization n
    (SUN.SUNMatrixElement theory) (Density.periodicSUNLinkGroup theory)
periodicSUNRealization theory n links gamma =
  periodicGroupRealization (SUN.sunMatrixGroup theory) n links gamma


periodicSUNGaugeTransform :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (n : Nat) →
  SUNPeriodicLinks theory n →
  SUNPeriodicGauge theory n →
  SUNPeriodicLinks theory n
periodicSUNGaugeTransform theory n links gamma =
  periodicGroupGaugeTransform (SUN.sunMatrixGroup theory) n links gamma


periodicSUNPositivePlaquette :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (n : Nat)
    (links : SUNPeriodicLinks theory n) →
  Plaquette.PeriodicPlaquette n → SUN.SUNMatrixElement theory
periodicSUNPositivePlaquette theory n links p =
  periodicGroupPositivePlaquette (SUN.sunMatrixGroup theory) n links p


periodicSUNPositivePlaquetteGaugeTrace :
  ∀ {Matrix Complex Scalar : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = Scalar} theory)
    (n : Nat)
    (links : SUNPeriodicLinks theory n)
    (gamma : SUNPeriodicGauge theory n)
    (p : Plaquette.PeriodicPlaquette n) →
  Trace.matrixWilsonValue traceData
    (periodicSUNPositivePlaquette theory n
      (periodicSUNGaugeTransform theory n links gamma) p)
  ≡ Trace.matrixWilsonValue traceData
      (periodicSUNPositivePlaquette theory n links p)
periodicSUNPositivePlaquetteGaugeTrace theory traceData n links gamma p =
  periodicGroupPositivePlaquetteGaugeTrace (SUN.sunMatrixGroup theory) (Trace.matrixWilsonValue traceData) (Trace.sunTraceClass traceData) n links gamma p


-- Original canonical all-site enumeration; changing n changes the
-- ACTUAL physical lattice and #links, not just beta at side four.
periodicSUNSites :
  (n : Nat) → Torus.FiniteEnumeration
    (Torus.periodicTorus4Definition (suc n))
periodicSUNSites n = Torus.periodicTorus4Finite (suc n)

periodicSUNSixDeficit :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (n : Nat) →
  SUNPeriodicLinks theory n → ℝ
periodicSUNSixDeficit theory traceData n links =
  periodicGroupSixDeficit (SUN.sunMatrixGroup theory) (Trace.matrixWilsonValue traceData) (Trace.sunTraceClass traceData) n links


periodicSUNSixDeficitGaugeInvariant :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (n : Nat)
    (links : SUNPeriodicLinks theory n)
    (gamma : SUNPeriodicGauge theory n) →
  periodicSUNSixDeficit theory traceData n
    (periodicSUNGaugeTransform theory n links gamma)
  ≡ periodicSUNSixDeficit theory traceData n links
periodicSUNSixDeficitGaugeInvariant theory traceData n links gamma =
  periodicGroupSixDeficitGaugeInvariant (SUN.sunMatrixGroup theory) (Trace.matrixWilsonValue traceData) (Trace.sunTraceClass traceData) n links gamma


periodicSUNWilsonAction :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (n : Nat) (beta : ℝ) →
  SUNPeriodicLinks theory n → ℝ
periodicSUNWilsonAction theory traceData n beta links =
  periodicGroupWilsonAction (SUN.sunMatrixGroup theory) (Trace.matrixWilsonValue traceData) (Trace.sunTraceClass traceData) n beta links


periodicSUNWilsonActionGaugeInvariant :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (n : Nat) (beta : ℝ)
    (links : SUNPeriodicLinks theory n)
    (gamma : SUNPeriodicGauge theory n) →
  periodicSUNWilsonAction theory traceData n beta
    (periodicSUNGaugeTransform theory n links gamma)
  ≡ periodicSUNWilsonAction theory traceData n beta links
periodicSUNWilsonActionGaugeInvariant theory traceData n beta links gamma =
  periodicGroupWilsonActionGaugeInvariant (SUN.sunMatrixGroup theory) (Trace.matrixWilsonValue traceData) (Trace.sunTraceClass traceData) n beta links gamma


periodicSUNGibbsDensity :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (n : Nat) (beta : ℝ) →
  SUNPeriodicLinks theory n → ℝ
periodicSUNGibbsDensity theory traceData exponential n beta links =
  periodicGroupGibbsDensity (SUN.sunMatrixGroup theory) (Trace.matrixWilsonValue traceData) (Trace.sunTraceClass traceData) exponential n beta links


periodicSUNGibbsDensityGaugeInvariant :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (n : Nat) (beta : ℝ)
    (links : SUNPeriodicLinks theory n)
    (gamma : SUNPeriodicGauge theory n) →
  periodicSUNGibbsDensity theory traceData exponential n beta
    (periodicSUNGaugeTransform theory n links gamma)
  ≡ periodicSUNGibbsDensity theory traceData exponential n beta links
periodicSUNGibbsDensityGaugeInvariant theory traceData exponential n beta links gamma =
  periodicGroupGibbsDensityGaugeInvariant (SUN.sunMatrixGroup theory) (Trace.matrixWilsonValue traceData) (Trace.sunTraceClass traceData) exponential n beta links gamma


-- Selected physical n-dependent finite measure constructor. The Haar
-- integral remains an explicit *per-n physical input*, not counting
-- rational points or assuming arbitrary selected measures are Haar.
periodicSUNFiniteGibbsMeasure :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (n : Nat) (beta : ℝ)
    (productHaar : (SUNPeriodicLinks theory n → ℝ) → ℝ)
    (divide : ℝ → ℝ → ℝ) →
  Physical.PhysicalFiniteYMMeasure (SUNPeriodicLinks theory n) ℝ
periodicSUNFiniteGibbsMeasure theory traceData exponential n beta productHaar divide =
  periodicGroupFiniteGibbsMeasure (SUN.sunMatrixGroup theory) (Trace.matrixWilsonValue traceData) (Trace.sunTraceClass traceData) exponential n beta productHaar divide




------------------------------------------------------------------------
-- Fixed n=3 is the ACTUAL old side-four native signed plaquette object.
-- This is a local same-holonomy equation; global-sum reassociation and
-- physical UV compatibility must not be inferred from it without proof.
------------------------------------------------------------------------

sideFourPlaquetteSameNativeHolonomy :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (links : Density.SUNPeriodicLinks theory Side4.three)
    (p : Plaquette.PeriodicPlaquette Side4.three) →
  periodicSUNPositivePlaquette theory Side4.three links p
  ≡ Density.periodicSUNPositivePlaquette theory Side4.three links p
sideFourPlaquetteSameNativeHolonomy theory links p = refl

sideFourPlaquetteSameNativeWilsonTrace :
  ∀ {Matrix Complex Scalar : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = Scalar} theory)
    (links : Density.SUNPeriodicLinks theory Side4.three)
    (p : Plaquette.PeriodicPlaquette Side4.three) →
  Trace.matrixWilsonValue traceData
    (periodicSUNPositivePlaquette theory Side4.three links p)
  ≡ Trace.matrixWilsonValue traceData
    (Density.periodicSUNPositivePlaquette theory Side4.three links p)
sideFourPlaquetteSameNativeWilsonTrace theory traceData links p =
  cong (Trace.matrixWilsonValue traceData)
    (sideFourPlaquetteSameNativeHolonomy theory links p)
