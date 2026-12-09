module DASHI.Physics.YangMills.YMClaySUNVariablePhysicalCutoffFamilyExact where

------------------------------------------------------------------------
-- R443 -> R445: DEPENDENT PHYSICAL FAMILY ON THE ACTUAL CHANGING 4-TORUS.
--
-- This module deliberately does NOT use SUNOriginalWilsonFiniteFamily:
-- that older owner's cutoff parameter only changes beta at fixed side four.
-- Here every n has (n+1)^4 original sites and 4*(n+1)^4 positive links.
--
-- Reuses (i) the actual all-size six-positive-plane Wilson action,
-- (ii) the original-bond finite decoder from canonical enumeration,
-- (iii) a single chosen one-link Haar and its bilateral laws, and
-- (iv) the source-written all-size product measure and gauge proofs.
-- The same Haar functional is used at every finite cutoff; beta may vary.
--
-- Mathematical limits: no relation a(n), physical volume L(n), beta(a),
-- cross-cutoff coarsening, continuum tightness or OS mass gap is proved.
-- This is a finite *dependent family*, NOT a common infinite-volume
-- measure. RealAnalysisAxioms is an explicit postulated boundary, so this
-- interface is NOT declared golden --safe and has NO kernel receipt yet.
--
-- Credits: Wilson lattice action, Haar/Fubini, Balaban RG;
-- original DASHI source and finite-codec theorem owners.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; trans)
open import Data.Product.Base using (_×_; _,_)
open import Agda.Builtin.Nat using (Nat; suc; _*_)
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ; 0ℝ; 1ℝ; _<ℝ_; _≤ℝ_; _*ℝ_; _/ℝ_; absℝ; ≤ℝ-antisym; ≤ℝ-refl; ≤ℝ-trans; divℝ-nonnegative; divℝ-nonpositive)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieLatticeGauge as Gauge
import DASHI.Physics.YangMills.YMClaySUNConcreteUnitaryTraceBridgeExact as Character
import DASHI.Physics.YangMills.YMClaySUNConcreteUnitaryTraceRangeExact as Matrix
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceCoreExact as TraceCore
import DASHI.Physics.YangMills.BalabanClayGate4LiteralPeriodicPlaquetteWitnessExact as Plaquette
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Variable
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicProductHaarExact as VariableHaar
import DASHI.Physics.YangMills.YMClaySUNConstructedPeriodicGaugeCodecExact as Constructed
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Product
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as Ordered
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.YangMillsPhysicalFiniteMeasureCylinderAlgebraExact as Finite

module GroupFamily
    {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Product.OneLinkProductHaar Carrier)
    (bilateral : Bilateral.OneLinkGroupBilateralHaar groupHere oneLink)
    (divide : ℝ → ℝ → ℝ)
  where

  finiteCutoffLinks : Nat → Nat
  finiteCutoffLinks n = Codec.originalPositiveBondCount (suc n)

  linksAt : Nat → Set
  linksAt n = Variable.GroupPeriodicLinks groupHere n

  gaugeAt : Nat → Set
  gaugeAt n = Variable.GroupPeriodicGauge groupHere n

  physicalFiniteCutoffMeasure :
    (n : Nat) → Physical.PhysicalFiniteYMMeasure (linksAt n) ℝ
  physicalFiniteCutoffMeasure n =
    Constructed.GroupCodec.actualPeriodicProductMeasure
      groupHere value classValue exponential n (beta n) oneLink bilateral divide

  -- The size count is tied to the original bond-list enumeration; it
  -- cannot be supplied as a floating external cardinality.
  finiteCutoffLinkCountFormula :
    ∀ n →
    finiteCutoffLinks n
    ≡ (((suc n * suc n) * (suc n * suc n)) * 4)
  finiteCutoffLinkCountFormula n =
    Codec.originalPositiveBondCountFormula (suc n)

  physicalFiniteDensitySameWilson :
    ∀ n links →
    Physical.density (physicalFiniteCutoffMeasure n) links
    ≡
    Variable.periodicGroupGibbsDensity
      groupHere value classValue exponential n (beta n) links
  physicalFiniteDensitySameWilson n links = refl

  physicalFinitePartitionSameWilson :
    ∀ n →
    Physical.partitionFunction (physicalFiniteCutoffMeasure n)
    ≡
    VariableHaar.GroupProduct.periodicProductHaar
      groupHere value classValue exponential n (beta n)
      oneLink (Codec.decodeOriginalBonds (suc n)) divide
      (Variable.periodicGroupGibbsDensity
        groupHere value classValue exponential n (beta n))
  physicalFinitePartitionSameWilson n = refl

  physicalFinitePartitionPositive :
    (strict : Ordered.OneLinkStrictlyPositiveIntegration oneLink) →
    ∀ n →
    0ℝ <ℝ Physical.partitionFunction (physicalFiniteCutoffMeasure n)
  physicalFinitePartitionPositive strict n =
    Constructed.GroupCodec.actualPeriodicPartitionPositive
      groupHere value classValue exponential n (beta n)
      oneLink bilateral divide strict

  -- This is the literal ORIGINAL six-plane source, not an unrelated
  -- gauge-invariant observable selected from another finite model.
  physicalSixDeficitGaugeExpectation :
    ∀ n (gamma : gaugeAt n) →
    Physical.normalizedExpectation (physicalFiniteCutoffMeasure n)
      (λ links →
        Variable.periodicGroupSixDeficit groupHere value classValue n
          (Variable.periodicGroupGaugeTransform groupHere n links gamma))
    ≡
    Physical.normalizedExpectation (physicalFiniteCutoffMeasure n)
      (Variable.periodicGroupSixDeficit groupHere value classValue n)
  physicalSixDeficitGaugeExpectation n gamma =
    Constructed.GroupCodec.actualSixDeficitGaugeNormalized
      groupHere value classValue exponential n (beta n)
      oneLink bilateral divide gamma

  -- The original β(n) SU(N) Wilson action and its Gibbs density are the
  -- same physical finite source at each size, by definitional reduction.
  physicalWilsonActionAt : (n : Nat) → linksAt n → ℝ
  physicalWilsonActionAt n =
    Variable.periodicGroupWilsonAction groupHere value classValue n (beta n)

  physicalWilsonActionGauge :
    ∀ n (links : linksAt n) (gamma : gaugeAt n) →
    physicalWilsonActionAt n
      (Variable.periodicGroupGaugeTransform groupHere n links gamma)
    ≡ physicalWilsonActionAt n links
  physicalWilsonActionGauge n links gamma =
    Variable.periodicGroupWilsonActionGaugeInvariant
      groupHere value classValue n (beta n) links gamma


-- Historical SU(N) dependent family shares the exact original source.
module _
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Product.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    (divide : ℝ → ℝ → ℝ)
  where

  open GroupFamily (SUN.sunMatrixGroup theory)
    (Trace.matrixWilsonValue traceData) (Trace.sunTraceClass traceData)
    exponential beta oneLink (Bilateral.sunAsGroupBilateral theory oneLink bilateral)
    divide public


------------------------------------------------------------------------
-- Actual compact-simple source with ordinary positive-denominator division.
-- These all-cutoff bounds are for the original UNRENORMALIZED bounded
-- Wilson marks. They do not bound cutoff-dependent renormalization factors,
-- interacting orientation defects or separated connected correlations.
------------------------------------------------------------------------
module ActualGroupBoundedMoments
    {Carrier Lie : Set}
    (actual : Core.CompactSimpleLieGroup Carrier Lie)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction (Core.group actual) value)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Product.OneLinkProductHaar Carrier)
    (bilateral : Bilateral.OneLinkGroupBilateralHaar (Core.group actual) oneLink)
    (ordered : Ordered.OneLinkOrderedHaarAlgebra oneLink)
    (strict : Ordered.OneLinkStrictlyPositiveIntegration oneLink)
    (strictToWeak : ∀ {v} → 0ℝ <ℝ v → 0ℝ ≤ℝ v)
  where

  private
    module Source = GroupFamily (Core.group actual) value classValue
      exponential beta oneLink bilateral _/ℝ_

  actualFiniteIntegration :
    ∀ n → Finite.PhysicalFiniteMeasureIntegrationLaws
      (Source.physicalFiniteCutoffMeasure n)
  actualFiniteIntegration n =
    VariableHaar.GroupProduct.periodicProductIntegrationLaws
      (Core.group actual) value classValue exponential n (beta n)
      oneLink (Codec.decodeOriginalBonds (suc n)) _/ℝ_
      ordered strictToWeak

  actualUnitMomentUniform :
    (mark : (n : Nat) → Source.linksAt n → ℝ) →
    (∀ n links → 0ℝ ≤ℝ mark n links) →
    (∀ n links → mark n links ≤ℝ 1ℝ) →
    ∀ n →
      (0ℝ ≤ℝ Physical.normalizedExpectation (Source.physicalFiniteCutoffMeasure n) (mark n))
      × (Physical.normalizedExpectation (Source.physicalFiniteCutoffMeasure n) (mark n) ≤ℝ 1ℝ)
  actualUnitMomentUniform mark nonnegative upper n =
    Finite.normalizedUnitMomentBounds (actualFiniteIntegration n)
      (Source.physicalFinitePartitionPositive strict n) (mark n)
      (nonnegative n) (upper n)

  actualAbsolutePairMomentUniform :
    (left right : (n : Nat) → Source.linksAt n → ℝ) →
    (∀ n links → absℝ (left n links) ≤ℝ 1ℝ) →
    (∀ n links → absℝ (right n links) ≤ℝ 1ℝ) →
    ∀ n →
    Physical.normalizedExpectation (Source.physicalFiniteCutoffMeasure n)
      (λ links → absℝ (left n links *ℝ right n links)) ≤ℝ 1ℝ
  actualAbsolutePairMomentUniform left right leftBound rightBound n =
    Finite.normalizedUnitAbsolutePairMoment (actualFiniteIntegration n)
      (Source.physicalFinitePartitionPositive strict n)
      (left n) (right n) (leftBound n) (rightBound n)

  -- UI for the unit-bounded pair: every admitted absolute tail function
  -- that vanishes on |FG|<=K has zero expectation for K>=1, for ALL n.
  -- This is an actual uniform vanishing-tail bound, not a Set placeholder.
  -- The selected test domain must admit the chosen truncation. It may not
  -- silently stand for all measurable/unbounded functions.
  actualBoundedPairTailZero :
    (left right tail : (n : Nat) → Source.linksAt n → ℝ)
    (threshold : ℝ) →
    1ℝ ≤ℝ threshold →
    (∀ n links → absℝ (left n links) ≤ℝ 1ℝ) →
    (∀ n links → absℝ (right n links) ≤ℝ 1ℝ) →
    (∀ n links → absℝ (left n links *ℝ right n links) ≤ℝ threshold →
      tail n links ≡ 0ℝ) →
    ∀ n →
    Physical.normalizedExpectation (Source.physicalFiniteCutoffMeasure n) (tail n)
      ≡ 0ℝ
  actualBoundedPairTailZero left right tail threshold large leftBound rightBound
      vanishes n =
    let
      measure = Source.physicalFiniteCutoffMeasure n
      partition = Physical.partitionFunction measure
      positive = Source.physicalFinitePartitionPositive strict n
      laws = actualFiniteIntegration n
      massZero = trans
        (Finite.numeratorCongruent laws (tail n) Finite.zeroObservable
          (λ links → vanishes n links
            (≤ℝ-trans
              (Finite.unitAbsoluteProductBound (left n links) (right n links)
                (leftBound n links) (rightBound n links)) large)))
        (Finite.numeratorZero laws)
      dividedZero = ≤ℝ-antisym
        (divℝ-nonpositive ≤ℝ-refl positive)
        (divℝ-nonnegative ≤ℝ-refl positive)
    in trans (cong (λ mass → mass /ℝ partition) massZero) dividedZero


------------------------------------------------------------------------
-- Literal group-representation plaquettes now inhabit the unit-bounded
-- mark premises from the concrete finite matrix proof, not an arbitrary
-- independently supplied mark-bound field. Same actual group and Haar.
-- The legacy total Haar functional still needs a domain-correct migration.
------------------------------------------------------------------------
module ActualGroupWilsonCharacterMoments
    {Carrier Lie : Set} {N : Nat}
    (actual : Core.CompactSimpleLieGroup Carrier Lie)
    (theory : SUN.CertifiedSUNMatrixTheory N
      (Matrix.ConcreteMatrix N) Matrix.C.ComplexPair)
    (rho : Core.LieGroupHomomorphism (Core.group actual) (SUN.sunMatrixGroup theory))
    (traceData : TraceCore.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (normalizer : ℝ)
    (agreement : Character.CertifiedSUNConcreteUnitaryTraceAgreement theory traceData normalizer)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Product.OneLinkProductHaar Carrier)
    (bilateral : Bilateral.OneLinkGroupBilateralHaar (Core.group actual) oneLink)
    (ordered : Ordered.OneLinkOrderedHaarAlgebra oneLink)
    (strict : Ordered.OneLinkStrictlyPositiveIntegration oneLink)
    (strictToWeak : ∀ {v} → 0ℝ <ℝ v → 0ℝ ≤ℝ v)
  where

  private
    module Char = Character.ActualGroupCharacter (Core.group actual)
      theory rho traceData normalizer agreement
    module Source = GroupFamily (Core.group actual) Char.value Char.valueClass
      exponential beta oneLink bilateral _/ℝ_
    module Moments = ActualGroupBoundedMoments actual Char.value Char.valueClass
      exponential beta oneLink bilateral ordered strict strictToWeak

  plaquetteMark :
    ∀ n → Plaquette.PeriodicPlaquette n → Source.linksAt n → ℝ
  plaquetteMark n p links =
    Char.value (Variable.periodicGroupPositivePlaquette (Core.group actual) n links p)

  plaquetteMarkUnitBound :
    ∀ n p links → absℝ (plaquetteMark n p links) ≤ℝ 1ℝ
  plaquetteMarkUnitBound n p links =
    Char.valueUnitBound (Variable.periodicGroupPositivePlaquette (Core.group actual) n links p)

  actualPlaquettePairMomentUniform :
    (left right : (n : Nat) → Plaquette.PeriodicPlaquette n) →
    ∀ n →
    Physical.normalizedExpectation (Source.physicalFiniteCutoffMeasure n)
      (λ links → absℝ (plaquetteMark n (left n) links *ℝ plaquetteMark n (right n) links))
      ≤ℝ 1ℝ
  actualPlaquettePairMomentUniform left right =
    Moments.actualAbsolutePairMomentUniform
      (λ n → plaquetteMark n (left n)) (λ n → plaquetteMark n (right n))
      (λ n → plaquetteMarkUnitBound n (left n))
      (λ n → plaquetteMarkUnitBound n (right n))
