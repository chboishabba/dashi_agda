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
open import Agda.Builtin.Nat using (Nat; zero; suc)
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


------------------------------------------------------------------------
-- P.16: literal calibrated matrix-entry polynomial on the original
-- positive bond field. Sparse coefficient data and representation/entry
-- operations must come from the ACTUAL donor; no finite rational surrogate
-- or invented complex integration authority. Repeated slots are retained.
------------------------------------------------------------------------

module CalibratedEntryReadout
    {Carrier Matrix Complex : Set}
    (groupHere : Core.Group Carrier)
    (n d : Nat)
    (representation : Carrier → Matrix)
    (entry : Matrix → Torus.CyclicIndex d → Torus.CyclicIndex d → Complex)
    (zeroC oneC : Complex)
    (addC mulC : Complex → Complex → Complex)
    (starC : Complex → Complex)
    where

  open import Agda.Builtin.Bool using (Bool; false; true)
  open import Agda.Builtin.Unit using (⊤; tt)
  open import Data.Product using (_×_; proj₁; proj₂)

  record EntrySlot : Set where
    field
      bond : Torus.PositiveBond (suc n)
      row column : Torus.CyclicIndex d
      conjugated : Bool

  open EntrySlot

  value : GroupPeriodicLinks groupHere n → EntrySlot → Complex
  value links slot with conjugated slot
  ... | false = entry (representation (links (bond slot)))
                      (row slot) (column slot)
  ... | true = starC (entry (representation (links (bond slot)))
                           (row slot) (column slot))

  valueCong : ∀ (u v : GroupPeriodicLinks groupHere n) slot →
    u (bond slot) ≡ v (bond slot) → value u slot ≡ value v slot
  valueCong u v slot equal with conjugated slot
  ... | false = cong (λ g → entry (representation g)
                                  (row slot) (column slot)) equal
  ... | true = cong (λ g → starC (entry (representation g)
                                         (row slot) (column slot))) equal

  factorsValue : GroupPeriodicLinks groupHere n → List EntrySlot → Complex
  factorsValue u [] = oneC
  factorsValue u (slot ∷ rest) = mulC (value u slot) (factorsValue u rest)

  record Monomial : Set where
    field
      coefficient : Complex
      factors : List EntrySlot

  open Monomial

  polynomialValue : GroupPeriodicLinks groupHere n → List Monomial → Complex
  polynomialValue u [] = zeroC
  polynomialValue u (m ∷ rest) =
    addC (mulC (coefficient m) (factorsValue u (factors m)))
         (polynomialValue u rest)

  FactorsAgree : GroupPeriodicLinks groupHere n →
                 GroupPeriodicLinks groupHere n → List EntrySlot → Set
  FactorsAgree u v [] = ⊤
  FactorsAgree u v (slot ∷ rest) =
    (u (bond slot) ≡ v (bond slot)) × FactorsAgree u v rest

  PolynomialAgrees : GroupPeriodicLinks groupHere n →
                     GroupPeriodicLinks groupHere n → List Monomial → Set
  PolynomialAgrees u v [] = ⊤
  PolynomialAgrees u v (m ∷ rest) =
    FactorsAgree u v (factors m) × PolynomialAgrees u v rest

  factorsValueCong : ∀ u v slots →
    FactorsAgree u v slots → factorsValue u slots ≡ factorsValue v slots
  factorsValueCong u v [] equal = refl
  factorsValueCong u v (slot ∷ rest) equal =
    cong₂ mulC (valueCong u v slot (proj₁ equal))
      (factorsValueCong u v rest (proj₂ equal))

  polynomialValueCong : ∀ u v terms →
    PolynomialAgrees u v terms →
    polynomialValue u terms ≡ polynomialValue v terms
  polynomialValueCong u v [] equal = refl
  polynomialValueCong u v (m ∷ rest) equal =
    cong₂ addC
      (cong (mulC (coefficient m))
        (factorsValueCong u v (factors m) (proj₁ equal)))
      (polynomialValueCong u v rest (proj₂ equal))

  ----------------------------------------------------------------------
  -- P.17: exact placement/compilation of the donor's finite polynomial
  -- expansion.  A donor slot can be a lifted stencil edge with row,
  -- column and conjugation.  Placement sends it to an original positive
  -- bond (not a retained block coordinate).  Multiplicity is expanded
  -- before evaluation and the engineering prefactor stays outside.
  ----------------------------------------------------------------------

  -- The lifted cover coordinate is an explicit signed axis word from
  -- the actual anchor. Reuse native periodic step constructors, including
  -- seam crossing; no dyadic side assumption.
  record CoverStep : Set where
    field
      stepAxis : Torus.Axis4
      backward : Bool

  walkCover : Torus.periodicTorus4Definition (suc n) →
              List CoverStep → Torus.periodicTorus4Definition (suc n)
  walkCover x [] = x
  walkCover x (s ∷ ss) with CoverStep.backward s
  ... | false = walkCover (Bond.positiveStep x (CoverStep.stepAxis s)) ss
  ... | true = walkCover (Bond.negativeStep x (CoverStep.stepAxis s)) ss

  record CoverEntry : Set where
    field
      offsetWord : List CoverStep
      positiveAxis : Torus.Axis4
      coverRow coverColumn : Torus.CyclicIndex d
      coverConjugated : Bool

  placeAt : Torus.periodicTorus4Definition (suc n) → CoverEntry → EntrySlot
  placeAt o s = record
    { bond = Torus.pair (walkCover o (CoverEntry.offsetWord s))
                        (CoverEntry.positiveAxis s)
    ; row = CoverEntry.coverRow s
    ; column = CoverEntry.coverColumn s
    ; conjugated = CoverEntry.coverConjugated s
    }

  -- P.18: actual marked-word compilation, on the complete positive
  -- bond carrier.  Keep each insertion's own scale and anchor.
  record CompiledMark : Set where
    field
      markScale : Complex
      markTerms : List Monomial

  readMark : GroupPeriodicLinks groupHere n → CompiledMark → Complex
  readMark u m = mulC (CompiledMark.markScale m)
    (polynomialValue u (CompiledMark.markTerms m))

  readWord : GroupPeriodicLinks groupHere n → List CompiledMark → Complex
  readWord u [] = oneC
  readWord u (m ∷ ms) = mulC (readMark u m) (readWord u ms)

  -- Evaluate the original token list with its full positional multiplicity.
  module WordReadback {Token : Set}
      (compileToken : Token → CompiledMark)
      (original : GroupPeriodicLinks groupHere n → Token → Complex)
      (letterMatch : ∀ u t → readMark u (compileToken t) ≡ original u t)
      where
    originalWord : GroupPeriodicLinks groupHere n → List Token → Complex
    originalWord u [] = oneC
    originalWord u (t ∷ ts) = mulC (original u t) (originalWord u ts)

    wordCommutes : ∀ u ts →
      readWord u (Torus.map compileToken ts) ≡ originalWord u ts
    wordCommutes u [] = refl
    wordCommutes u (t ∷ ts) =
      cong₂ mulC (letterMatch u t) (wordCommutes u ts)

    -- The token operations below are the actual donor reflection/adjoint
    -- and translation, including their positions.  They are not inferred
    -- from a polynomial's engineering weight.
    reflectedTranslatedProduct : (Token → Token) → (Token → Token) →
      GroupPeriodicLinks groupHere n → List Token → List Token → Complex
    reflectedTranslatedProduct mirror shift u xs ys =
      mulC (readWord u (Torus.map compileToken (Torus.map mirror xs)))
           (readWord u (Torus.map compileToken (Torus.map shift ys)))

    pairingCommutes : ∀ mirror shift u xs ys →
      reflectedTranslatedProduct mirror shift u xs ys ≡
      mulC (originalWord u (Torus.map mirror xs))
           (originalWord u (Torus.map shift ys))
    pairingCommutes mirror shift u xs ys =
      cong₂ mulC (wordCommutes u (Torus.map mirror xs))
        (wordCommutes u (Torus.map shift ys))

    -- No function extensionality or additional integration authority is
    -- asserted here.  Use the existing same-law integral congruence.
    integratedWord
      (integral : (GroupPeriodicLinks groupHere n → Complex) → Complex)
      (integralCong : ∀ f g → (∀ u → f u ≡ g u) → integral f ≡ integral g)
      (ts : List Token) →
      integral (λ u → readWord u (Torus.map compileToken ts)) ≡
      integral (λ u → originalWord u ts)
    integratedWord integral integralCong ts =
      integralCong _ _ (λ u → wordCommutes u ts)

    integratedPair
      (integral : (GroupPeriodicLinks groupHere n → Complex) → Complex)
      (integralCong : ∀ f g → (∀ u → f u ≡ g u) → integral f ≡ integral g)
      (mirror shift : Token → Token) (xs ys : List Token) →
      integral (λ u → reflectedTranslatedProduct mirror shift u xs ys) ≡
      integral (λ u → mulC (originalWord u (Torus.map mirror xs))
                            (originalWord u (Torus.map shift ys)))
    integratedPair integral integralCong mirror shift xs ys =
      integralCong _ _ (λ u → pairingCommutes mirror shift u xs ys)

  module PlacedExpansion {SourceSlot : Set}
      (place : SourceSlot → EntrySlot)
      where

    record SourceMonomial : Set where
      field
        sourceCoefficient : Complex
        sourceFactors : List SourceSlot

    open SourceMonomial

    compileMonomial : SourceMonomial → Monomial
    compileMonomial m = record
      { coefficient = sourceCoefficient m
      ; factors = Torus.map place (sourceFactors m)
      }

    compile : List SourceMonomial → List Monomial
    compile = Torus.map compileMonomial

    sourceProduct : (SourceSlot → Complex) → List SourceSlot → Complex
    sourceProduct read [] = oneC
    sourceProduct read (s ∷ ss) = mulC (read s) (sourceProduct read ss)

    sourceSum : (SourceSlot → Complex) → List SourceMonomial → Complex
    sourceSum read [] = zeroC
    sourceSum read (m ∷ ms) =
      addC (mulC (sourceCoefficient m) (sourceProduct read (sourceFactors m)))
           (sourceSum read ms)

    productCommutes : ∀ u read slots →
      (∀ s → value u (place s) ≡ read s) →
      factorsValue u (Torus.map place slots) ≡ sourceProduct read slots
    productCommutes u read [] match = refl
    productCommutes u read (s ∷ ss) match =
      cong₂ mulC (match s) (productCommutes u read ss match)

    sumCommutes : ∀ u read terms →
      (∀ s → value u (place s) ≡ read s) →
      polynomialValue u (compile terms) ≡ sourceSum read terms
    sumCommutes u read [] match = refl
    sumCommutes u read (m ∷ ms) match =
      cong₂ addC
        (cong (mulC (sourceCoefficient m))
          (productCommutes u read (sourceFactors m) match))
        (sumCommutes u read ms match)

    -- The exact donor initial/cylinder prefactor (a_N^d)^(-1)
    -- is not absorbed into coefficients by an unproved scalar law.
    calibratedValue : Complex → GroupPeriodicLinks groupHere n →
                      List SourceMonomial → Complex
    calibratedValue scale u terms = mulC scale (polynomialValue u (compile terms))

    compileMark : Complex → List SourceMonomial → CompiledMark
    compileMark scale terms = record
      { markScale = scale ; markTerms = compile terms }

    calibratedCommutes : ∀ scale u read terms →
      (∀ s → value u (place s) ≡ read s) →
      calibratedValue scale u terms ≡ mulC scale (sourceSum read terms)
    calibratedCommutes scale u read terms match =
      cong (mulC scale) (sumCommutes u read terms match)

    markCommutes : ∀ scale u read terms →
      (∀ s → value u (place s) ≡ read s) →
      readMark u (compileMark scale terms) ≡ mulC scale (sourceSum read terms)
    markCommutes = calibratedCommutes

    calibratedSupport : ∀ scale u v terms →
      PolynomialAgrees u v (compile terms) →
      calibratedValue scale u terms ≡ calibratedValue scale v terms
    calibratedSupport scale u v terms equal =
      cong (mulC scale) (polynomialValueCong u v (compile terms) equal)

    -- Powers are explicit occurrence lists; zero exponent contributes
    -- no slots. No idempotent/coarse support compression is permitted.
    repeatSlot : Nat → SourceSlot → List SourceSlot
    repeatSlot zero s = []
    repeatSlot (suc k) s = s ∷ repeatSlot k s

    expandPowers : List (SourceSlot × Nat) → List SourceSlot
    expandPowers [] = []
    expandPowers (p ∷ ps) =
      Torus._++_ (repeatSlot (proj₂ p) (proj₁ p)) (expandPowers ps)

    -- The exponent-list readback uses only ordinary multiplicative
    -- monoid laws for the actual complex interpretation.
    module Multiplicative
        (leftUnit : ∀ x → mulC oneC x ≡ x)
        (assoc : ∀ x y z → mulC (mulC x y) z ≡ mulC x (mulC y z))
        where

      power : Complex → Nat → Complex
      power x zero = oneC
      power x (suc k) = mulC x (power x k)

      powerProduct : ∀ read s k →
        sourceProduct read (repeatSlot k s) ≡ power (read s) k
      powerProduct read s zero = refl
      powerProduct read s (suc k) = cong (mulC (read s)) (powerProduct read s k)

      productAppend : ∀ read xs ys →
        sourceProduct read (Torus._++_ xs ys) ≡
        mulC (sourceProduct read xs) (sourceProduct read ys)
      productAppend read [] ys = symLocal (leftUnit (sourceProduct read ys))
        where
        symLocal : ∀ {x y : Complex} → x ≡ y → y ≡ x
        symLocal refl = refl
      productAppend read (x ∷ xs) ys =
        trans (cong (mulC (read x)) (productAppend read xs ys))
          (symLocal (assoc (read x) (sourceProduct read xs) (sourceProduct read ys)))
        where
        symLocal : ∀ {x y : Complex} → x ≡ y → y ≡ x
        symLocal refl = refl

      exponentProduct : (SourceSlot → Complex) → List (SourceSlot × Nat) → Complex
      exponentProduct read [] = oneC
      exponentProduct read (p ∷ ps) =
        mulC (power (read (proj₁ p)) (proj₂ p)) (exponentProduct read ps)

      expandedPowersCommute : ∀ read ps →
        sourceProduct read (expandPowers ps) ≡ exponentProduct read ps
      expandedPowersCommute read [] = refl
      expandedPowersCommute read (p ∷ ps) =
        trans (productAppend read (repeatSlot (proj₂ p) (proj₁ p)) (expandPowers ps))
          (cong₂ mulC (powerProduct read (proj₁ p) (proj₂ p))
            (expandedPowersCommute read ps))

  module NativePlaced (o : Torus.periodicTorus4Definition (suc n)) =
    PlacedExpansion (placeAt o)

-- Actual donor coefficients, group representation, complex scalar laws,
-- polynomial export agreement, gauge covariance and admitted Haar/OS
-- remain separate. This is a source-written finite evaluation/support
-- implementation, not an assertion of cross-prover or continuum acceptance.
