module DASHI.Physics.YangMills.YMClayPhase2BOriginalWilsonActivityToTraceObstructionExact where

------------------------------------------------------------------------
-- PHASE 2B: ORIGINAL-WILSON SU(3) ACTIVITY-TO-TRACE BRIDGE & EXACT
-- OBSTRUCTIONS
--
-- External sources / provenance:
--   * K. G. Wilson, "Confinement of Quarks", Phys. Rev. D 10 (1974),
--     2445--2459. DOI: 10.1103/PhysRevD.10.2445.
--   * R. Kotecký and D. Preiss, "Cluster Expansion for Abstract Polymer
--     Models", Commun. Math. Phys. 103 (1986), 491--498.
--     DOI: 10.1007/BF01211762.
--   * R. Fernández and A. Procacci, "Cluster Expansion for Abstract Polymer
--     Models. New Bounds from an Old Approach", Commun. Math. Phys. 274
--     (2007), 123--140. DOI: 10.1007/s00220-007-0279-2;
--     arXiv:math-ph/0605041.
--   * T. Bałaban, "Large Field Renormalization. I. The Basic Step of the R
--     Operation", Commun. Math. Phys. 122 (1989), 175--202.
--     DOI: 10.1007/BF01257412.
--   * T. Bałaban, "Large Field Renormalization. II. Localization,
--     Exponentiation, and Bounds for the R Operation", Commun. Math. Phys.
--     122 (1989), 355--392. DOI: 10.1007/BF01238433.
--
-- Repository owners reused (same objects, no proxies):
--   * DASHI/Physics/YangMills/YMClayOriginalWilsonSU3PolymerMapPhase2BExact.agda
--   * DASHI/Physics/YangMills/BalabanFiniteTraceGeometricSummabilityPhase2BExact.agda
--   * DASHI/Physics/YangMills/YMClaySUNVariablePeriodicGibbsGaugeExact.agda
--   * DASHI/Physics/YangMills/YMClayStrictPositiveRealExponentialCoreExact.agda
--   * DASHI/Physics/YangMills/YMClayOriginalPlaquetteTraceCyclicityInsufficientExact.agda
--   * DASHI/Physics/YangMills/YMClaySUNConcreteUnitaryTraceBridgeExact.agda
--   * DASHI/Physics/YangMills/BalabanStepVFiniteGeometricBackendExact.agda
--   * DASHI/Physics/YangMills/BalabanPeriodicTracePolymerExact.agda
--
-- Scope & claim boundary (DASHI reconstruction / obstruction):
--   1. Constructive same-object carrier weld: `traceCarrier (suc n)` embeds
--      into `OriginalWilsonSU3Map.Carrier` via `tracePolymerSupport` with
--      connectedness and explicit length `suc (tracePolymerTraversalSize)`.
--      Under explicit exponential laws (`expZero`, `expAdd`,
--      `expNegativeAntitone`) and a finite per-step action lower bound,
--      `traceActivity` is bounded by the geometric step power.
--   2. Exact Obstruction 1 (exponential interface): `OriginalWilsonSU3Map`
--      takes `StrictPositiveRealExponential`, which is satisfied by
--      `constantOneExponential` (`activity ≡ 1ℝ` everywhere), refuting
--      `OriginalWilsonSU3ActivityToTraceDominationGap` against any decaying
--      trace weight (including any `CompleteStepVFiniteSumBackend` weight).
--   3. Exact Obstruction 2 (quantifier mismatch on gauge configurations):
--      EVEN WITH a genuine normalized SU(3) trace (`Re Tr(I_3)/3 = 1`),
--      a genuine exponential (`exp(0) = 1`), and arbitrary `beta` (even
--      `0 < beta`), the raw Wilson Boltzmann factor `OriginalWilsonSU3Map.activity`
--      evaluates to `1ℝ` on the flat/identity link configuration
--      `identityLinks = λ _ → sunIdentity theory` for every polymer of every
--      length.  Thus universal quantification over all `configuration : Links`
--      in `OriginalWilsonSU3ActivityToTraceDominationGap` is refuted by
--      `identityLinks` against any trace weight dropping below `1ℝ` (e.g. any
--      `CompleteStepVFiniteSumBackend` geometric weight at depth >= 1).
--      The first missing physical condition is therefore large-field /
--      Mayer conditioning on the activity together with an SU(3) large-field
--      plaquette gap and real exponential decay laws.
--   4. Exact Obstruction 3 (trace cyclicity alone): `SUNMatrixRealTrace`
--      does not force nonnegative plaquette/block Wilson deficit
--      (`constantCyclicRealTrace theory (1ℝ +ℝ 1ℝ)` yields strictly negative
--      block deficit).
--
-- No new postulates are added. `clayYangMillsPromoted` remains `false`.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Empty using (⊥)
open import Data.Fin.Base as Fin using (Fin)
open import Data.List.Base using (length)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using
  (cong; cong₂; subst; sym; trans)
open import Relation.Nullary using (¬_)

open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; -ℝ_; absℝ; _≤ℝ_; _<ℝ_
  ; zeroLtOne; strictToNonnegative; positiveAddRight; addPositive; notLeOfLt
  ; ≤ℝ-refl; ≤ℝ-trans; +-mono-≤; mulMonotoneNonnegative
  ; +-comm; +-identityˡ; +-identityʳ; +-assoc; *-comm; mulOneʳ; mulZeroʳ
  ; subSelf; subAddCancel; addSubAssoc; negEqSubZero; negℝ-add
  )
open import DASHI.Geometry.Gauge.SUNPrimitives using
  (clayYangMillsPromoted; clayYangMillsPromotedIsFalse)
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  (ProofLevel; machineChecked; conditional)
open import DASHI.Physics.YangMills.YMSourceAuthoritySurface using
  ( SourceAuthorityDetails; balaban-cmp-122; consequence-proof; proved )

import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieGroupDerived as Derived
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanClayT2PeriodicBlockPolymerCarrierExact as Periodic
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicCoordinateClosureExact as Geometry
import DASHI.Physics.YangMills.BalabanClayGate4LiteralPeriodicPlaquetteWitnessExact as Plaquette
import DASHI.Physics.YangMills.BalabanPeriodicTracePolymerExact as TracePolymer
import DASHI.Physics.YangMills.BalabanStepVFiniteGeometricBackendExact as Backend
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceCoreExact as TraceCore
import DASHI.Physics.YangMills.YMClaySUNPeriodicWilsonDensityCoreExact as Density
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Wilson
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YMClaySUNConcreteUnitaryTraceRangeExact as ConcreteRange
import DASHI.Physics.YangMills.YMClaySUNConcreteUnitaryTraceBridgeExact as ConcreteBridge
import DASHI.Physics.YangMills.YMClayOriginalWilsonSU3PolymerMapPhase2BExact as Phase2BMap
import DASHI.Physics.YangMills.BalabanFiniteTraceGeometricSummabilityPhase2BExact as Phase2BSum

------------------------------------------------------------------------
-- Real ordered-semiring kernel & finite exponential-power helpers.
------------------------------------------------------------------------

realOrderedSemiringKernel : Backend.OrderedSemiringKernel ℝ
realOrderedSemiringKernel = record
  { zero = 0ℝ
  ; one = 1ℝ
  ; add = _+ℝ_
  ; multiply = _*ℝ_
  ; LessEqual = _≤ℝ_
  ; StrictlyLess = _<ℝ_
  ; reflexive = λ _ → ≤ℝ-refl
  ; transitive = ≤ℝ-trans
  ; addMonotone = +-mono-≤
  ; multiplyMonotoneNonnegative =
      λ 0≤l 0≤r l≤lu r≤ru → mulMonotoneNonnegative 0≤l l≤lu 0≤r r≤ru
  }

natScaleℝ : Nat → ℝ → ℝ
natScaleℝ zero _ = 0ℝ
natScaleℝ (suc k) x = x +ℝ natScaleℝ k x

realPower : ℝ → Nat → ℝ
realPower _ zero = 1ℝ
realPower ratio (suc k) = ratio *ℝ realPower ratio k

realPowerMatchesKernel :
  ∀ ratio count →
  Backend.power realOrderedSemiringKernel ratio count ≡ realPower ratio count
realPowerMatchesKernel ratio zero = refl
realPowerMatchesKernel ratio (suc count) =
  cong (ratio *ℝ_) (realPowerMatchesKernel ratio count)

negZeroℝ : (-ℝ 0ℝ) ≡ 0ℝ
negZeroℝ = trans (negEqSubZero 0ℝ) (subSelf 0ℝ)

expNegNatScaleIsPower :
  (exponential : Exp.StrictPositiveRealExponential) →
  Exp.expReal exponential 0ℝ ≡ 1ℝ →
  (∀ left right →
    Exp.expReal exponential (left +ℝ right)
    ≡ Exp.expReal exponential left *ℝ Exp.expReal exponential right) →
  ∀ depth kappa →
  Exp.expReal exponential (-ℝ natScaleℝ depth kappa)
  ≡ realPower (Exp.expReal exponential (-ℝ kappa)) depth
expNegNatScaleIsPower exponential expZero expAdd zero kappa =
  trans (cong (Exp.expReal exponential) negZeroℝ) expZero
expNegNatScaleIsPower exponential expZero expAdd (suc depth) kappa =
  trans
    (cong (Exp.expReal exponential)
      (negℝ-add kappa (natScaleℝ depth kappa)))
    (trans
      (expAdd (-ℝ kappa) (-ℝ natScaleℝ depth kappa))
      (cong (Exp.expReal exponential (-ℝ kappa) *ℝ_)
        (expNegNatScaleIsPower exponential expZero expAdd depth kappa)))

------------------------------------------------------------------------
-- Step V backend domination refutation helper on ℝ.
------------------------------------------------------------------------

private
  oneNonnegℝ : 0ℝ ≤ℝ 1ℝ
  oneNonnegℝ = strictToNonnegative zeroLtOne

  realSumMapZero :
    ∀ {A : Set} (xs : List A) (f : A → ℝ) →
    (∀ x → f x ≡ 0ℝ) →
    Wilson.realSumMap xs f ≡ 0ℝ
  realSumMapZero [] f _ = refl
  realSumMapZero (x ∷ xs) f allZero =
    trans
      (cong₂ _+ℝ_ (allZero x) (realSumMapZero xs f allZero))
      (+-identityʳ 0ℝ)

stepRatioOneRefutesBackend :
  (backend : Backend.StepVScalarBackend ℝ) →
  (complete : Backend.CompleteStepVFiniteSumBackend ℝ backend) →
  Backend.kernel backend ≡ realOrderedSemiringKernel →
  1ℝ ≤ℝ Backend.fromNat backend (Backend.animalConstant complete) →
  0ℝ ≤ℝ Backend.expNegative backend (Backend.kappa complete) →
  1ℝ ≤ℝ Backend.expNegative backend (Backend.kappa complete) →
  ⊥
stepRatioOneRefutesBackend
    backend complete refl animalAtLeastOne stepNonneg oneLeStep =
  let
    stepRatio = Backend.expNegative backend (Backend.kappa complete)
    animal = Backend.fromNat backend (Backend.animalConstant complete)
    stepLeProduct =
      subst
        (λ lhs → lhs ≤ℝ animal *ℝ stepRatio)
        (trans (*-comm 1ℝ stepRatio) (mulOneʳ stepRatio))
        (mulMonotoneNonnegative oneNonnegℝ animalAtLeastOne stepNonneg ≤ℝ-refl)
    stepLeWeighted =
      subst
        (λ rhs → stepRatio ≤ℝ rhs)
        (sym (Backend.weightedRatioDefinition complete))
        stepLeProduct
  in
  notLeOfLt (Backend.weightedRatioBelowOne complete)
    (≤ℝ-trans oneLeStep stepLeWeighted)

------------------------------------------------------------------------
-- Same-object carrier & activity bridge + conditional action reduction,
-- plus exact vacuum/identity-link quantifier-mismatch refutation.
------------------------------------------------------------------------

module OriginalWilsonSU3ActivityBridge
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

  open Phase2BMap.OriginalWilsonSU3Map
    theory traceData exponential n beta oneLink decode divide public

  tracePolymerAsWilsonPolymer :
    Phase2BSum.traceCarrier (suc n) → Carrier
  tracePolymerAsWilsonPolymer = TracePolymer.tracePolymerSupport

  tracePolymerIsConnected :
    ∀ (trace : Phase2BSum.traceCarrier (suc n)) →
    TracePolymer.ConnectedTrace (tracePolymerAsWilsonPolymer trace)
  tracePolymerIsConnected = TracePolymer.tracePolymerSupportConnected

  tracePolymerLength :
    ∀ (trace : Phase2BSum.traceCarrier (suc n)) →
    length (tracePolymerAsWilsonPolymer trace)
    ≡ suc (TracePolymer.tracePolymerTraversalSize trace)
  tracePolymerLength trace =
    TracePolymer.walkTraceLength
      (TracePolymer.root trace)
      (TracePolymer.directions trace)

  traceActivity : Phase2BSum.traceCarrier (suc n) → Links → ℝ
  traceActivity trace links =
    activity (tracePolymerAsWilsonPolymer trace) links

  unitTrace : Phase2BSum.traceCarrier (suc n)
  unitTrace =
    TracePolymer.periodicTracePolymer
      Periodic.zeroBlock
      (Torus.pair Torus.zeroᵢ true ∷ [])

  unitTraceSizeIsOne : TracePolymer.tracePolymerTraversalSize unitTrace ≡ 1
  unitTraceSizeIsOne = refl

  ----------------------------------------------------------------------
  -- Constructive finite reduction (conditional on the missing physical
  -- action lower bound and real exponential laws; NOT a record field).
  ----------------------------------------------------------------------

  traceActivityDominatedByPowerOfActionLowerBound :
    Exp.expReal exponential 0ℝ ≡ 1ℝ →
    (∀ left right →
      Exp.expReal exponential (left +ℝ right)
      ≡ Exp.expReal exponential left *ℝ Exp.expReal exponential right) →
    (∀ {lower upper : ℝ} →
      lower ≤ℝ upper →
      Exp.expReal exponential (-ℝ upper)
      ≤ℝ Exp.expReal exponential (-ℝ lower)) →
    ∀ (kappa : ℝ)
      (trace : Phase2BSum.traceCarrier (suc n))
      (links : Links) →
    natScaleℝ (TracePolymer.tracePolymerTraversalSize trace) kappa
    ≤ℝ beta *ℝ
      Wilson.periodicGroupPolymerDeficit
        (SUN.sunMatrixGroup theory)
        (Trace.matrixWilsonValue traceData)
        (Trace.sunTraceClass traceData)
        n (tracePolymerAsWilsonPolymer trace) links →
    traceActivity trace links
    ≤ℝ realPower
        (Exp.expReal exponential (-ℝ kappa))
        (TracePolymer.tracePolymerTraversalSize trace)
  traceActivityDominatedByPowerOfActionLowerBound
      expZero expAdd expNegativeAntitone kappa trace links actionLower =
    subst
      (λ upper → traceActivity trace links ≤ℝ upper)
      (expNegNatScaleIsPower exponential expZero expAdd
        (TracePolymer.tracePolymerTraversalSize trace) kappa)
      (Wilson.periodicGroupWilsonPolymerActivityBelowExponentialOfActionLowerBound
        (SUN.sunMatrixGroup theory)
        (Trace.matrixWilsonValue traceData)
        (Trace.sunTraceClass traceData)
        exponential expNegativeAntitone n beta
        (tracePolymerAsWilsonPolymer trace) links
        (natScaleℝ (TracePolymer.tracePolymerTraversalSize trace) kappa)
        actionLower)

  ----------------------------------------------------------------------
  -- Canonical flat / identity SU(3) gauge configuration on the same
  -- periodic link carrier.
  ----------------------------------------------------------------------

  identityLinks : Links
  identityLinks _ = SUN.sunIdentity theory

  private
    su3Group : Core.Group (SUN.SUNMatrixElement theory)
    su3Group = SUN.sunMatrixGroup theory

    su3ExactLinkGroup : Bond.ExactLinkGroup (SUN.SUNMatrixElement theory)
    su3ExactLinkGroup = Density.periodicGroupLinkGroup su3Group

    identityOrientedLink :
      ∀ site direction →
      Bond.orientedLinkBase su3ExactLinkGroup identityLinks site direction
      ≡ SUN.sunIdentity theory
    identityOrientedLink site (Torus.pair axis true) = refl
    identityOrientedLink site (Torus.pair axis false) =
      Derived.inverseIdentity su3Group

    identityPathHolonomy :
      ∀ site directions →
      Bond.pathHolonomy
        (Wilson.periodicGroupRealization su3Group n identityLinks
          (λ _ → Core.identity su3Group))
        site directions
      ≡ SUN.sunIdentity theory
    identityPathHolonomy site [] = refl
    identityPathHolonomy site (direction ∷ directions) =
      trans
        (cong₂ (Core.multiply su3Group)
          (identityOrientedLink site direction)
          (identityPathHolonomy (Bond.walkStep site direction) directions))
        (Core.identityLeft su3Group (SUN.sunIdentity theory))

  identityPlaquetteHolonomy :
    ∀ plaquette →
    Wilson.periodicGroupPositivePlaquette su3Group n identityLinks plaquette
    ≡ SUN.sunIdentity theory
  identityPlaquetteHolonomy plaquette =
    identityPathHolonomy
      (Torus.first plaquette)
      (Bond.plaquetteBoundaryDirections (Torus.second plaquette))

  identityBlockDeficitZero :
    Trace.normalizedRealTrace traceData (SUN.identityM (SUN.operations theory)) ≡ 1ℝ →
    ∀ block →
    Wilson.periodicGroupBlockDeficit
      su3Group (Trace.matrixWilsonValue traceData)
      (Trace.sunTraceClass traceData) n block identityLinks
    ≡ 0ℝ
  identityBlockDeficitZero traceIdOne block =
    realSumMapZero
      (Plaquette.ownedPeriodicPlaquettes block)
      (λ p → 1ℝ -ℝ
        Trace.matrixWilsonValue traceData
          (Wilson.periodicGroupPositivePlaquette su3Group n identityLinks p))
      (λ p →
        trans
          (cong (λ u → 1ℝ -ℝ Trace.matrixWilsonValue traceData u)
            (identityPlaquetteHolonomy p))
          (trans
            (cong (λ x → 1ℝ -ℝ x) traceIdOne)
            (subSelf 1ℝ)))

  identityPolymerDeficitZero :
    Trace.normalizedRealTrace traceData (SUN.identityM (SUN.operations theory)) ≡ 1ℝ →
    ∀ (polymer : Carrier) →
    Wilson.periodicGroupPolymerDeficit
      su3Group (Trace.matrixWilsonValue traceData)
      (Trace.sunTraceClass traceData) n polymer identityLinks
    ≡ 0ℝ
  identityPolymerDeficitZero traceIdOne [] = refl
  identityPolymerDeficitZero traceIdOne (block ∷ polymer) =
    trans
      (cong₂ _+ℝ_
        (identityBlockDeficitZero traceIdOne block)
        (identityPolymerDeficitZero traceIdOne polymer))
      (+-identityʳ 0ℝ)

  identityLinksTraceActivityIsOne :
    Trace.normalizedRealTrace traceData (SUN.identityM (SUN.operations theory)) ≡ 1ℝ →
    Exp.expReal exponential 0ℝ ≡ 1ℝ →
    ∀ (trace : Phase2BSum.traceCarrier (suc n)) →
    traceActivity trace identityLinks ≡ 1ℝ
  identityLinksTraceActivityIsOne traceIdOne expZero trace =
    trans
      (cong (Exp.expReal exponential)
        (trans
          (cong (λ d → -ℝ (beta *ℝ d))
            (identityPolymerDeficitZero traceIdOne
              (tracePolymerAsWilsonPolymer trace)))
          (trans
            (cong (-ℝ_) (mulZeroʳ beta))
            negZeroℝ)))
      expZero

  ----------------------------------------------------------------------
  -- Exact Obstruction 2: Quantifier mismatch on `configuration : Links`.
  -- Even with genuine normalized trace (`Re Tr(I_3)/3 = 1`), genuine
  -- `exp(0) = 1`, and arbitrary `beta`, `identityLinks` evaluates the
  -- raw Wilson activity to `1ℝ` on EVERY trace polymer, refuting
  -- `OriginalWilsonSU3ActivityToTraceDominationGap` for ANY weight < 1ℝ.
  ----------------------------------------------------------------------

  vacuumConfigurationRefutesActivityToTraceDomination :
    Trace.normalizedRealTrace traceData (SUN.identityM (SUN.operations theory)) ≡ 1ℝ →
    Exp.expReal exponential 0ℝ ≡ 1ℝ →
    ∀ (traceWeight : Phase2BSum.traceCarrier (suc n) → ℝ)
      (trace₀ : Phase2BSum.traceCarrier (suc n)) →
    traceWeight trace₀ <ℝ 1ℝ →
    Phase2BSum.OriginalWilsonSU3ActivityToTraceDominationGap
      _≤ℝ_ traceActivity traceWeight →
    ⊥
  vacuumConfigurationRefutesActivityToTraceDomination
      traceIdOne expZero traceWeight trace₀ weightBelowOne gap =
    let
      boundAtVac =
        Phase2BSum.OriginalWilsonSU3ActivityToTraceDominationGap.actualActivityToTraceBound
          gap trace₀ identityLinks
      oneLeWeight =
        subst
          (λ lhs → lhs ≤ℝ traceWeight trace₀)
          (identityLinksTraceActivityIsOne traceIdOne expZero trace₀)
          boundAtVac
    in
    notLeOfLt weightBelowOne oneLeWeight

  vacuumConfigurationRefutesStepVBackendDomination :
    Trace.normalizedRealTrace traceData (SUN.identityM (SUN.operations theory)) ≡ 1ℝ →
    Exp.expReal exponential 0ℝ ≡ 1ℝ →
    ∀ (backend : Backend.StepVScalarBackend ℝ)
      (complete : Backend.CompleteStepVFiniteSumBackend ℝ backend) →
    Backend.kernel backend ≡ realOrderedSemiringKernel →
    1ℝ ≤ℝ Backend.fromNat backend (Backend.animalConstant complete) →
    0ℝ ≤ℝ Backend.expNegative backend (Backend.kappa complete) →
    Phase2BSum.OriginalWilsonSU3ActivityToTraceDominationGap
      _≤ℝ_
      traceActivity
      (λ trace →
        Backend.power (Backend.kernel backend)
          (Backend.expNegative backend (Backend.kappa complete))
          (TracePolymer.tracePolymerTraversalSize trace)) →
    ⊥
  vacuumConfigurationRefutesStepVBackendDomination
      traceIdOne expZero backend complete kernelEq animalAtLeastOne stepNonneg gap
    with kernelEq
  ... | refl =
    let
      stepRatio = Backend.expNegative backend (Backend.kappa complete)
      boundAtUnitVac =
        Phase2BSum.OriginalWilsonSU3ActivityToTraceDominationGap.actualActivityToTraceBound
          gap unitTrace identityLinks
      oneLeStep =
        subst
          (λ lhs → lhs ≤ℝ (stepRatio *ℝ 1ℝ))
          (identityLinksTraceActivityIsOne traceIdOne expZero unitTrace)
          boundAtUnitVac
      oneLeStep' =
        subst (λ rhs → 1ℝ ≤ℝ rhs) (mulOneʳ stepRatio) oneLeStep
    in
    stepRatioOneRefutesBackend
      backend complete refl animalAtLeastOne stepNonneg oneLeStep'

------------------------------------------------------------------------
-- Exact Obstruction 1: Exponential positivity-only countermodel.
-- `OriginalWilsonSU3Map` takes `Exp.StrictPositiveRealExponential`, which
-- is satisfied by `Exp.constantOneExponential`.  Without extra laws,
-- `traceActivity` is definitionally `1ℝ` everywhere.
------------------------------------------------------------------------

constantOneTraceActivityIsOne :
  ∀ {Matrix Complex : Set} {linkCount : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory 3 Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (n : Nat) (beta : ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (decode : Vec (SUN.SUNMatrixElement theory) linkCount →
      Wilson.SUNPeriodicLinks theory n)
    (divide : ℝ → ℝ → ℝ)
    (trace : Phase2BSum.traceCarrier (suc n))
    (links : Wilson.GroupPeriodicLinks (SUN.sunMatrixGroup theory) n) →
  OriginalWilsonSU3ActivityBridge.traceActivity
    theory traceData Exp.constantOneExponential
    n beta oneLink decode divide trace links
  ≡ 1ℝ
constantOneTraceActivityIsOne
  theory traceData n beta oneLink decode divide trace links = refl

constantOneRefutesActivityToTraceDomination :
  ∀ {Matrix Complex : Set} {linkCount : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory 3 Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (n : Nat) (beta : ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (decode : Vec (SUN.SUNMatrixElement theory) linkCount →
      Wilson.SUNPeriodicLinks theory n)
    (divide : ℝ → ℝ → ℝ)
    (traceWeight : Phase2BSum.traceCarrier (suc n) → ℝ)
    (trace₀ : Phase2BSum.traceCarrier (suc n)) →
  traceWeight trace₀ <ℝ 1ℝ →
  Phase2BSum.OriginalWilsonSU3ActivityToTraceDominationGap
    _≤ℝ_
    (OriginalWilsonSU3ActivityBridge.traceActivity
      theory traceData Exp.constantOneExponential
      n beta oneLink decode divide)
    traceWeight →
  ⊥
constantOneRefutesActivityToTraceDomination
    theory traceData n beta oneLink decode divide
    traceWeight trace₀ weightBelowOne gap =
  let
    module B = OriginalWilsonSU3ActivityBridge
      theory traceData Exp.constantOneExponential
      n beta oneLink decode divide
    boundAtTrace =
      Phase2BSum.OriginalWilsonSU3ActivityToTraceDominationGap.actualActivityToTraceBound
        gap trace₀ B.identityLinks
  in
  notLeOfLt weightBelowOne boundAtTrace

constantOneRefutesStepVBackendDomination :
  ∀ {Matrix Complex : Set} {linkCount : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory 3 Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (n : Nat) (beta : ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (decode : Vec (SUN.SUNMatrixElement theory) linkCount →
      Wilson.SUNPeriodicLinks theory n)
    (divide : ℝ → ℝ → ℝ)
    (backend : Backend.StepVScalarBackend ℝ)
    (complete : Backend.CompleteStepVFiniteSumBackend ℝ backend) →
  Backend.kernel backend ≡ realOrderedSemiringKernel →
  1ℝ ≤ℝ Backend.fromNat backend (Backend.animalConstant complete) →
  0ℝ ≤ℝ Backend.expNegative backend (Backend.kappa complete) →
  Phase2BSum.OriginalWilsonSU3ActivityToTraceDominationGap
    _≤ℝ_
    (OriginalWilsonSU3ActivityBridge.traceActivity
      theory traceData Exp.constantOneExponential
      n beta oneLink decode divide)
    (λ trace →
      Backend.power (Backend.kernel backend)
        (Backend.expNegative backend (Backend.kappa complete))
        (TracePolymer.tracePolymerTraversalSize trace)) →
  ⊥
constantOneRefutesStepVBackendDomination
    theory traceData n beta oneLink decode divide
    backend complete refl animalAtLeastOne stepNonneg gap =
  let
    module B = OriginalWilsonSU3ActivityBridge
      theory traceData Exp.constantOneExponential
      n beta oneLink decode divide
    stepRatio = Backend.expNegative backend (Backend.kappa complete)
    boundAtUnit =
      Phase2BSum.OriginalWilsonSU3ActivityToTraceDominationGap.actualActivityToTraceBound
        gap B.unitTrace B.identityLinks
    oneLeStep =
      subst (λ rhs → 1ℝ ≤ℝ rhs) (mulOneʳ stepRatio) boundAtUnit
  in
  stepRatioOneRefutesBackend
    backend complete refl animalAtLeastOne stepNonneg oneLeStep

------------------------------------------------------------------------
-- Concrete SU(3) unitary trace agreement witness:
-- Even on the genuine concrete 3x3 unitary matrix trace (`|Tr| <= 1`
-- proved in YMClaySUNConcreteUnitaryTraceBridgeExact), `identityLinks`
-- still gives `traceActivity ≡ 1ℝ` and refutes universal domination.
------------------------------------------------------------------------

concreteSU3NormalizedTraceAtIdentity :
  (theory : SUN.CertifiedSUNMatrixTheory 3
    (ConcreteRange.ConcreteMatrix 3) ConcreteRange.C.ComplexPair)
  (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
  (normalizer : ℝ) →
  ConcreteBridge.CertifiedSUNConcreteUnitaryTraceAgreement
    {N = 3}
    theory
    (record
      { normalizedRealTrace = Trace.normalizedRealTrace traceData
      ; traceCyclic = Trace.traceCyclic traceData
      })
    normalizer →
  normalizer *ℝ (1ℝ +ℝ (1ℝ +ℝ (1ℝ +ℝ 0ℝ))) ≡ 1ℝ →
  Trace.normalizedRealTrace traceData (SUN.identityM (SUN.operations theory))
  ≡ 1ℝ
concreteSU3NormalizedTraceAtIdentity
    theory traceData normalizer agreement normThreeIsOne =
  trans
    (ConcreteBridge.traceIsConcreteDiagonal agreement
      (SUN.identityM (SUN.operations theory)))
    (trans
      (cong
        (λ m → normalizer *ℝ ConcreteRange.sumFin (λ i → ConcreteRange.C.re (m i i)))
        (ConcreteBridge.identityIsConcrete agreement))
      normThreeIsOne)

concreteSU3VacuumRefutesStepVBackendDomination :
  ∀ {linkCount : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory 3
      (ConcreteRange.ConcreteMatrix 3) ConcreteRange.C.ComplexPair)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (normalizer : ℝ) →
  ConcreteBridge.CertifiedSUNConcreteUnitaryTraceAgreement
    {N = 3}
    theory
    (record
      { normalizedRealTrace = Trace.normalizedRealTrace traceData
      ; traceCyclic = Trace.traceCyclic traceData
      })
    normalizer →
  normalizer *ℝ (1ℝ +ℝ (1ℝ +ℝ (1ℝ +ℝ 0ℝ))) ≡ 1ℝ →
  (exponential : Exp.StrictPositiveRealExponential) →
  Exp.expReal exponential 0ℝ ≡ 1ℝ →
  (n : Nat) (beta : ℝ) →
  (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory)) →
  (decode : Vec (SUN.SUNMatrixElement theory) linkCount →
    Wilson.SUNPeriodicLinks theory n) →
  (divide : ℝ → ℝ → ℝ) →
  (backend : Backend.StepVScalarBackend ℝ) →
  (complete : Backend.CompleteStepVFiniteSumBackend ℝ backend) →
  Backend.kernel backend ≡ realOrderedSemiringKernel →
  1ℝ ≤ℝ Backend.fromNat backend (Backend.animalConstant complete) →
  0ℝ ≤ℝ Backend.expNegative backend (Backend.kappa complete) →
  Phase2BSum.OriginalWilsonSU3ActivityToTraceDominationGap
    _≤ℝ_
    (OriginalWilsonSU3ActivityBridge.traceActivity
      theory traceData exponential n beta oneLink decode divide)
    (λ trace →
      Backend.power (Backend.kernel backend)
        (Backend.expNegative backend (Backend.kappa complete))
        (TracePolymer.tracePolymerTraversalSize trace)) →
  ⊥
concreteSU3VacuumRefutesStepVBackendDomination
    theory traceData normalizer agreement normThreeIsOne
    exponential expZero n beta oneLink decode divide
    backend complete kernelEq animalAtLeastOne stepNonneg =
  OriginalWilsonSU3ActivityBridge.vacuumConfigurationRefutesStepVBackendDomination
    theory traceData exponential n beta oneLink decode divide
    (concreteSU3NormalizedTraceAtIdentity
      theory traceData normalizer agreement normThreeIsOne)
    expZero backend complete kernelEq animalAtLeastOne stepNonneg

------------------------------------------------------------------------
-- Exact Obstruction 3: Trace cyclicity alone cannot force a nonnegative
-- Wilson block deficit (`constantCyclicRealTrace theory (1ℝ +ℝ 1ℝ)`).
------------------------------------------------------------------------

constantCyclicRealTrace :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex) →
    ℝ → Trace.SUNMatrixRealTrace {Scalar = ℝ} theory
constantCyclicRealTrace theory scalar = record
  { normalizedRealTrace = λ _ → scalar
  ; traceCyclic = λ _ _ → refl
  }

private
  twoℝ : ℝ
  twoℝ = 1ℝ +ℝ 1ℝ

  oneMinusTwoPlusOne : (1ℝ -ℝ twoℝ) +ℝ 1ℝ ≡ 0ℝ
  oneMinusTwoPlusOne =
    trans
      (+-comm (1ℝ -ℝ twoℝ) 1ℝ)
      (trans
        (addSubAssoc 1ℝ 1ℝ twoℝ)
        (subSelf twoℝ))

  realSumSixPlaquetteConstant :
    ∀ {A : Set} (xs : List A) (c : ℝ) →
    Wilson.realSumMap xs (λ _ → c) +ℝ Wilson.realSumMap xs (λ _ → 1ℝ)
    ≡ Wilson.realSumMap xs (λ _ → c +ℝ 1ℝ)
  realSumSixPlaquetteConstant [] c = +-identityʳ 0ℝ
  realSumSixPlaquetteConstant (x ∷ xs) c =
    trans
      (+-assoc c (Wilson.realSumMap xs (λ _ → c))
        (1ℝ +ℝ Wilson.realSumMap xs (λ _ → 1ℝ)))
      (trans
        (cong (c +ℝ_)
          (trans
            (sym (+-assoc (Wilson.realSumMap xs (λ _ → c)) 1ℝ
              (Wilson.realSumMap xs (λ _ → 1ℝ))))
            (trans
              (cong (_+ℝ Wilson.realSumMap xs (λ _ → 1ℝ))
                (+-comm (Wilson.realSumMap xs (λ _ → c)) 1ℝ))
              (+-assoc 1ℝ (Wilson.realSumMap xs (λ _ → c))
                (Wilson.realSumMap xs (λ _ → 1ℝ))))))
        (trans
          (sym (+-assoc c 1ℝ
            (Wilson.realSumMap xs (λ _ → c) +ℝ Wilson.realSumMap xs (λ _ → 1ℝ))))
          (cong ((c +ℝ 1ℝ) +ℝ_) (realSumSixPlaquetteConstant xs c))))

  sixOnesPositive :
    ∀ {n} (block : Periodic.PeriodicBlock n) →
    0ℝ <ℝ Wilson.realSumMap (Plaquette.ownedPeriodicPlaquettes block) (λ _ → 1ℝ)
  sixOnesPositive block =
    addPositive zeroLtOne
      (addPositive zeroLtOne
        (addPositive zeroLtOne
          (addPositive zeroLtOne
            (addPositive zeroLtOne
              (subst (0ℝ <ℝ_) (sym (+-identityʳ 1ℝ)) zeroLtOne)))))

constantCyclicBlockDeficitNegative :
  ∀ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (n : Nat)
    (block : Periodic.PeriodicBlock n)
    (links : Wilson.GroupPeriodicLinks (SUN.sunMatrixGroup theory) n) →
  0ℝ ≤ℝ
    Wilson.periodicGroupBlockDeficit
      (SUN.sunMatrixGroup theory)
      (Trace.matrixWilsonValue (constantCyclicRealTrace theory twoℝ))
      (Trace.sunTraceClass (constantCyclicRealTrace theory twoℝ))
      n block links →
  ⊥
constantCyclicBlockDeficitNegative theory n block links deficitNonneg =
  let
    plaqs = Plaquette.ownedPeriodicPlaquettes block
    deficit =
      Wilson.periodicGroupBlockDeficit
        (SUN.sunMatrixGroup theory)
        (Trace.matrixWilsonValue (constantCyclicRealTrace theory twoℝ))
        (Trace.sunTraceClass (constantCyclicRealTrace theory twoℝ))
        n block links
    ones = Wilson.realSumMap plaqs (λ _ → 1ℝ)
    sumIsZero =
      trans
        (realSumSixPlaquetteConstant plaqs (1ℝ -ℝ twoℝ))
        (realSumMapZero plaqs (λ _ → (1ℝ -ℝ twoℝ) +ℝ 1ℝ)
          (λ _ → oneMinusTwoPlusOne))
    onesLeZero =
      subst
        (λ rhs → ones ≤ℝ rhs)
        sumIsZero
        (subst
          (λ lhs → lhs ≤ℝ deficit +ℝ ones)
          (+-identityˡ ones)
          (+-mono-≤ deficitNonneg ≤ℝ-refl))
  in
  notLeOfLt (sixOnesPositive block) onesLeZero

------------------------------------------------------------------------
-- Typed provenance, proof-level status, and Clay promotion boundary.
------------------------------------------------------------------------

traceCarrierBridgeLevel : ProofLevel
traceCarrierBridgeLevel = machineChecked

conditionalActionToTracePowerLevel : ProofLevel
conditionalActionToTracePowerLevel = machineChecked

constantOneActivityObstructionLevel : ProofLevel
constantOneActivityObstructionLevel = machineChecked

vacuumConfigurationQuantifierMismatchLevel : ProofLevel
vacuumConfigurationQuantifierMismatchLevel = machineChecked

constantCyclicDeficitSignObstructionLevel : ProofLevel
constantCyclicDeficitSignObstructionLevel = machineChecked

fullUnconditionalOriginalWilsonActivityToTraceLevel : ProofLevel
fullUnconditionalOriginalWilsonActivityToTraceLevel = conditional

phase2BActivityToTraceObstructionSource : SourceAuthorityDetails
phase2BActivityToTraceObstructionSource = record
  { sourceAuthorityId = balaban-cmp-122
  ; theoremLocator =
      "Phase 2B original-Wilson SU(3) activity vs trace-entropy domination: constructive carrier weld, conditional action-power reduction, and exact counterexamples/quantifier mismatch"
  ; claimRole = consequence-proof
  ; verificationStatus = proved
  ; noClayPromotion = clayYangMillsPromotedIsFalse
  }

clayYangMillsPromotedRemainsFalse : clayYangMillsPromoted ≡ false
clayYangMillsPromotedRemainsFalse = clayYangMillsPromotedIsFalse
