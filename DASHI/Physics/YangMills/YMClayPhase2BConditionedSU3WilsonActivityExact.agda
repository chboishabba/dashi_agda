module DASHI.Physics.YangMills.YMClayPhase2BConditionedSU3WilsonActivityExact where

------------------------------------------------------------------------
-- PHASE 2B: CONDITIONED LARGE-FIELD SU(3) WILSON TRACE ACTIVITY,
-- CONCRETE TRACE-RANGE DEFICIT NONNEGATIVITY, AND MAYER / SMALL-FIELD
-- RG SEPARATION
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
-- Repository owners reused (unchanged):
--   * DASHI/Physics/YangMills/YMClayOriginalWilsonSU3PolymerMapPhase2BExact.agda
--     (`OriginalWilsonSU3Map.activity` and `markedPartition` preserved verbatim)
--   * DASHI/Physics/YangMills/YMClayPhase2BOriginalWilsonActivityToTraceObstructionExact.agda
--     (`traceActivityDominatedByPowerOfActionLowerBound`, `constantCyclicBlockDeficitNegative`,
--     `concreteSU3NormalizedTraceAtIdentity`)
--   * DASHI/Physics/YangMills/YMClayStrictPositiveRealExponentialCoreExact.agda
--   * DASHI/Physics/YangMills/YMClaySUNConcreteUnitaryTraceRangeExact.agda
--   * DASHI/Physics/YangMills/YMClaySUNConcreteUnitaryTraceBridgeExact.agda
--   * DASHI/Physics/YangMills/BalabanFiniteTraceGeometricSummabilityPhase2BExact.agda
--
-- Scope & claim boundary (DASHI Phase 2B bounded cut):
--   1. `DecayingRealExponential` extends `StrictPositiveRealExponential`
--      with `expZero`, `expAdd`, and `expNegativeAntitone`.
--   2. `LargeFieldConditionedTraceConfiguration` restricts configurations on
--      `traceCarrier (suc n)` and `OriginalWilsonSU3Map.Links` via an explicit
--      per-step action lower-bound field, replacing the refuted unconditional
--      universal domination over all `Links`.
--   3. Reuses `traceActivityDominatedByPowerOfActionLowerBound` to derive the
--      geometric step-power bound on conditioned configurations, and verifies
--      that `identityLinks` fails the conditioned predicate whenever `0 < kappa`.
--   4. Nonnegative-deficit boundary:
--      - For an abstract `CertifiedSUNMatrixTheory 3 Matrix Complex` with
--        arbitrary cyclic `SUNMatrixRealTrace`, nonnegative deficit is NOT
--        derivable (cf. `constantCyclicBlockDeficitNegative`); the exact
--        missing inhabitant is exposed as `SU3TraceUpperBoundInhabitant`.
--      - When instantiated to `ConcreteMatrix 3` and `ComplexPair` with
--        `CertifiedSUNConcreteUnitaryTraceAgreement`, the existing producer
--        `concreteSUNMatrixTraceRange` inhabits `SU3TraceUpperBoundInhabitant`
--        and proves nonnegative plaquette, block, and polymer deficits.
--   5. Mayer subtraction (`exp(-S) - 1`) and small-field RG localization are
--      explicitly separated as an `openTarget` field, never a postulate and
--      never a fake KP proof.
--
-- No postulates are added. `clayYangMillsPromoted` remains `false`.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_) 
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Empty using (⊥)
open import Data.List.Base using (length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; subst; sym; trans)
open import Relation.Nullary using (¬_)

open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; -ℝ_; absℝ; _≤ℝ_; _<ℝ_
  ; _/ℝ_
  ; zeroLtOne; strictToNonnegative; positiveAddRight; addPositive; notLeOfLt
  ; ≤ℝ-refl; ≤ℝ-trans; +-mono-≤; mulMonotoneNonnegative
  ; addNonnegative; subNonnegative; mulNonnegative; leAbs
  ; +-identityˡ; +-identityʳ; +-assoc; *-comm; *-distribˡ-+; mulOneʳ; mulZeroʳ; mulZeroˡ
  ; divℝ-lt-one
  )
open import DASHI.Geometry.Gauge.SUNPrimitives using
  (clayYangMillsPromoted; clayYangMillsPromotedIsFalse)
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  ( ProofLevel; Evidence; NamedClaim; namedClaim
  ; machineChecked; conditional; conjectural
  ; checkedEvidence
  )
open import DASHI.Physics.YangMills.YMSourceAuthoritySurface using
  ( SourceAuthorityDetails; VerificationStatus; ClaimRole
  ; balaban-cmp-122; consequence-proof
  )
import DASHI.Physics.YangMills.CompactLieProofLevel as ProofLevelMod
import DASHI.Physics.YangMills.YMSourceAuthoritySurface as SourceSurface

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanClayT2PeriodicBlockPolymerCarrierExact as Periodic
import DASHI.Physics.YangMills.BalabanClayGate4LiteralPeriodicPlaquetteWitnessExact as Plaquette
import DASHI.Physics.YangMills.BalabanPeriodicTracePolymerExact as TracePolymer
import DASHI.Physics.YangMills.BalabanRootedPolymerWordEntropyExact as Entropy
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceCoreExact as TraceCore
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Wilson
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YMClaySUNConcreteUnitaryTraceRangeExact as ConcreteRange
import DASHI.Physics.YangMills.YMClaySUNConcreteUnitaryTraceBridgeExact as ConcreteBridge
import DASHI.Physics.YangMills.BalabanFiniteTraceGeometricSummabilityPhase2BExact as Phase2BSum
import DASHI.Physics.YangMills.BalabanStepVFiniteGeometricBackendExact as Backend
import DASHI.Physics.YangMills.YMClayPhase2BOriginalWilsonActivityToTraceObstructionExact as Phase2BObs

private
  replaceLeft≤ : ∀ {left right bound : ℝ} →
    left ≡ right → left ≤ℝ bound → right ≤ℝ bound
  replaceLeft≤ refl proof = proof

  replaceRight≤ : ∀ {lower left right : ℝ} →
    left ≡ right → lower ≤ℝ left → lower ≤ℝ right
  replaceRight≤ refl proof = proof

  natScaleAddℝ : ∀ count₁ count₂ value →
    Phase2BObs.natScaleℝ (count₁ + count₂) value
    ≡ Phase2BObs.natScaleℝ count₁ value +ℝ
      Phase2BObs.natScaleℝ count₂ value
  natScaleAddℝ zero count₂ value = sym (+-identityˡ (Phase2BObs.natScaleℝ count₂ value))
  natScaleAddℝ (suc count₁) count₂ value =
    trans
      (cong (value +ℝ_) (natScaleAddℝ count₁ count₂ value))
      (sym (+-assoc value (Phase2BObs.natScaleℝ count₁ value)
        (Phase2BObs.natScaleℝ count₂ value)))

  natScaleCountMulℝ : ∀ count₁ count₂ value →
    Phase2BObs.natScaleℝ (count₁ * count₂) value
    ≡ Phase2BObs.natScaleℝ count₁
        (Phase2BObs.natScaleℝ count₂ value)
  natScaleCountMulℝ zero count₂ value = refl
  natScaleCountMulℝ (suc count₁) count₂ value =
    trans
      (natScaleAddℝ count₂ (count₁ * count₂) value)
      (cong (Phase2BObs.natScaleℝ count₂ value +ℝ_)
        (natScaleCountMulℝ count₁ count₂ value))

  natScaleScalarMulℝ : ∀ count left right →
    Phase2BObs.natScaleℝ count (left *ℝ right)
    ≡ left *ℝ Phase2BObs.natScaleℝ count right
  natScaleScalarMulℝ zero left right = sym (mulZeroʳ left)
  natScaleScalarMulℝ (suc count) left right =
    trans
      (cong ((left *ℝ right) +ℝ_)
        (natScaleScalarMulℝ count left right))
      (sym (*-distribˡ-+ left right
        (Phase2BObs.natScaleℝ count right)))

  repeatedSumMatchesNatScaleℝ : ∀ count value →
    Phase2BSum.repeatedSum Phase2BObs.realOrderedSemiringKernel count value
    ≡ Phase2BObs.natScaleℝ count value
  repeatedSumMatchesNatScaleℝ zero value = refl
  repeatedSumMatchesNatScaleℝ (suc count) value =
    cong (value +ℝ_) (repeatedSumMatchesNatScaleℝ count value)

  realPowerNonnegativeℝ : ∀ {value : ℝ} →
    0ℝ ≤ℝ value → ∀ count →
    0ℝ ≤ℝ Phase2BObs.realPower value count
  realPowerNonnegativeℝ 0≤value zero = strictToNonnegative zeroLtOne
  realPowerNonnegativeℝ 0≤value (suc count) =
    mulNonnegative 0≤value (realPowerNonnegativeℝ 0≤value count)

  realPowerMonotoneℝ : ∀ {left right : ℝ} →
    0ℝ ≤ℝ left → left ≤ℝ right → ∀ count →
    Phase2BObs.realPower left count ≤ℝ Phase2BObs.realPower right count
  realPowerMonotoneℝ 0≤left left≤right zero = ≤ℝ-refl
  realPowerMonotoneℝ 0≤left left≤right (suc count) =
    mulMonotoneNonnegative
      0≤left left≤right
      (realPowerNonnegativeℝ 0≤left count)
      (realPowerMonotoneℝ 0≤left left≤right count)

  natScalePow8PowerIdentityℝ : ∀ value count →
    Phase2BObs.natScaleℝ (Entropy.pow8 count)
      (Phase2BObs.realPower value count)
    ≡ Phase2BObs.realPower
        (Phase2BObs.natScaleℝ Entropy.eight value)
        count
  natScalePow8PowerIdentityℝ value zero =
    trans
      (cong (Phase2BObs.natScaleℝ 1)
        refl)
      (+-identityʳ 1ℝ)
  natScalePow8PowerIdentityℝ value (suc count) =
    let
      q = Phase2BObs.realPower value count
      a = Phase2BObs.natScaleℝ Entropy.eight value
      ih = natScalePow8PowerIdentityℝ value count
    in
    trans
      (natScaleCountMulℝ Entropy.eight (Entropy.pow8 count)
        (value *ℝ q))
      (trans
        (cong (Phase2BObs.natScaleℝ Entropy.eight)
          (natScaleScalarMulℝ (Entropy.pow8 count) value q))
        (trans
          (cong (λ r → Phase2BObs.natScaleℝ Entropy.eight
            (value *ℝ r)) ih)
          (trans
            (cong (Phase2BObs.natScaleℝ Entropy.eight)
              (*-comm value (Phase2BObs.realPower a count)))
            (trans
              (natScaleScalarMulℝ Entropy.eight
                (Phase2BObs.realPower a count) value)
              (*-comm (Phase2BObs.realPower a count) a)))))

------------------------------------------------------------------------
-- (1) Decaying real exponential extension carrying expZero, expAdd,
--     and expNegativeAntitone.
------------------------------------------------------------------------

record DecayingRealExponential : Set₁ where
  field
    positive : Exp.StrictPositiveRealExponential
    expZero : Exp.expReal positive 0ℝ ≡ 1ℝ
    expAdd : ∀ left right →
      Exp.expReal positive (left +ℝ right)
      ≡ Exp.expReal positive left *ℝ Exp.expReal positive right
    expNegativeAntitone : ∀ {lower upper : ℝ} →
      lower ≤ℝ upper →
      Exp.expReal positive (-ℝ upper)
      ≤ℝ Exp.expReal positive (-ℝ lower)

  expRealDec : ℝ → ℝ
  expRealDec = Exp.expReal positive

  expPositiveDec : ∀ value → 0ℝ <ℝ expRealDec value
  expPositiveDec = Exp.expPositive positive

  expNonnegativeDec : ∀ value → 0ℝ ≤ℝ expRealDec value
  expNonnegativeDec = Exp.expNonnegative positive

open DecayingRealExponential public

expNegativeLeOneOfNonneg :
  (decayExp : DecayingRealExponential) →
  ∀ {x : ℝ} → 0ℝ ≤ℝ x →
  expRealDec decayExp (-ℝ x) ≤ℝ 1ℝ
expNegativeLeOneOfNonneg decayExp {x = x} 0≤x =
  subst
    (λ rhs → expRealDec decayExp (-ℝ x) ≤ℝ rhs)
    (trans
      (cong (expRealDec decayExp) Phase2BObs.negZeroℝ)
      (expZero decayExp))
    (expNegativeAntitone decayExp 0≤x)

expNegativePowerNonneg :
  (decayExp : DecayingRealExponential) →
  ∀ (x : ℝ) (k : Nat) →
  0ℝ ≤ℝ Phase2BObs.realPower (expRealDec decayExp (-ℝ x)) k
expNegativePowerNonneg decayExp x zero =
  strictToNonnegative zeroLtOne
expNegativePowerNonneg decayExp x (suc k) =
  mulNonnegative
    (expNonnegativeDec decayExp (-ℝ x))
    (expNegativePowerNonneg decayExp x k)

------------------------------------------------------------------------
-- (1b) Concrete mathematical obstructions for the 1/16000 one-step
--      threshold without a quantitative exponential & weak-coupling
--      hypothesis.
------------------------------------------------------------------------

constantOneDecayingExponential : DecayingRealExponential
constantOneDecayingExponential = record
  { positive = Exp.constantOneExponential
  ; expZero = refl
  ; expAdd = λ _ _ → sym (mulOneʳ 1ℝ)
  ; expNegativeAntitone = λ _ → ≤ℝ-refl
  }

private
  natScaleOnePositive : ∀ k → 0ℝ <ℝ Phase2BObs.natScaleℝ (suc k) 1ℝ
  natScaleOnePositive zero =
    subst (0ℝ <ℝ_) (sym (+-identityʳ 1ℝ)) zeroLtOne
  natScaleOnePositive (suc k) =
    addPositive zeroLtOne (natScaleOnePositive k)

oneOver16000LtOne :
  (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ) <ℝ 1ℝ
oneOver16000LtOne =
  divℝ-lt-one
    (positiveAddRight (natScaleOnePositive 15998))
    (natScaleOnePositive 15999)

constantOneRefutesOneStepThreshold :
  ∀ (beta epsilon : ℝ) →
  ¬ (expRealDec constantOneDecayingExponential (-ℝ (beta *ℝ epsilon))
      ≤ℝ (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ))
constantOneRefutesOneStepThreshold beta epsilon bound =
  notLeOfLt oneOver16000LtOne bound

zeroBetaRefutesOneStepThreshold :
  (decayExp : DecayingRealExponential) →
  ∀ (epsilon : ℝ) →
  ¬ (expRealDec decayExp (-ℝ (0ℝ *ℝ epsilon))
      ≤ℝ (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ))
zeroBetaRefutesOneStepThreshold decayExp epsilon bound =
  let
    lhsEq : expRealDec decayExp (-ℝ (0ℝ *ℝ epsilon)) ≡ 1ℝ
    lhsEq =
      trans
        (cong (expRealDec decayExp)
          (trans
            (cong (-ℝ_) (mulZeroˡ epsilon))
            Phase2BObs.negZeroℝ))
        (expZero decayExp)
  in
  notLeOfLt oneOver16000LtOne (subst (_≤ℝ (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ)) lhsEq bound)

private
  natScaleZeroIsZero : ∀ k → Phase2BObs.natScaleℝ k 0ℝ ≡ 0ℝ
  natScaleZeroIsZero zero = refl
  natScaleZeroIsZero (suc k) =
    trans
      (cong (0ℝ +ℝ_) (natScaleZeroIsZero k))
      (+-identityʳ 0ℝ)

  realPowerOneIsOne : ∀ k → Phase2BObs.realPower 1ℝ k ≡ 1ℝ
  realPowerOneIsOne zero = refl
  realPowerOneIsOne (suc k) =
    trans
      (cong (1ℝ *ℝ_) (realPowerOneIsOne k))
      (mulOneʳ 1ℝ)

  realSumMapNonnegative :
    ∀ {A : Set} (xs : List A) (f : A → ℝ) →
    (∀ x → 0ℝ ≤ℝ f x) →
    0ℝ ≤ℝ Wilson.realSumMap xs f
  realSumMapNonnegative [] f _ = ≤ℝ-refl
  realSumMapNonnegative (x ∷ xs) f nonneg =
    addNonnegative (nonneg x) (realSumMapNonnegative xs f nonneg)

  realSumMapLowerBoundFromMember :
    ∀ {A : Set} (xs : List A) (f : A → ℝ) (epsilon : ℝ) →
    (∀ x → 0ℝ ≤ℝ f x) →
    ∀ {x : A} → x Torus.∈ xs →
    epsilon ≤ℝ f x →
    epsilon ≤ℝ Wilson.realSumMap xs f
  realSumMapLowerBoundFromMember (x ∷ xs) f epsilon nonneg Torus.here eps≤fx =
    subst
      (λ lhs → lhs ≤ℝ f x +ℝ Wilson.realSumMap xs f)
      (+-identityʳ epsilon)
      (+-mono-≤ eps≤fx (realSumMapNonnegative xs f nonneg))
  realSumMapLowerBoundFromMember (y ∷ xs) f epsilon nonneg (Torus.there x∈xs) eps≤fx =
    subst
      (λ lhs → lhs ≤ℝ f y +ℝ Wilson.realSumMap xs f)
      (+-identityˡ epsilon)
      (+-mono-≤ (nonneg y)
        (realSumMapLowerBoundFromMember xs f epsilon nonneg x∈xs eps≤fx))

  natScaleℝNonnegative :
    ∀ (k : Nat) {x : ℝ} →
    0ℝ ≤ℝ x →
    0ℝ ≤ℝ Phase2BObs.natScaleℝ k x
  natScaleℝNonnegative zero _ = ≤ℝ-refl
  natScaleℝNonnegative (suc k) 0≤x =
    addNonnegative 0≤x (natScaleℝNonnegative k 0≤x)

  natScaleℝMonotone :
    ∀ (k : Nat) {left right : ℝ} →
    left ≤ℝ right →
    Phase2BObs.natScaleℝ k left ≤ℝ Phase2BObs.natScaleℝ k right
  natScaleℝMonotone zero left≤right = ≤ℝ-refl
  natScaleℝMonotone (suc k) left≤right =
    +-mono-≤ left≤right (natScaleℝMonotone k left≤right)

  natScaleℝLeSuc :
    ∀ (k : Nat) {x : ℝ} →
    0ℝ ≤ℝ x →
    Phase2BObs.natScaleℝ k x ≤ℝ Phase2BObs.natScaleℝ (suc k) x
  natScaleℝLeSuc k {x} 0≤x =
    subst
      (λ lhs → lhs ≤ℝ x +ℝ Phase2BObs.natScaleℝ k x)
      (+-identityˡ (Phase2BObs.natScaleℝ k x))
      (+-mono-≤ 0≤x ≤ℝ-refl)

  natScaleℝMulLeft :
    ∀ (k : Nat) (beta x : ℝ) →
    Phase2BObs.natScaleℝ k (beta *ℝ x)
    ≡ beta *ℝ Phase2BObs.natScaleℝ k x
  natScaleℝMulLeft zero beta x = sym (mulZeroʳ beta)
  natScaleℝMulLeft (suc k) beta x =
    trans
      (cong ((beta *ℝ x) +ℝ_) (natScaleℝMulLeft k beta x))
      (sym (*-distribˡ-+ beta x (Phase2BObs.natScaleℝ k x)))

asCoreTraceData :
  ∀ {Matrix Complex : Set} {N : Nat}
    {theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex} →
  Trace.SUNMatrixRealTrace {Scalar = ℝ} theory →
  TraceCore.SUNMatrixRealTrace {Scalar = ℝ} theory
asCoreTraceData traceData = record
  { normalizedRealTrace = Trace.normalizedRealTrace traceData
  ; traceCyclic = Trace.traceCyclic traceData
  }

------------------------------------------------------------------------
-- (4a) Exact missing inhabitant for abstract SU(3) trace-range /
--      nonnegative Wilson deficit.
------------------------------------------------------------------------

record SU3TraceUpperBoundInhabitant
    {Matrix Complex : Set}
    (theory : SUN.CertifiedSUNMatrixTheory 3 Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory) : Set where
  field
    matrixWilsonTraceLeOne :
      ∀ (U : SUN.SUNMatrixElement theory) →
      Trace.matrixWilsonValue traceData U ≤ℝ 1ℝ

open SU3TraceUpperBoundInhabitant public

su3TraceUpperBoundFromAbsRange :
  ∀ {Matrix Complex : Set}
    (theory : SUN.CertifiedSUNMatrixTheory 3 Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory) →
  (∀ (U : SUN.SUNMatrixElement theory) →
    absℝ (Trace.matrixWilsonValue traceData U) ≤ℝ 1ℝ) →
  SU3TraceUpperBoundInhabitant theory traceData
su3TraceUpperBoundFromAbsRange theory traceData absRange = record
  { matrixWilsonTraceLeOne = λ U →
      ≤ℝ-trans (leAbs (Trace.matrixWilsonValue traceData U)) (absRange U)
  }

abstractTraceCyclicityInsufficientForDeficitNonneg :
  ∀ {Matrix Complex : Set}
    (theory : SUN.CertifiedSUNMatrixTheory 3 Matrix Complex)
    (n : Nat)
    (block : Periodic.PeriodicBlock n)
    (links : Wilson.GroupPeriodicLinks (SUN.sunMatrixGroup theory) n) →
  ¬ (0ℝ ≤ℝ
      Wilson.periodicGroupBlockDeficit
        (SUN.sunMatrixGroup theory)
        (Trace.matrixWilsonValue
          (Phase2BObs.constantCyclicRealTrace theory (1ℝ +ℝ 1ℝ)))
        (Trace.sunTraceClass
          (Phase2BObs.constantCyclicRealTrace theory (1ℝ +ℝ 1ℝ)))
        n block links)
abstractTraceCyclicityInsufficientForDeficitNonneg =
  Phase2BObs.constantCyclicBlockDeficitNegative

------------------------------------------------------------------------
-- (5) Mayer subtraction & small-field RG separation boundary
--     (explicitly an `openTarget` field, never a postulate or fake KP).
------------------------------------------------------------------------

record MayerSmallFieldRGBoundary
    (MayerSubtractionAndSmallFieldRG : Set) : Set₁ where
  field
    mayerSmallFieldRGClaim : NamedClaim
    mayerSmallFieldRGEvidence :
      Evidence MayerSubtractionAndSmallFieldRG conjectural
    mayerSmallFieldRGStatus : VerificationStatus
    mayerSmallFieldRGSource : SourceAuthorityDetails

mkMayerSmallFieldRGBoundary :
  (MayerSubtractionAndSmallFieldRG : Set) →
  MayerSmallFieldRGBoundary MayerSubtractionAndSmallFieldRG
mkMayerSmallFieldRGBoundary MayerSubtractionAndSmallFieldRG = record
  { mayerSmallFieldRGClaim = namedClaim
      "Phase 2B Mayer subtraction (exp(-S) - 1) and small-field Gaussian RG localization"
      MayerSubtractionAndSmallFieldRG
      conjectural
      ProofLevelMod.openTarget
  ; mayerSmallFieldRGEvidence = ProofLevelMod.openTarget
  ; mayerSmallFieldRGStatus = SourceSurface.openTarget
  ; mayerSmallFieldRGSource = record
      { sourceAuthorityId = balaban-cmp-122
      ; theoremLocator =
          "Mayer subtraction e^(-S)-1 and small-field RG fluctuation localization separated from large-field trace bound"
      ; claimRole = consequence-proof
      ; verificationStatus = SourceSurface.openTarget
      ; noClayPromotion = clayYangMillsPromotedIsFalse
      }
  }

------------------------------------------------------------------------
-- (2) & (3) Conditioned SU(3) Wilson activity predicate on traceCarrier
-- and Links, reusing `OriginalWilsonSU3Map` and
-- `traceActivityDominatedByPowerOfActionLowerBound`.
------------------------------------------------------------------------

module ConditionedSU3WilsonActivity
    {Matrix Complex : Set} {linkCount : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory 3 Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (decayExp : DecayingRealExponential)
    (n : Nat) (beta : ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (decode : Vec (SUN.SUNMatrixElement theory) linkCount →
      Wilson.SUNPeriodicLinks theory n)
    (divide : ℝ → ℝ → ℝ)
  where

  open Phase2BObs.OriginalWilsonSU3ActivityBridge
    theory traceData (positive decayExp) n beta oneLink decode divide public

  traceDeficit : Phase2BSum.traceCarrier (suc n) → Links → ℝ
  traceDeficit trace links =
    Wilson.periodicGroupPolymerDeficit
      (SUN.sunMatrixGroup theory)
      (Trace.matrixWilsonValue traceData)
      (Trace.sunTraceClass traceData)
      n (tracePolymerAsWilsonPolymer trace) links

  traceAction : Phase2BSum.traceCarrier (suc n) → Links → ℝ
  traceAction trace links = beta *ℝ traceDeficit trace links

  ----------------------------------------------------------------------
  -- Literal large-field / conditioned trace configuration predicate
  -- tied to `traceCarrier (suc n)` and `Links`, carrying the explicit
  -- per-step action lower-bound field.
  ----------------------------------------------------------------------

  record LargeFieldConditionedTraceConfiguration
      (kappa : ℝ)
      (trace : Phase2BSum.traceCarrier (suc n))
      (links : Links) : Set where
    field
      perStepActionLowerBound :
        Phase2BObs.natScaleℝ (TracePolymer.tracePolymerTraversalSize trace) kappa
        ≤ℝ traceAction trace links

  open LargeFieldConditionedTraceConfiguration public

  ----------------------------------------------------------------------
  -- Reuses `traceActivityDominatedByPowerOfActionLowerBound` on the
  -- conditioned configuration predicate (no universal `Links` bound).
  ----------------------------------------------------------------------

  conditionedTraceActivityBound :
    ∀ (kappa : ℝ)
      (trace : Phase2BSum.traceCarrier (suc n))
      (links : Links) →
    LargeFieldConditionedTraceConfiguration kappa trace links →
    traceActivity trace links
    ≤ℝ Phase2BObs.realPower
        (expRealDec decayExp (-ℝ kappa))
        (TracePolymer.tracePolymerTraversalSize trace)
  conditionedTraceActivityBound kappa trace links conditioned =
    traceActivityDominatedByPowerOfActionLowerBound
      (expZero decayExp)
      (expAdd decayExp)
      (expNegativeAntitone decayExp)
      kappa trace links
      (perStepActionLowerBound conditioned)

  ----------------------------------------------------------------------
  -- Exact conditioned domination surface replacing the refuted
  -- unconditional `OriginalWilsonSU3ActivityToTraceDominationGap`.
  ----------------------------------------------------------------------

  record ConditionedSU3ActivityToTraceDomination (kappa : ℝ) : Set where
    field
      conditionedActivityBound :
        ∀ (trace : Phase2BSum.traceCarrier (suc n))
          (links : Links) →
        LargeFieldConditionedTraceConfiguration kappa trace links →
        traceActivity trace links
        ≤ℝ Phase2BObs.realPower
            (expRealDec decayExp (-ℝ kappa))
            (TracePolymer.tracePolymerTraversalSize trace)

  conditionedDominationFromDecayExp :
    ∀ (kappa : ℝ) →
    ConditionedSU3ActivityToTraceDomination kappa
  conditionedDominationFromDecayExp kappa = record
    { conditionedActivityBound = conditionedTraceActivityBound kappa
    }

  ----------------------------------------------------------------------
  -- Sanity check: `identityLinks` fails the large-field conditioned
  -- predicate on `unitTrace` whenever `0 < kappa` and `Tr(I_3)/3 = 1`.
  ----------------------------------------------------------------------

  identityLinksNotConditionedAtPositiveKappa :
    Trace.normalizedRealTrace traceData (SUN.identityM (SUN.operations theory)) ≡ 1ℝ →
    ∀ (kappa : ℝ) →
    0ℝ <ℝ kappa →
    ¬ LargeFieldConditionedTraceConfiguration kappa unitTrace identityLinks
  identityLinksNotConditionedAtPositiveKappa traceIdOne kappa 0<kappa conditioned =
    let
      lhsEq : Phase2BObs.natScaleℝ (TracePolymer.tracePolymerTraversalSize unitTrace) kappa ≡ kappa
      lhsEq = +-identityʳ kappa

      rhsEq : traceAction unitTrace identityLinks ≡ 0ℝ
      rhsEq =
        trans
          (cong (beta *ℝ_)
            (identityPolymerDeficitZero traceIdOne
              (tracePolymerAsWilsonPolymer unitTrace)))
          (mulZeroʳ beta)

      kappaLeZero : kappa ≤ℝ 0ℝ
      kappaLeZero =
        subst
          (λ lhs → lhs ≤ℝ 0ℝ)
          lhsEq
          (subst
            (λ rhs →
              Phase2BObs.natScaleℝ
                (TracePolymer.tracePolymerTraversalSize unitTrace) kappa
              ≤ℝ rhs)
            rhsEq
            (perStepActionLowerBound conditioned))
    in
    notLeOfLt 0<kappa kappaLeZero

  ----------------------------------------------------------------------
  -- Conditional nonnegative-deficit lemmas from the exact missing
  -- trace-upper-bound inhabitant.
  ----------------------------------------------------------------------

  plaquetteDeficitNonnegOfUpperBound :
    SU3TraceUpperBoundInhabitant theory traceData →
    ∀ p (links : Links) →
    0ℝ ≤ℝ
      (1ℝ -ℝ
        Trace.matrixWilsonValue traceData
          (Wilson.periodicGroupPositivePlaquette
            (SUN.sunMatrixGroup theory) n links p))
  plaquetteDeficitNonnegOfUpperBound upperBound p links =
    subNonnegative
      (matrixWilsonTraceLeOne upperBound
        (Wilson.periodicGroupPositivePlaquette
          (SUN.sunMatrixGroup theory) n links p))

  blockDeficitNonnegOfUpperBound :
    SU3TraceUpperBoundInhabitant theory traceData →
    ∀ (block : Periodic.PeriodicBlock n) (links : Links) →
    0ℝ ≤ℝ
      Wilson.periodicGroupBlockDeficit
        (SUN.sunMatrixGroup theory)
        (Trace.matrixWilsonValue traceData)
        (Trace.sunTraceClass traceData)
        n block links
  blockDeficitNonnegOfUpperBound upperBound block links =
    realSumMapNonnegative
      (Plaquette.ownedPeriodicPlaquettes block)
      (λ p →
        1ℝ -ℝ
          Trace.matrixWilsonValue traceData
            (Wilson.periodicGroupPositivePlaquette
              (SUN.sunMatrixGroup theory) n links p))
      (λ p → plaquetteDeficitNonnegOfUpperBound upperBound p links)

  polymerDeficitNonnegOfUpperBound :
    SU3TraceUpperBoundInhabitant theory traceData →
    ∀ (polymer : Carrier) (links : Links) →
    0ℝ ≤ℝ
      Wilson.periodicGroupPolymerDeficit
        (SUN.sunMatrixGroup theory)
        (Trace.matrixWilsonValue traceData)
        (Trace.sunTraceClass traceData)
        n polymer links
  polymerDeficitNonnegOfUpperBound upperBound [] links = ≤ℝ-refl
  polymerDeficitNonnegOfUpperBound upperBound (block ∷ polymer) links =
    addNonnegative
      (blockDeficitNonnegOfUpperBound upperBound block links)
      (polymerDeficitNonnegOfUpperBound upperBound polymer links)

  traceDeficitNonnegOfUpperBound :
    SU3TraceUpperBoundInhabitant theory traceData →
    ∀ (trace : Phase2BSum.traceCarrier (suc n)) (links : Links) →
    0ℝ ≤ℝ traceDeficit trace links
  traceDeficitNonnegOfUpperBound upperBound trace links =
    polymerDeficitNonnegOfUpperBound upperBound
      (tracePolymerAsWilsonPolymer trace) links

  ----------------------------------------------------------------------
  -- Literal SU(3) large-plaquette / large-block threshold and list-sum
  -- transport into `LargeFieldConditionedTraceConfiguration`.
  --
  -- Note on quantifiers: `traceCarrier (suc n)` (`PeriodicTracePolymer`)
  -- only carries `(root, directions)` and has no gauge-link quantifier.
  -- Deriving `natScaleℝ traversalSize (beta * epsilon) <= traceAction`
  -- therefore requires an explicit all-block witness `AllTraceBlocksLarge`
  -- over `tracePolymerAsWilsonPolymer trace`.
  ----------------------------------------------------------------------

  SU3LargePlaquette :
    ℝ → Plaquette.PeriodicPlaquette n → Links → Set
  SU3LargePlaquette epsilon p links =
    epsilon ≤ℝ
      (1ℝ -ℝ
        Trace.matrixWilsonValue traceData
          (Wilson.periodicGroupPositivePlaquette
            (SUN.sunMatrixGroup theory) n links p))

  SU3LargeBlock :
    ℝ → Periodic.PeriodicBlock n → Links → Set
  SU3LargeBlock epsilon block links =
    Σ (Plaquette.PeriodicPlaquette n) λ p →
      Σ (p Torus.∈ Plaquette.ownedPeriodicPlaquettes block) λ _ →
        SU3LargePlaquette epsilon p links

  su3LargeBlockFromPlane :
    ∀ {epsilon : ℝ} {block : Periodic.PeriodicBlock n} {links : Links}
      (plane : Plaquette.PositivePlane4) →
    SU3LargePlaquette epsilon (Plaquette.periodicPlaquetteAt block plane) links →
    SU3LargeBlock epsilon block links
  su3LargeBlockFromPlane {block = block} plane largePlaq =
    ( Plaquette.periodicPlaquetteAt block plane
    , ( Plaquette.ownedPeriodicPlaquettesComplete block plane
      , largePlaq
      )
    )

  AllTraceBlocksLarge :
    ℝ → Carrier → Links → Set
  AllTraceBlocksLarge epsilon polymer links =
    ∀ {block : Periodic.PeriodicBlock n} →
    block Torus.∈ polymer →
    SU3LargeBlock epsilon block links

  singleLargePlaquetteBlockDeficitLowerBound :
    SU3TraceUpperBoundInhabitant theory traceData →
    ∀ (epsilon : ℝ) (block : Periodic.PeriodicBlock n) (links : Links) →
    SU3LargeBlock epsilon block links →
    epsilon ≤ℝ
      Wilson.periodicGroupBlockDeficit
        (SUN.sunMatrixGroup theory)
        (Trace.matrixWilsonValue traceData)
        (Trace.sunTraceClass traceData)
        n block links
  singleLargePlaquetteBlockDeficitLowerBound upperBound epsilon block links
      (_ , (p∈owned , eps≤p)) =
    realSumMapLowerBoundFromMember
      (Plaquette.ownedPeriodicPlaquettes block)
      (λ p →
        1ℝ -ℝ
          Trace.matrixWilsonValue traceData
            (Wilson.periodicGroupPositivePlaquette
              (SUN.sunMatrixGroup theory) n links p))
      epsilon
      (λ p → plaquetteDeficitNonnegOfUpperBound upperBound p links)
      p∈owned
      eps≤p

  polymerDeficitLowerBoundOfAllLargeBlocks :
    SU3TraceUpperBoundInhabitant theory traceData →
    ∀ (epsilon : ℝ) (polymer : Carrier) (links : Links) →
    AllTraceBlocksLarge epsilon polymer links →
    Phase2BObs.natScaleℝ (length polymer) epsilon
    ≤ℝ Wilson.periodicGroupPolymerDeficit
        (SUN.sunMatrixGroup theory)
        (Trace.matrixWilsonValue traceData)
        (Trace.sunTraceClass traceData)
        n polymer links
  polymerDeficitLowerBoundOfAllLargeBlocks upperBound epsilon [] links _ =
    ≤ℝ-refl
  polymerDeficitLowerBoundOfAllLargeBlocks upperBound epsilon (block ∷ polymer) links allLarge =
    +-mono-≤
      (singleLargePlaquetteBlockDeficitLowerBound
        upperBound epsilon block links (allLarge Torus.here))
      (polymerDeficitLowerBoundOfAllLargeBlocks upperBound epsilon polymer links
        (λ mem → allLarge (Torus.there mem)))

  traceDeficitLowerBoundOfAllLargeBlocks :
    SU3TraceUpperBoundInhabitant theory traceData →
    ∀ (epsilon : ℝ)
      (trace : Phase2BSum.traceCarrier (suc n))
      (links : Links) →
    0ℝ ≤ℝ epsilon →
    AllTraceBlocksLarge epsilon (tracePolymerAsWilsonPolymer trace) links →
    Phase2BObs.natScaleℝ (TracePolymer.tracePolymerTraversalSize trace) epsilon
    ≤ℝ traceDeficit trace links
  traceDeficitLowerBoundOfAllLargeBlocks upperBound epsilon trace links 0≤eps allLarge =
    ≤ℝ-trans
      (natScaleℝLeSuc (TracePolymer.tracePolymerTraversalSize trace) 0≤eps)
      (subst
        (λ len → Phase2BObs.natScaleℝ len epsilon ≤ℝ traceDeficit trace links)
        (tracePolymerLength trace)
        (polymerDeficitLowerBoundOfAllLargeBlocks upperBound epsilon
          (tracePolymerAsWilsonPolymer trace) links allLarge))

  conditionedTraceFromAllLargeBlocks :
    SU3TraceUpperBoundInhabitant theory traceData →
    0ℝ ≤ℝ beta →
    ∀ (epsilon : ℝ)
      (trace : Phase2BSum.traceCarrier (suc n))
      (links : Links) →
    0ℝ ≤ℝ epsilon →
    AllTraceBlocksLarge epsilon (tracePolymerAsWilsonPolymer trace) links →
    LargeFieldConditionedTraceConfiguration (beta *ℝ epsilon) trace links
  conditionedTraceFromAllLargeBlocks upperBound 0≤beta epsilon trace links 0≤eps allLarge =
    let
      k = TracePolymer.tracePolymerTraversalSize trace
      deficitBound =
        traceDeficitLowerBoundOfAllLargeBlocks upperBound epsilon trace links 0≤eps allLarge
      scaledBound =
        mulMonotoneNonnegative
          0≤beta ≤ℝ-refl
          (natScaleℝNonnegative k 0≤eps) deficitBound
    in
    record
      { perStepActionLowerBound =
          subst
            (λ lhs → lhs ≤ℝ traceAction trace links)
            (sym (natScaleℝMulLeft k beta epsilon))
            scaledBound
      }

  ----------------------------------------------------------------------
  -- Separated openTarget boundary for Mayer subtraction and small-field
  -- RG localization on the same `OriginalWilsonSU3Map` object.
  ----------------------------------------------------------------------

  record Phase2BConditionedActivityCut : Set₁ where
    field
      kappa : ℝ
      conditionedBound : ConditionedSU3ActivityToTraceDomination kappa
      missingDeficitInhabitant :
        SU3TraceUpperBoundInhabitant theory traceData
      mayerAndSmallFieldRGTarget : Set
      mayerAndSmallFieldRGBoundary :
        MayerSmallFieldRGBoundary mayerAndSmallFieldRGTarget

------------------------------------------------------------------------
-- (3) & (4b) Concrete SU(3) unitary trace-range specialization:
-- `concreteSUNMatrixTraceRange` suffices to discharge the trace upper
-- bound and prove nonnegative plaquette, block, and polymer deficits.
------------------------------------------------------------------------

module ConcreteSU3ConditionedWilsonActivity
    {linkCount : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory 3
      (ConcreteRange.ConcreteMatrix 3) ConcreteRange.C.ComplexPair)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (normalizer : ℝ)
    (agreement : ConcreteBridge.CertifiedSUNConcreteUnitaryTraceAgreement
      {N = 3} theory (asCoreTraceData traceData) normalizer)
    (decayExp : DecayingRealExponential)
    (n : Nat) (beta : ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (decode : Vec (SUN.SUNMatrixElement theory) linkCount →
      Wilson.SUNPeriodicLinks theory n)
    (divide : ℝ → ℝ → ℝ)
  where

  open ConditionedSU3WilsonActivity
    theory traceData decayExp n beta oneLink decode divide public

  concreteSU3TraceRange :
    ∀ (U : SUN.SUNMatrixElement theory) →
    absℝ (Trace.matrixWilsonValue traceData U) ≤ℝ 1ℝ
  concreteSU3TraceRange =
    ConcreteBridge.concreteSUNMatrixTraceRange
      theory (asCoreTraceData traceData) normalizer agreement

  concreteSU3TraceUpperBound : SU3TraceUpperBoundInhabitant theory traceData
  concreteSU3TraceUpperBound =
    su3TraceUpperBoundFromAbsRange theory traceData concreteSU3TraceRange

  concreteSU3BlockDeficitNonneg :
    ∀ (block : Periodic.PeriodicBlock n) (links : Links) →
    0ℝ ≤ℝ
      Wilson.periodicGroupBlockDeficit
        (SUN.sunMatrixGroup theory)
        (Trace.matrixWilsonValue traceData)
        (Trace.sunTraceClass traceData)
        n block links
  concreteSU3BlockDeficitNonneg =
    blockDeficitNonnegOfUpperBound concreteSU3TraceUpperBound

  concreteSU3PolymerDeficitNonneg :
    ∀ (polymer : Carrier) (links : Links) →
    0ℝ ≤ℝ
      Wilson.periodicGroupPolymerDeficit
        (SUN.sunMatrixGroup theory)
        (Trace.matrixWilsonValue traceData)
        (Trace.sunTraceClass traceData)
        n polymer links
  concreteSU3PolymerDeficitNonneg =
    polymerDeficitNonnegOfUpperBound concreteSU3TraceUpperBound

  concreteSU3TraceDeficitNonneg :
    ∀ (trace : Phase2BSum.traceCarrier (suc n)) (links : Links) →
    0ℝ ≤ℝ traceDeficit trace links
  concreteSU3TraceDeficitNonneg =
    traceDeficitNonnegOfUpperBound concreteSU3TraceUpperBound

  concreteSU3TraceActionNonneg :
    0ℝ ≤ℝ beta →
    ∀ (trace : Phase2BSum.traceCarrier (suc n)) (links : Links) →
    0ℝ ≤ℝ traceAction trace links
  concreteSU3TraceActionNonneg 0≤beta trace links =
    mulNonnegative 0≤beta (concreteSU3TraceDeficitNonneg trace links)

  concreteSU3SingleLargePlaquetteBlockDeficitLowerBound :
    ∀ (epsilon : ℝ) (block : Periodic.PeriodicBlock n) (links : Links) →
    SU3LargeBlock epsilon block links →
    epsilon ≤ℝ
      Wilson.periodicGroupBlockDeficit
        (SUN.sunMatrixGroup theory)
        (Trace.matrixWilsonValue traceData)
        (Trace.sunTraceClass traceData)
        n block links
  concreteSU3SingleLargePlaquetteBlockDeficitLowerBound =
    singleLargePlaquetteBlockDeficitLowerBound concreteSU3TraceUpperBound

  concreteSU3PolymerDeficitLowerBoundOfAllLargeBlocks :
    ∀ (epsilon : ℝ) (polymer : Carrier) (links : Links) →
    AllTraceBlocksLarge epsilon polymer links →
    Phase2BObs.natScaleℝ (length polymer) epsilon
    ≤ℝ Wilson.periodicGroupPolymerDeficit
        (SUN.sunMatrixGroup theory)
        (Trace.matrixWilsonValue traceData)
        (Trace.sunTraceClass traceData)
        n polymer links
  concreteSU3PolymerDeficitLowerBoundOfAllLargeBlocks =
    polymerDeficitLowerBoundOfAllLargeBlocks concreteSU3TraceUpperBound

  concreteSU3TraceDeficitLowerBoundOfAllLargeBlocks :
    ∀ (epsilon : ℝ)
      (trace : Phase2BSum.traceCarrier (suc n))
      (links : Links) →
    0ℝ ≤ℝ epsilon →
    AllTraceBlocksLarge epsilon (tracePolymerAsWilsonPolymer trace) links →
    Phase2BObs.natScaleℝ (TracePolymer.tracePolymerTraversalSize trace) epsilon
    ≤ℝ traceDeficit trace links
  concreteSU3TraceDeficitLowerBoundOfAllLargeBlocks =
    traceDeficitLowerBoundOfAllLargeBlocks concreteSU3TraceUpperBound

  concreteSU3LargeFieldConditionedTraceConfiguration :
    0ℝ ≤ℝ beta →
    ∀ (epsilon : ℝ)
      (trace : Phase2BSum.traceCarrier (suc n))
      (links : Links) →
    0ℝ ≤ℝ epsilon →
    AllTraceBlocksLarge epsilon (tracePolymerAsWilsonPolymer trace) links →
    LargeFieldConditionedTraceConfiguration (beta *ℝ epsilon) trace links
  concreteSU3LargeFieldConditionedTraceConfiguration =
    conditionedTraceFromAllLargeBlocks concreteSU3TraceUpperBound

  concreteSU3ConditionedTraceActivityBoundFromLargePlaquettes :
    0ℝ ≤ℝ beta →
    ∀ (epsilon : ℝ)
      (trace : Phase2BSum.traceCarrier (suc n))
      (links : Links) →
    0ℝ ≤ℝ epsilon →
    AllTraceBlocksLarge epsilon (tracePolymerAsWilsonPolymer trace) links →
    traceActivity trace links
    ≤ℝ Phase2BObs.realPower
        (expRealDec decayExp (-ℝ (beta *ℝ epsilon)))
        (TracePolymer.tracePolymerTraversalSize trace)
  concreteSU3ConditionedTraceActivityBoundFromLargePlaquettes
      0≤beta epsilon trace links 0≤eps allLarge =
    conditionedTraceActivityBound (beta *ℝ epsilon) trace links
      (concreteSU3LargeFieldConditionedTraceConfiguration
        0≤beta epsilon trace links 0≤eps allLarge)

  -- DASHI extension: the literal activity bound supplies the exponential
  -- factor, while this theorem closes only its numerical one-step transport.
  -- The 1/16000 threshold and rho calibration remain explicit weak-coupling
  -- premises; beta >= 0 alone cannot imply them (beta = 0 is a countercase).
  concreteSU3OneStepRatioFromExplicitExponentBound :
    ∀ (epsilon rho : ℝ) →
    expRealDec decayExp (-ℝ (beta *ℝ epsilon))
      ≤ℝ (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ) →
    Phase2BObs.natScaleℝ Entropy.eight
      (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ)
      ≤ℝ rho →
    Phase2BObs.natScaleℝ Entropy.eight
      (expRealDec decayExp (-ℝ (beta *ℝ epsilon)))
      ≤ℝ rho
  concreteSU3OneStepRatioFromExplicitExponentBound epsilon rho
      expBound rhoCalibration =
    ≤ℝ-trans
      (natScaleℝMonotone Entropy.eight expBound)
      rhoCalibration

  ----------------------------------------------------------------------
  -- Same-object finite-shell input for the geometric KP backend.
  --
  -- The shell, its 8^depth cardinality, and the fact that every member is
  -- large-field are explicit inputs.  Thus this weld does not universalize
  -- the activity bound and does not discharge the Mayer/small-field branch.
  ----------------------------------------------------------------------

  concreteSU3ConditionedTraceShellInputFromLargePlaquettes :
    ∀ (epsilon : ℝ) (links : Links)
      (shell : Nat → List (Phase2BSum.traceCarrier (suc n))) →
    (shellLength : ∀ depth →
      length (shell depth) ≡ Entropy.pow8 depth) →
    (allLarge : ∀ depth {trace} → trace ∈ shell depth →
      AllTraceBlocksLarge epsilon (tracePolymerAsWilsonPolymer trace) links) →
    (traceDepth : ∀ depth {trace} → trace ∈ shell depth →
      TracePolymer.tracePolymerTraversalSize trace ≡ depth) →
    0ℝ ≤ℝ beta → 0ℝ ≤ℝ epsilon →
    Phase2BSum.ConditionedTraceShellInput
      Phase2BObs.realOrderedSemiringKernel
      (Phase2BSum.traceCarrier (suc n)) shell
      (λ trace → traceActivity trace links)
  concreteSU3ConditionedTraceShellInputFromLargePlaquettes epsilon links shell
      shellLength allLarge traceDepth 0≤beta 0≤epsilon = record
    { termUpperValue =
        λ depth →
          Phase2BObs.realPower
            (expRealDec decayExp (-ℝ (beta *ℝ epsilon))) depth
    ; shellLength = shellLength
    ; upperNonnegative =
        λ depth →
          expNegativePowerNonneg decayExp (beta *ℝ epsilon) depth
    ; termUpper =
        λ depth {trace} traceInShell →
          subst
            (λ k →
              traceActivity trace links
              ≤ℝ Phase2BObs.realPower
                (expRealDec decayExp (-ℝ (beta *ℝ epsilon))) k)
            (traceDepth depth traceInShell)
            (concreteSU3ConditionedTraceActivityBoundFromLargePlaquettes
              0≤beta epsilon trace links 0≤epsilon
              (allLarge depth traceInShell))
    }

  concreteSU3ConditionedTraceShellSumBoundFromLargePlaquettes :
    ∀ (epsilon : ℝ) (links : Links)
      (shell : Nat → List (Phase2BSum.traceCarrier (suc n))) →
    (shellLength : ∀ depth →
      length (shell depth) ≡ Entropy.pow8 depth) →
    (allLarge : ∀ depth {trace} → trace ∈ shell depth →
      AllTraceBlocksLarge epsilon (tracePolymerAsWilsonPolymer trace) links) →
    (traceDepth : ∀ depth {trace} → trace ∈ shell depth →
      TracePolymer.tracePolymerTraversalSize trace ≡ depth) →
    0ℝ ≤ℝ beta → 0ℝ ≤ℝ epsilon →
    ∀ depth →
    _≤ℝ_
      (Phase2BSum.finiteSum
        Phase2BObs.realOrderedSemiringKernel
        (shell depth)
        (λ trace → traceActivity trace links))
      (Phase2BSum.repeatedSum
        Phase2BObs.realOrderedSemiringKernel
        (Entropy.pow8 depth)
        (Phase2BObs.realPower
          (expRealDec decayExp (-ℝ (beta *ℝ epsilon))) depth))
  concreteSU3ConditionedTraceShellSumBoundFromLargePlaquettes epsilon links
      shell shellLength allLarge traceDepth 0≤beta 0≤epsilon depth =
    Phase2BSum.conditionedTraceShellSumBoundedByEightPowerCopies
      Phase2BObs.realOrderedSemiringKernel shell
      (λ trace → traceActivity trace links)
      (concreteSU3ConditionedTraceShellInputFromLargePlaquettes
        epsilon links shell shellLength allLarge traceDepth 0≤beta 0≤epsilon)
      depth

  concreteSU3ConditionedTraceShellSumBelowRhoPowerFromLargePlaquettes :
    ∀ (epsilon : ℝ) (links : Links)
      (shell : Nat → List (Phase2BSum.traceCarrier (suc n))) →
    (shellLength : ∀ depth →
      length (shell depth) ≡ Entropy.pow8 depth) →
    (allLarge : ∀ depth {trace} → trace ∈ shell depth →
      AllTraceBlocksLarge epsilon (tracePolymerAsWilsonPolymer trace) links) →
    (traceDepth : ∀ depth {trace} → trace ∈ shell depth →
      TracePolymer.tracePolymerTraversalSize trace ≡ depth) →
    (rho : ℝ) →
    (powerTransport : ∀ depth →
      _≤ℝ_
        (Phase2BSum.repeatedSum
          Phase2BObs.realOrderedSemiringKernel
          (Entropy.pow8 depth)
          (Phase2BObs.realPower
            (expRealDec decayExp (-ℝ (beta *ℝ epsilon))) depth))
        (Backend.power
          Phase2BObs.realOrderedSemiringKernel rho depth)) →
    0ℝ ≤ℝ beta → 0ℝ ≤ℝ epsilon →
    ∀ depth →
    _≤ℝ_
      (Phase2BSum.finiteSum
        Phase2BObs.realOrderedSemiringKernel
        (shell depth)
        (λ trace → traceActivity trace links))
      (Backend.power
        Phase2BObs.realOrderedSemiringKernel rho depth)
  concreteSU3ConditionedTraceShellSumBelowRhoPowerFromLargePlaquettes
      epsilon links shell shellLength allLarge traceDepth rho powerTransport
      0≤beta 0≤epsilon depth =
    Phase2BSum.conditionedTraceShellSumBelowRatioPower
      Phase2BObs.realOrderedSemiringKernel shell
      (λ trace → traceActivity trace links)
      (concreteSU3ConditionedTraceShellInputFromLargePlaquettes
        epsilon links shell shellLength allLarge traceDepth 0≤beta 0≤epsilon)
      rho
      powerTransport depth

  ----------------------------------------------------------------------
  -- Explicit numerical residual for the rho step.
  -- The exponential threshold and rho calibration are explicit premises;
  -- the one-step ratio is derived below rather than stored as an arbitrary
  -- field.  All-depth transport then follows from the literal 8^depth
  -- power identity.
  ----------------------------------------------------------------------

  record ConcreteSU3ConditionedRhoTransport
      (epsilon rho : ℝ) : Set₁ where
    field
      expBound :
        expRealDec decayExp (-ℝ (beta *ℝ epsilon))
          ≤ℝ (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ)
      rhoCalibration :
        Phase2BObs.natScaleℝ Entropy.eight
          (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ)
          ≤ℝ rho
      rhoNonnegative : 0ℝ ≤ℝ rho
      -- The KP threshold is an explicit numerical premise, not a result of
      -- the finite shell transport.  It is written as 1/2000 on the same
      -- real carrier so downstream consumers cannot lose the threshold.
      rhoBelowTraceKPThreshold :
        rho ≤ℝ (1ℝ /ℝ Phase2BObs.natScaleℝ 2000 1ℝ)

  concreteSU3ConditionedRhoTransportOneStepRatio :
    ∀ (epsilon rho : ℝ) → ConcreteSU3ConditionedRhoTransport epsilon rho →
    Phase2BObs.natScaleℝ Entropy.eight
      (expRealDec decayExp (-ℝ (beta *ℝ epsilon)))
      ≤ℝ rho
  concreteSU3ConditionedRhoTransportOneStepRatio epsilon rho transport =
    concreteSU3OneStepRatioFromExplicitExponentBound epsilon rho
      (ConcreteSU3ConditionedRhoTransport.expBound transport)
      (ConcreteSU3ConditionedRhoTransport.rhoCalibration transport)

  concreteSU3ConditionedAllDepthTransport :
    ∀ (epsilon rho : ℝ) → ConcreteSU3ConditionedRhoTransport epsilon rho →
    ∀ depth →
    _≤ℝ_
      (Phase2BSum.repeatedSum
        Phase2BObs.realOrderedSemiringKernel
        (Entropy.pow8 depth)
        (Phase2BObs.realPower
          (expRealDec decayExp (-ℝ (beta *ℝ epsilon))) depth))
      (Backend.power Phase2BObs.realOrderedSemiringKernel rho depth)
  concreteSU3ConditionedAllDepthTransport epsilon rho transport depth =
    let
      x = expRealDec decayExp (-ℝ (beta *ℝ epsilon))
      stepPower = Phase2BObs.natScaleℝ Entropy.eight x
      repeatedAsScale =
        repeatedSumMatchesNatScaleℝ
          (Entropy.pow8 depth) (Phase2BObs.realPower x depth)
      scaleAsPower = natScalePow8PowerIdentityℝ x depth
      powerMonotone =
        realPowerMonotoneℝ
          (natScaleℝNonnegative Entropy.eight
            (expNonnegativeDec decayExp (-ℝ (beta *ℝ epsilon))))
          (concreteSU3ConditionedRhoTransportOneStepRatio epsilon rho transport)
          depth
      kernelPower = Phase2BObs.realPowerMatchesKernel rho depth
      leftToPower = trans repeatedAsScale scaleAsPower
    in
    replaceLeft≤ (sym leftToPower)
      (replaceRight≤ (sym kernelPower) powerMonotone)

  concreteSU3ConditionedTraceShellSumBelowExplicitRhoTransport :
    ∀ (epsilon : ℝ) (links : Links)
      (shell : Nat → List (Phase2BSum.traceCarrier (suc n))) →
    (shellLength : ∀ depth →
      length (shell depth) ≡ Entropy.pow8 depth) →
    (allLarge : ∀ depth {trace} → trace ∈ shell depth →
      AllTraceBlocksLarge epsilon (tracePolymerAsWilsonPolymer trace) links) →
    (traceDepth : ∀ depth {trace} → trace ∈ shell depth →
      TracePolymer.tracePolymerTraversalSize trace ≡ depth) →
    (rho : ℝ) → ConcreteSU3ConditionedRhoTransport epsilon rho →
    0ℝ ≤ℝ beta → 0ℝ ≤ℝ epsilon →
    ∀ depth →
    _≤ℝ_
      (Phase2BSum.finiteSum
        Phase2BObs.realOrderedSemiringKernel
        (shell depth)
        (λ trace → traceActivity trace links))
      (Backend.power Phase2BObs.realOrderedSemiringKernel rho depth)
  concreteSU3ConditionedTraceShellSumBelowExplicitRhoTransport epsilon links
      shell shellLength allLarge traceDepth rho transport 0≤beta 0≤epsilon depth =
    concreteSU3ConditionedTraceShellSumBelowRhoPowerFromLargePlaquettes
      epsilon links shell shellLength allLarge traceDepth rho
      (concreteSU3ConditionedAllDepthTransport epsilon rho transport)
      0≤beta 0≤epsilon depth


  ----------------------------------------------------------------------
  -- Concrete consumer: aggregate the literal conditioned SU(3) shell sums
  -- over depth into the finite geometric backend. The only numerical input
  -- remains `transport.oneStepRatio`; no Mayer subtraction or infinite limit
  -- is introduced here.
  ----------------------------------------------------------------------

  concreteSU3ConditionedTraceDepthSumBelowGeometricPartial :
    ∀ (epsilon : ℝ) (links : Links)
      (shell : Nat → List (Phase2BSum.traceCarrier (suc n))) →
    (shellLength : ∀ depth →
      length (shell depth) ≡ Entropy.pow8 depth) →
    (allLarge : ∀ depth {trace} → trace ∈ shell depth →
      AllTraceBlocksLarge epsilon
        (tracePolymerAsWilsonPolymer trace) links) →
    (traceDepth : ∀ depth {trace} → trace ∈ shell depth →
      TracePolymer.tracePolymerTraversalSize trace ≡ depth) →
    (rho : ℝ) → ConcreteSU3ConditionedRhoTransport epsilon rho →
    0ℝ ≤ℝ beta → 0ℝ ≤ℝ epsilon →
    ∀ count →
    Backend.LessEqual Phase2BObs.realOrderedSemiringKernel
      (Phase2BSum.depthSum Phase2BObs.realOrderedSemiringKernel
        (λ depth →
          Phase2BSum.finiteSum
            Phase2BObs.realOrderedSemiringKernel
            (shell depth)
            (λ trace → traceActivity trace links))
        count)
      (Backend.geometricPartialSum
        Phase2BObs.realOrderedSemiringKernel rho count)
  concreteSU3ConditionedTraceDepthSumBelowGeometricPartial epsilon links
      shell shellLength allLarge traceDepth rho transport 0≤beta 0≤epsilon count =
    Phase2BSum.depthSumBelowGeometricPartial
      Phase2BObs.realOrderedSemiringKernel
      (λ depth →
        Phase2BSum.finiteSum
          Phase2BObs.realOrderedSemiringKernel
          (shell depth)
          (λ trace → traceActivity trace links))
      rho
      (λ depth →
        concreteSU3ConditionedTraceShellSumBelowExplicitRhoTransport
          epsilon links shell shellLength allLarge traceDepth rho transport
          0≤beta 0≤epsilon depth)
      count



  concreteSU3ConditionedTraceDepthSumBelowFiniteGeometricUniformBound :
    ∀ (epsilon : ℝ) (links : Links)
      (shell : Nat → List (Phase2BSum.traceCarrier (suc n))) →
    (shellLength : ∀ depth →
      length (shell depth) ≡ Entropy.pow8 depth) →
    (allLarge : ∀ depth {trace} → trace ∈ shell depth →
      AllTraceBlocksLarge epsilon
        (tracePolymerAsWilsonPolymer trace) links) →
    (traceDepth : ∀ depth {trace} → trace ∈ shell depth →
      TracePolymer.tracePolymerTraversalSize trace ≡ depth) →
    (rho : ℝ) →
    (geometricBound :
      Backend.FiniteGeometricUniformBound
        Phase2BObs.realOrderedSemiringKernel rho) →
    ConcreteSU3ConditionedRhoTransport epsilon rho →
    0ℝ ≤ℝ beta → 0ℝ ≤ℝ epsilon →
    ∀ count →
    Backend.LessEqual Phase2BObs.realOrderedSemiringKernel
      (Phase2BSum.depthSum Phase2BObs.realOrderedSemiringKernel
        (λ depth →
          Phase2BSum.finiteSum
            Phase2BObs.realOrderedSemiringKernel
            (shell depth)
            (λ trace → traceActivity trace links))
        count)
      (Backend.uniformBound geometricBound)
  concreteSU3ConditionedTraceDepthSumBelowFiniteGeometricUniformBound epsilon
      links shell shellLength allLarge traceDepth rho geometricBound transport
      0≤beta 0≤epsilon count =
    Phase2BSum.depthSumBelowUniformBound
      Phase2BObs.realOrderedSemiringKernel
      (λ depth →
        Phase2BSum.finiteSum
          Phase2BObs.realOrderedSemiringKernel
          (shell depth)
          (λ trace → traceActivity trace links))
      rho geometricBound
      (λ depth →
        concreteSU3ConditionedTraceShellSumBelowExplicitRhoTransport
          epsilon links shell shellLength allLarge traceDepth rho transport
          0≤beta 0≤epsilon depth)
      count


  -- At kappa = 0, every configuration on the concrete SU(3) unitary trace
  -- carrier is trivially conditioned when 0 <= beta, giving activity <= 1.
  concreteSU3ZeroKappaConditioned :
    0ℝ ≤ℝ beta →
    ∀ (trace : Phase2BSum.traceCarrier (suc n)) (links : Links) →
    LargeFieldConditionedTraceConfiguration 0ℝ trace links
  concreteSU3ZeroKappaConditioned 0≤beta trace links = record
    { perStepActionLowerBound =
        subst
          (λ lhs → lhs ≤ℝ traceAction trace links)
          (sym (natScaleZeroIsZero
            (TracePolymer.tracePolymerTraversalSize trace)))
          (concreteSU3TraceActionNonneg 0≤beta trace links)
    }

  concreteSU3TraceActivityLeOne :
    0ℝ ≤ℝ beta →
    ∀ (trace : Phase2BSum.traceCarrier (suc n)) (links : Links) →
    traceActivity trace links ≤ℝ 1ℝ
  concreteSU3TraceActivityLeOne 0≤beta trace links =
    let
      k = TracePolymer.tracePolymerTraversalSize trace
      actLePow =
        conditionedTraceActivityBound 0ℝ trace links
          (concreteSU3ZeroKappaConditioned 0≤beta trace links)
      powEqOne :
        Phase2BObs.realPower (expRealDec decayExp (-ℝ 0ℝ)) k ≡ 1ℝ
      powEqOne =
        trans
          (cong
            (λ base → Phase2BObs.realPower base k)
            (trans
              (cong (expRealDec decayExp) Phase2BObs.negZeroℝ)
              (expZero decayExp)))
          (realPowerOneIsOne k)
    in
    subst (λ rhs → traceActivity trace links ≤ℝ rhs) powEqOne actLePow

  concreteSU3IdentityLinksNotConditioned :
    normalizer *ℝ (1ℝ +ℝ (1ℝ +ℝ (1ℝ +ℝ 0ℝ))) ≡ 1ℝ →
    ∀ (kappa : ℝ) →
    0ℝ <ℝ kappa →
    ¬ LargeFieldConditionedTraceConfiguration kappa unitTrace identityLinks
  concreteSU3IdentityLinksNotConditioned normThreeIsOne =
    identityLinksNotConditionedAtPositiveKappa
      (Phase2BObs.concreteSU3NormalizedTraceAtIdentity
        theory traceData normalizer agreement normThreeIsOne)

  concreteSU3Phase2BCut :
    (kappa : ℝ)
    (MayerSubtractionAndSmallFieldRG : Set) →
    Phase2BConditionedActivityCut
  concreteSU3Phase2BCut kappa MayerSubtractionAndSmallFieldRG = record
    { kappa = kappa
    ; conditionedBound = conditionedDominationFromDecayExp kappa
    ; missingDeficitInhabitant = concreteSU3TraceUpperBound
    ; mayerAndSmallFieldRGTarget = MayerSubtractionAndSmallFieldRG
    ; mayerAndSmallFieldRGBoundary =
        mkMayerSmallFieldRGBoundary MayerSubtractionAndSmallFieldRG
    }

------------------------------------------------------------------------
-- Exact residual gap for deriving the 1/16000 one-step bound from the
-- literal Wilson Gibbs measure (no postulates, no volume-growing bounds).
--
-- Obstructions established:
--   1. `constantOneRefutesOneStepThreshold`: `DecayingRealExponential`
--      alone does not force `< 1` decay for any `beta, epsilon`.
--   2. `zeroBetaRefutesOneStepThreshold`: even for a genuine exponential,
--      `beta = 0` refutes `exp(-beta * epsilon) <= 1/16000`.
--   3. Lean `native_wilson_single_plaquette_large_field_explicit`
--      (`NativeSU2WilsonPlaquetteTail.lean`) loses `exp(2*beta*|P_L|)`
--      from `Z_L >= exp(-2*beta*|P_L|)`, which diverges with volume.
--   4. Lean `oscillation_contraction_fails_at_large_beta`
--      (`BorelHaarLocalConditionalContraction.lean`) shows bare
--      oscillation contraction `2*tanh(m*beta) < 1` fails for large `beta`.
------------------------------------------------------------------------

record OneStepWeakCouplingAndPeierlsResidualGap
    (decayExp : DecayingRealExponential)
    (beta epsilon : ℝ) : Set₁ where
  field
    -- Quantitative exponential decay + weak-coupling lower bound on `beta * epsilon`
    -- strong enough to discharge `exp(-beta * epsilon) <= 1/16000`.
    quantitativeDecayAndWeakCoupling :
      expRealDec decayExp (-ℝ (beta *ℝ epsilon))
        ≤ℝ (1ℝ /ℝ Phase2BObs.natScaleℝ 16000 1ℝ)
    -- Volume- and cutoff-uniform normalized Gibbs large-field event estimate
    -- preserving complete exterior interactions (cancelling Z_ext without
    -- incurring `exp(O(beta * |P_L|))` volume growth).
    volumeUniformGibbsTailTarget : Set
    volumeUniformGibbsTailEvidence :
      Evidence volumeUniformGibbsTailTarget conjectural

------------------------------------------------------------------------
-- Typed provenance, proof-level status, and Clay promotion boundary.
------------------------------------------------------------------------

decayingRealExponentialLevel : ProofLevel
decayingRealExponentialLevel = machineChecked

conditionedSU3TraceBoundLevel : ProofLevel
conditionedSU3TraceBoundLevel = machineChecked

concreteSU3DeficitNonnegLevel : ProofLevel
concreteSU3DeficitNonnegLevel = machineChecked

mayerSubtractionAndSmallFieldRGLevel : ProofLevel
mayerSubtractionAndSmallFieldRGLevel = conjectural

fullPhase2BKPClosureLevel : ProofLevel
fullPhase2BKPClosureLevel = conditional

phase2BConditionedWilsonActivitySource : SourceAuthorityDetails
phase2BConditionedWilsonActivitySource = record
  { sourceAuthorityId = balaban-cmp-122
  ; theoremLocator =
      "Phase 2B conditioned SU(3) Wilson trace activity: DecayingRealExponential, large-field trace predicate, concrete SU(3) deficit nonnegativity, and openTarget Mayer/small-field RG separation"
  ; claimRole = consequence-proof
  ; verificationStatus = SourceSurface.mixedReducer
  ; noClayPromotion = clayYangMillsPromotedIsFalse
  }

clayYangMillsPromotedRemainsFalse : clayYangMillsPromoted ≡ false
clayYangMillsPromotedRemainsFalse = clayYangMillsPromotedIsFalse
