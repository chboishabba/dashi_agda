module DASHI.Physics.YangMills.YMClaySU3LocalIncidentExteriorDecompositionExact where

------------------------------------------------------------------------
-- KINEMATIC INCIDENT / EXTERIOR DECOMPOSITION ON THE LITERAL PERIODIC
-- SU(3) WILSON CARRIER
--
-- External sources / provenance:
--   * K. G. Wilson, "Confinement of Quarks", Phys. Rev. D 10 (1974),
--     2445--2459. DOI: 10.1103/PhysRevD.10.2445.
--   * T. Bałaban, "Averaging Operations for Lattice Gauge Theories",
--     Commun. Math. Phys. 98 (1985), 17--51. DOI: 10.1007/BF01211042.
--   * T. Bałaban, "Spaces of Regular Gauge Field Configurations on a
--     Lattice and Gauge Fixing Conditions", Commun. Math. Phys. 99
--     (1985), 75--102. DOI: 10.1007/BF01466594.
--
-- Repository owners reused (unchanged):
--   * `YMClaySUNVariablePeriodicGibbsGaugeExact`
--     (`SUNPeriodicLinks`, `periodicSUNPositivePlaquette`,
--     `periodicSUNSixDeficit`, `periodicSUNWilsonAction`,
--     `periodicSUNGibbsDensity`)
--   * `BalabanPeriodicTorus4Carrier` (`PositiveBond`,
--     `periodicTorus4Finite`, `periodicTorus4DecidableEquality`,
--     `cyclicIndexDecidableEquality`, `productDecidableEquality`)
--   * `BalabanClayGate4LiteralPeriodicPlaquetteWitnessExact`
--     (`PeriodicPlaquette`, `ownedPeriodicPlaquettes`)
--   * `BalabanClayGate4PeriodicBondPathBianchiExact`
--     (`underlyingPathSupport`, `underlyingPathHolonomy`,
--     `pathHolonomyIsUnderlyingSupportFold`)
--   * `YMClayPhase2BConditionedSU3WilsonActivityExact`
--     (`DecayingRealExponential`)
--   * `YMClayFiniteProductHaarPermutationExact` (`OneLinkProductHaar`)
--   * `YMClayFiniteProductHaarOrderedAlgebraExact`
--     (`OneLinkOrderedHaarAlgebra`)
--   * `YMClaySUNConcreteUnitaryTraceRangeExact`
--     (`ConcreteMatrix`, `C.ComplexPair`)
--
-- Role & claim boundary (DASHI finite kinematic sublemma):
--   1. Exact finite plaquette partition into incident and exterior
--      plaquettes relative to any finite list of positive bonds `inside`
--      (and specialized to a single bond `b₀`).
--   2. Exact Wilson action decomposition:
--        S_L(U_inside, U_ext) ≡ S_inc(U_inside; U_ext) +ℝ S_ext(U_ext).
--   3. Exact unnormalized Boltzmann factor factorization using
--      `DecayingRealExponential` (`expAdd`).
--   4. One-link Haar factorization of conditional numerator and
--      denominator using `OneLinkOrderedHaarAlgebra`, and formal
--      cancellation of the positive exterior Boltzmann factor in a
--      normalized local conditional ratio parameterized by an explicit
--      positive-factor cancellation law for `divide`.
--
-- No postulates are added.  No fake `divide` normalization or unproved
-- measure lower bound is asserted.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.List.Base using (_++_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)

open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; -ℝ_; _<ℝ_
  ; +-identityˡ; +-assoc; +-comm; *-comm; *-assoc; *-distribˡ-+
  ; negℝ-add
  )
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  (ProofLevel; machineChecked; conditional)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieLatticeGauge as Gauge
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanClayT2PeriodicBlockPolymerCarrierExact as Periodic
import DASHI.Physics.YangMills.BalabanClayGate4LiteralPeriodicPlaquetteWitnessExact as Plaquette
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.YMClaySUNPeriodicWilsonDensityCoreExact as Density
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Variable
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YMClayPhase2BConditionedSU3WilsonActivityExact as Conditioned
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as Ordered
import DASHI.Physics.YangMills.YMClaySUNConcreteUnitaryTraceRangeExact as ConcreteRange

------------------------------------------------------------------------
-- 1. Finite list helpers and exact plaquette partition
------------------------------------------------------------------------

notBool : Bool → Bool
notBool true = false
notBool false = true

orBool : Bool → Bool → Bool
orBool true _ = true
orBool false b = b

orBoolFalseLeft : ∀ {a b : Bool} → orBool a b ≡ false → a ≡ false
orBoolFalseLeft {false} refl = refl

orBoolFalseRight : ∀ {a b : Bool} → orBool a b ≡ false → b ≡ false
orBoolFalseRight {false} refl = refl

concatMapList : ∀ {A B : Set} → (A → List B) → List A → List B
concatMapList f [] = []
concatMapList f (x ∷ xs) = f x ++ concatMapList f xs

filterBool : ∀ {A : Set} → (A → Bool) → List A → List A
filterBool pred [] = []
filterBool pred (x ∷ xs) with pred x
... | true = x ∷ filterBool pred xs
... | false = filterBool pred xs

realSumMapConcatMap :
  ∀ {A B : Set} (xs : List A) (f : A → List B) (g : B → ℝ) →
  Variable.realSumMap (concatMapList f xs) g
  ≡ Variable.realSumMap xs (λ x → Variable.realSumMap (f x) g)
realSumMapConcatMap [] f g = refl
realSumMapConcatMap (x ∷ xs) f g =
  trans
    (Variable.realSumMapAppend (f x) (concatMapList f xs) g)
    (cong (Variable.realSumMap (f x) g +ℝ_) (realSumMapConcatMap xs f g))

realSumMapPartition :
  ∀ {A : Set} (xs : List A) (pred : A → Bool) (f : A → ℝ) →
  Variable.realSumMap xs f
  ≡ Variable.realSumMap (filterBool pred xs) f
    +ℝ Variable.realSumMap (filterBool (λ x → notBool (pred x)) xs) f
realSumMapPartition [] pred f = sym (+-identityˡ 0ℝ)
realSumMapPartition (x ∷ xs) pred f with pred x
... | true =
  trans
    (cong (f x +ℝ_) (realSumMapPartition xs pred f))
    (sym (+-assoc (f x)
      (Variable.realSumMap (filterBool pred xs) f)
      (Variable.realSumMap (filterBool (λ y → notBool (pred y)) xs) f)))
... | false =
  let
    lhs = Variable.realSumMap (filterBool pred xs) f
    rhs = Variable.realSumMap (filterBool (λ y → notBool (pred y)) xs) f
  in
  trans
    (cong (f x +ℝ_) (realSumMapPartition xs pred f))
    (trans
      (sym (+-assoc (f x) lhs rhs))
      (trans
        (cong (_+ℝ rhs) (+-comm (f x) lhs))
        (+-assoc lhs (f x) rhs)))

------------------------------------------------------------------------
-- 2. Decidable positive-bond membership and incident plaquettes
------------------------------------------------------------------------

positiveBondDecidableEquality :
  ∀ {n : Nat} → Torus.DecidableEquality (Torus.PositiveBond (suc n))
positiveBondDecidableEquality {n} =
  Torus.productDecidableEquality
    (Torus.periodicTorus4DecidableEquality (suc n))
    Torus.cyclicIndexDecidableEquality

bondEqBool :
  ∀ {n : Nat} →
  Torus.PositiveBond (suc n) → Torus.PositiveBond (suc n) → Bool
bondEqBool {n} left right with positiveBondDecidableEquality {n} left right
... | Torus.yes _ = true
... | Torus.no _ = false

bondInList :
  ∀ {n : Nat} →
  List (Torus.PositiveBond (suc n)) → Torus.PositiveBond (suc n) → Bool
bondInList [] target = false
bondInList (b ∷ bs) target = orBool (bondEqBool b target) (bondInList bs target)

anyBondInList :
  ∀ {n : Nat} →
  List (Torus.PositiveBond (suc n)) →
  List (Torus.PositiveBond (suc n)) → Bool
anyBondInList inside [] = false
anyBondInList inside (b ∷ bs) =
  orBool (bondInList inside b) (anyBondInList inside bs)

plaquetteUnderlyingSupport :
  ∀ {n : Nat} →
  Plaquette.PeriodicPlaquette n →
  List (Bond.PeriodicUnderlyingWilsonLink n)
plaquetteUnderlyingSupport p =
  Bond.underlyingPathSupport
    (Torus.first p)
    (Bond.plaquetteBoundaryDirections (Torus.second p))

plaquettePositiveBonds :
  ∀ {n : Nat} →
  Plaquette.PeriodicPlaquette n →
  List (Torus.PositiveBond (suc n))
plaquettePositiveBonds p =
  Variable.listMap Torus.first (plaquetteUnderlyingSupport p)

isIncidentPlaquette :
  ∀ {n : Nat} →
  List (Torus.PositiveBond (suc n)) →
  Plaquette.PeriodicPlaquette n → Bool
isIncidentPlaquette inside p =
  anyBondInList inside (plaquettePositiveBonds p)

allPeriodicPlaquettes :
  (n : Nat) → List (Plaquette.PeriodicPlaquette n)
allPeriodicPlaquettes n =
  concatMapList
    Plaquette.ownedPeriodicPlaquettes
    (Torus.elements (Torus.periodicTorus4Finite (suc n)))

incidentPlaquettes :
  ∀ {n : Nat} →
  List (Torus.PositiveBond (suc n)) →
  List (Plaquette.PeriodicPlaquette n)
incidentPlaquettes {n} inside =
  filterBool (isIncidentPlaquette inside) (allPeriodicPlaquettes n)

exteriorPlaquettes :
  ∀ {n : Nat} →
  List (Torus.PositiveBond (suc n)) →
  List (Plaquette.PeriodicPlaquette n)
exteriorPlaquettes {n} inside =
  filterBool (λ p → notBool (isIncidentPlaquette inside p)) (allPeriodicPlaquettes n)

------------------------------------------------------------------------
-- 3. Patching inside links over fixed exterior links
------------------------------------------------------------------------

patchLinks :
  ∀ {Carrier : Set} {n : Nat} →
  List (Torus.PositiveBond (suc n)) →
  Bond.PeriodicBondField n Carrier →
  Bond.PeriodicBondField n Carrier →
  Bond.PeriodicBondField n Carrier
patchLinks inside U_inside U_ext b with bondInList inside b
... | true = U_inside b
... | false = U_ext b

updateSingleBond :
  ∀ {Carrier : Set} {n : Nat} →
  Torus.PositiveBond (suc n) →
  Carrier →
  Bond.PeriodicBondField n Carrier →
  Bond.PeriodicBondField n Carrier
updateSingleBond b₀ u U_ext = patchLinks (b₀ ∷ []) (λ _ → u) U_ext

patchLinksExteriorAgrees :
  ∀ {Carrier : Set} {n : Nat}
    (inside : List (Torus.PositiveBond (suc n)))
    (U_inside U_ext : Bond.PeriodicBondField n Carrier)
    (b : Torus.PositiveBond (suc n)) →
  bondInList inside b ≡ false →
  patchLinks inside U_inside U_ext b ≡ U_ext b
patchLinksExteriorAgrees inside U_inside U_ext b outside with bondInList inside b
... | false = refl

underlyingPathHolonomyExteriorAgrees :
  ∀ {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (n : Nat)
    (inside : List (Torus.PositiveBond (suc n)))
    (U_inside U_ext : Variable.GroupPeriodicLinks groupHere n)
    (support : List (Bond.PeriodicUnderlyingWilsonLink n)) →
  anyBondInList inside (Variable.listMap Torus.first support) ≡ false →
  Bond.underlyingPathHolonomy
    (Variable.periodicGroupRealization groupHere n
      (patchLinks inside U_inside U_ext) (λ _ → Core.identity groupHere))
    support
  ≡ Bond.underlyingPathHolonomy
      (Variable.periodicGroupRealization groupHere n
        U_ext (λ _ → Core.identity groupHere))
      support
underlyingPathHolonomyExteriorAgrees groupHere n inside U_inside U_ext [] refl = refl
underlyingPathHolonomyExteriorAgrees groupHere n inside U_inside U_ext
    (Torus.pair b true ∷ rest) outside =
  cong₂ (Core.multiply groupHere)
    (patchLinksExteriorAgrees inside U_inside U_ext b (orBoolFalseLeft outside))
    (underlyingPathHolonomyExteriorAgrees groupHere n inside U_inside U_ext rest
      (orBoolFalseRight outside))
underlyingPathHolonomyExteriorAgrees groupHere n inside U_inside U_ext
    (Torus.pair b false ∷ rest) outside =
  cong₂ (Core.multiply groupHere)
    (cong (Core.inverse groupHere)
      (patchLinksExteriorAgrees inside U_inside U_ext b (orBoolFalseLeft outside)))
    (underlyingPathHolonomyExteriorAgrees groupHere n inside U_inside U_ext rest
      (orBoolFalseRight outside))

exteriorPlaquetteHolonomyInvariant :
  ∀ {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (n : Nat)
    (inside : List (Torus.PositiveBond (suc n)))
    (U_inside U_ext : Variable.GroupPeriodicLinks groupHere n)
    (p : Plaquette.PeriodicPlaquette n) →
  isIncidentPlaquette inside p ≡ false →
  Variable.periodicGroupPositivePlaquette groupHere n
    (patchLinks inside U_inside U_ext) p
  ≡ Variable.periodicGroupPositivePlaquette groupHere n U_ext p
exteriorPlaquetteHolonomyInvariant groupHere n inside U_inside U_ext p outside =
  let
    r1 = Variable.periodicGroupRealization groupHere n
      (patchLinks inside U_inside U_ext) (λ _ → Core.identity groupHere)
    r2 = Variable.periodicGroupRealization groupHere n
      U_ext (λ _ → Core.identity groupHere)
  in
  trans
    (Bond.pathHolonomyIsUnderlyingSupportFold r1
      (Torus.first p) (Bond.plaquetteBoundaryDirections (Torus.second p)))
    (trans
      (underlyingPathHolonomyExteriorAgrees groupHere n inside U_inside U_ext
        (plaquetteUnderlyingSupport p) outside)
      (sym (Bond.pathHolonomyIsUnderlyingSupportFold r2
        (Torus.first p) (Bond.plaquetteBoundaryDirections (Torus.second p)))))

------------------------------------------------------------------------
-- 4. Incident / exterior Wilson action decomposition on SU(3)
------------------------------------------------------------------------

module SU3LocalIncidentExterior
    {Matrix Complex : Set}
    (theory : SUN.CertifiedSUNMatrixTheory 3 Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
  where

  Links : Nat → Set
  Links = Variable.SUNPeriodicLinks theory

  plaquetteDeficit :
    ∀ {n : Nat} → Links n → Plaquette.PeriodicPlaquette n → ℝ
  plaquetteDeficit {n} links p =
    1ℝ -ℝ
      Trace.matrixWilsonValue traceData
        (Variable.periodicSUNPositivePlaquette theory n links p)

  sixDeficitAsAllPlaquettes :
    (n : Nat) (links : Links n) →
    Variable.periodicSUNSixDeficit theory traceData n links
    ≡ Variable.realSumMap (allPeriodicPlaquettes n) (plaquetteDeficit links)
  sixDeficitAsAllPlaquettes n links =
    sym
      (realSumMapConcatMap
        (Torus.elements (Torus.periodicTorus4Finite (suc n)))
        Plaquette.ownedPeriodicPlaquettes
        (plaquetteDeficit links))

  incidentWilsonAction :
    (n : Nat) (beta : ℝ)
    (inside : List (Torus.PositiveBond (suc n)))
    (U_inside U_ext : Links n) → ℝ
  incidentWilsonAction n beta inside U_inside U_ext =
    beta *ℝ
      Variable.realSumMap (incidentPlaquettes inside)
        (plaquetteDeficit (patchLinks inside U_inside U_ext))

  exteriorWilsonAction :
    (n : Nat) (beta : ℝ)
    (inside : List (Torus.PositiveBond (suc n)))
    (U_ext : Links n) → ℝ
  exteriorWilsonAction n beta inside U_ext =
    beta *ℝ
      Variable.realSumMap (exteriorPlaquettes inside)
        (plaquetteDeficit U_ext)

  private
    exteriorDeficitInvariantFromList :
      ∀ {n : Nat}
        (inside : List (Torus.PositiveBond (suc n)))
        (U_inside U_ext : Links n)
        (ps : List (Plaquette.PeriodicPlaquette n)) →
      Variable.realSumMap
        (filterBool (λ p → notBool (isIncidentPlaquette inside p)) ps)
        (plaquetteDeficit (patchLinks inside U_inside U_ext))
      ≡ Variable.realSumMap
          (filterBool (λ p → notBool (isIncidentPlaquette inside p)) ps)
          (plaquetteDeficit U_ext)
    exteriorDeficitInvariantFromList inside U_inside U_ext [] = refl
    exteriorDeficitInvariantFromList inside U_inside U_ext (p ∷ ps)
      with isIncidentPlaquette inside p in eq
    ... | true = exteriorDeficitInvariantFromList inside U_inside U_ext ps
    ... | false =
      cong₂ _+ℝ_
        (cong (λ x → 1ℝ -ℝ Trace.matrixWilsonValue traceData x)
          (exteriorPlaquetteHolonomyInvariant
            (SUN.sunMatrixGroup theory) _ inside U_inside U_ext p eq))
        (exteriorDeficitInvariantFromList inside U_inside U_ext ps)

  su3WilsonActionIncidentExteriorDecomposition :
    (n : Nat) (beta : ℝ)
    (inside : List (Torus.PositiveBond (suc n)))
    (U_inside U_ext : Links n) →
    Variable.periodicSUNWilsonAction theory traceData n beta
      (patchLinks inside U_inside U_ext)
    ≡ incidentWilsonAction n beta inside U_inside U_ext
      +ℝ exteriorWilsonAction n beta inside U_ext
  su3WilsonActionIncidentExteriorDecomposition n beta inside U_inside U_ext =
    let
      patched = patchLinks inside U_inside U_ext
      part =
        realSumMapPartition
          (allPeriodicPlaquettes n)
          (isIncidentPlaquette inside)
          (plaquetteDeficit patched)
      extEq =
        exteriorDeficitInvariantFromList inside U_inside U_ext
          (allPeriodicPlaquettes n)
    in
    trans
      (cong (beta *ℝ_)
        (trans
          (sixDeficitAsAllPlaquettes n patched)
          (trans part
            (cong (Variable.realSumMap (incidentPlaquettes inside) (plaquetteDeficit patched) +ℝ_)
              extEq))))
      (*-distribˡ-+ beta
        (Variable.realSumMap (incidentPlaquettes inside) (plaquetteDeficit patched))
        (Variable.realSumMap (exteriorPlaquettes inside) (plaquetteDeficit U_ext)))

  su3WilsonActionSingleLinkDecomposition :
    (n : Nat) (beta : ℝ)
    (b₀ : Torus.PositiveBond (suc n))
    (u : SUN.SUNMatrixElement theory)
    (U_ext : Links n) →
    Variable.periodicSUNWilsonAction theory traceData n beta
      (updateSingleBond b₀ u U_ext)
    ≡ incidentWilsonAction n beta (b₀ ∷ []) (λ _ → u) U_ext
      +ℝ exteriorWilsonAction n beta (b₀ ∷ []) U_ext
  su3WilsonActionSingleLinkDecomposition n beta b₀ u U_ext =
    su3WilsonActionIncidentExteriorDecomposition n beta (b₀ ∷ []) (λ _ → u) U_ext

  ----------------------------------------------------------------------
  -- 5. Unnormalized Boltzmann factor factorization
  ----------------------------------------------------------------------

  incidentBoltzmann :
    (decayExp : Conditioned.DecayingRealExponential)
    (n : Nat) (beta : ℝ)
    (inside : List (Torus.PositiveBond (suc n)))
    (U_inside U_ext : Links n) → ℝ
  incidentBoltzmann decayExp n beta inside U_inside U_ext =
    Exp.expReal (Conditioned.positive decayExp)
      (-ℝ incidentWilsonAction n beta inside U_inside U_ext)

  exteriorBoltzmann :
    (decayExp : Conditioned.DecayingRealExponential)
    (n : Nat) (beta : ℝ)
    (inside : List (Torus.PositiveBond (suc n)))
    (U_ext : Links n) → ℝ
  exteriorBoltzmann decayExp n beta inside U_ext =
    Exp.expReal (Conditioned.positive decayExp)
      (-ℝ exteriorWilsonAction n beta inside U_ext)

  su3BoltzmannFactorization :
    (decayExp : Conditioned.DecayingRealExponential)
    (n : Nat) (beta : ℝ)
    (inside : List (Torus.PositiveBond (suc n)))
    (U_inside U_ext : Links n) →
    Variable.periodicSUNGibbsDensity theory traceData
      (Conditioned.positive decayExp) n beta
      (patchLinks inside U_inside U_ext)
    ≡ incidentBoltzmann decayExp n beta inside U_inside U_ext
      *ℝ exteriorBoltzmann decayExp n beta inside U_ext
  su3BoltzmannFactorization decayExp n beta inside U_inside U_ext =
    trans
      (cong (Exp.expReal (Conditioned.positive decayExp))
        (trans
          (cong -ℝ_
            (su3WilsonActionIncidentExteriorDecomposition n beta inside U_inside U_ext))
          (negℝ-add
            (incidentWilsonAction n beta inside U_inside U_ext)
            (exteriorWilsonAction n beta inside U_ext))))
      (Conditioned.expAdd decayExp
        (-ℝ incidentWilsonAction n beta inside U_inside U_ext)
        (-ℝ exteriorWilsonAction n beta inside U_ext))

  ----------------------------------------------------------------------
  -- 6. Single-link Haar factorization & formal ratio cancellation
  ----------------------------------------------------------------------

  module SingleLinkConditional
      (decayExp : Conditioned.DecayingRealExponential)
      (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
      (ordered : Ordered.OneLinkOrderedHaarAlgebra oneLink)
    where

    singleLinkGibbs :
      (n : Nat) (beta : ℝ)
      (b₀ : Torus.PositiveBond (suc n))
      (U_ext : Links n)
      (u : SUN.SUNMatrixElement theory) → ℝ
    singleLinkGibbs n beta b₀ U_ext u =
      Variable.periodicSUNGibbsDensity theory traceData
        (Conditioned.positive decayExp) n beta
        (updateSingleBond b₀ u U_ext)

    singleLinkIncidentBoltzmann :
      (n : Nat) (beta : ℝ)
      (b₀ : Torus.PositiveBond (suc n))
      (U_ext : Links n)
      (u : SUN.SUNMatrixElement theory) → ℝ
    singleLinkIncidentBoltzmann n beta b₀ U_ext u =
      incidentBoltzmann decayExp n beta (b₀ ∷ []) (λ _ → u) U_ext

    singleLinkExteriorBoltzmann :
      (n : Nat) (beta : ℝ)
      (b₀ : Torus.PositiveBond (suc n))
      (U_ext : Links n) → ℝ
    singleLinkExteriorBoltzmann n beta b₀ U_ext =
      exteriorBoltzmann decayExp n beta (b₀ ∷ []) U_ext

    singleLinkConditionalNumeratorFactorization :
      (n : Nat) (beta : ℝ)
      (b₀ : Torus.PositiveBond (suc n))
      (U_ext : Links n)
      (observable : SUN.SUNMatrixElement theory → ℝ) →
      Haar.integrateOne oneLink
        (λ u → singleLinkGibbs n beta b₀ U_ext u *ℝ observable u)
      ≡ singleLinkExteriorBoltzmann n beta b₀ U_ext
        *ℝ Haar.integrateOne oneLink
          (λ u → singleLinkIncidentBoltzmann n beta b₀ U_ext u *ℝ observable u)
    singleLinkConditionalNumeratorFactorization n beta b₀ U_ext observable =
      let
        ext = singleLinkExteriorBoltzmann n beta b₀ U_ext
      in
      trans
        (Haar.integrateCongruent oneLink _ _
          (λ u →
            trans
              (cong (_*ℝ observable u)
                (su3BoltzmannFactorization decayExp n beta (b₀ ∷ []) (λ _ → u) U_ext))
              (trans
                (*-assoc (singleLinkIncidentBoltzmann n beta b₀ U_ext u) ext (observable u))
                (trans
                  (cong (singleLinkIncidentBoltzmann n beta b₀ U_ext u *ℝ_)
                    (*-comm ext (observable u)))
                  (trans
                    (sym (*-assoc (singleLinkIncidentBoltzmann n beta b₀ U_ext u) (observable u) ext))
                    (*-comm (singleLinkIncidentBoltzmann n beta b₀ U_ext u *ℝ observable u) ext))))))
        (Ordered.oneScale ordered ext _)

    singleLinkConditionalDenominatorFactorization :
      (n : Nat) (beta : ℝ)
      (b₀ : Torus.PositiveBond (suc n))
      (U_ext : Links n) →
      Haar.integrateOne oneLink
        (singleLinkGibbs n beta b₀ U_ext)
      ≡ singleLinkExteriorBoltzmann n beta b₀ U_ext
        *ℝ Haar.integrateOne oneLink
          (singleLinkIncidentBoltzmann n beta b₀ U_ext)
    singleLinkConditionalDenominatorFactorization n beta b₀ U_ext =
      let
        ext = singleLinkExteriorBoltzmann n beta b₀ U_ext
      in
      trans
        (Haar.integrateCongruent oneLink _ _
          (λ u →
            trans
              (su3BoltzmannFactorization decayExp n beta (b₀ ∷ []) (λ _ → u) U_ext)
              (*-comm (singleLinkIncidentBoltzmann n beta b₀ U_ext u) ext)))
        (Ordered.oneScale ordered ext _)

    singleLinkConditionalRatioCancellation :
      (divide : ℝ → ℝ → ℝ)
      (cancelPositiveLeft :
        ∀ {c a b : ℝ} → 0ℝ <ℝ c → divide (c *ℝ a) (c *ℝ b) ≡ divide a b)
      (n : Nat) (beta : ℝ)
      (b₀ : Torus.PositiveBond (suc n))
      (U_ext : Links n)
      (observable : SUN.SUNMatrixElement theory → ℝ) →
      divide
        (Haar.integrateOne oneLink
          (λ u → singleLinkGibbs n beta b₀ U_ext u *ℝ observable u))
        (Haar.integrateOne oneLink
          (singleLinkGibbs n beta b₀ U_ext))
      ≡ divide
          (Haar.integrateOne oneLink
            (λ u → singleLinkIncidentBoltzmann n beta b₀ U_ext u *ℝ observable u))
          (Haar.integrateOne oneLink
            (singleLinkIncidentBoltzmann n beta b₀ U_ext))
    singleLinkConditionalRatioCancellation divide cancelPositiveLeft n beta b₀ U_ext observable =
      let
        ext = singleLinkExteriorBoltzmann n beta b₀ U_ext
        extPos : 0ℝ <ℝ ext
        extPos =
          Exp.expPositive (Conditioned.positive decayExp)
            (-ℝ exteriorWilsonAction n beta (b₀ ∷ []) U_ext)
      in
      trans
        (cong₂ divide
          (singleLinkConditionalNumeratorFactorization n beta b₀ U_ext observable)
          (singleLinkConditionalDenominatorFactorization n beta b₀ U_ext))
        (cancelPositiveLeft extPos)

------------------------------------------------------------------------
-- 7. Concrete SU(3) instantiation on ConcreteMatrix 3
------------------------------------------------------------------------

module ConcreteSU3LocalIncidentExterior
    (theory : SUN.CertifiedSUNMatrixTheory 3
      (ConcreteRange.ConcreteMatrix 3) ConcreteRange.C.ComplexPair)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
  where

  open SU3LocalIncidentExterior theory traceData public

su3LocalIncidentExteriorDecompositionLevel : ProofLevel
su3LocalIncidentExteriorDecompositionLevel = machineChecked
