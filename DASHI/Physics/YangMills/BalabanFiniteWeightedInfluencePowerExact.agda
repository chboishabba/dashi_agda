{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanFiniteWeightedInfluencePowerExact where

------------------------------------------------------------------------
-- ROW C BIDI SPATIAL ENGINE: ONE WEIGHTED HESSIAN ROW -> ALL DYSON POWERS
--
-- The CMP116 forward lane naturally provides an EXPONENTIALLY WEIGHTED Hessian
-- row.  The stochastic finite-speed consumer needs propagation of that weight
-- through repeated derivative interactions.  Exact finite matrix algebra gives
-- the missing bridge.
--
-- Let w satisfy
--
--       1 <= w(x,y),
--       w(x,z) <= w(x,y) w(y,z),
--
-- and let M>=0 obey the uniform weighted row bound
--
--       sum_y w(x,y) M(x,y) <= rho.
--
-- Then for every positive matrix power
--
--       sum_y w(x,y) M^n(x,y) <= rho^n.
--
-- Thus exponential spatial weighting is stable under the entire finite Dyson
-- series.  The physical YM input is only same-object identification of M with
-- the absolute covariant derivative generator and the one weighted CMP116 row.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Rational.Base as ℚ using
  (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; NonNegative)
import Data.Rational.Properties as ℚP
import Data.Rational.Tactic.RingSolver as ℚRing
open import Relation.Binary.PropositionalEquality using (cong; subst; sym; trans)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanPhysicalBlockFibreSumsExact as Sums
import DASHI.Physics.YangMills.BalabanP33RationalQuaternionNormSquaredExact as Norm
import DASHI.Physics.YangMills.BalabanFiniteInfluenceRowMassPowerExact as Power
import DASHI.Physics.YangMills.BalabanFiniteInfluenceNonnegativePowersExact as Positive

sumMono :
  ∀ {A : Set} (values : List A) (left right : A → ℚ) →
  (∀ value → left value ≤ right value) →
  Sums.sumRational values left ≤ Sums.sumRational values right
sumMono [] left right pointwise = ℚP.≤-refl
sumMono (value ∷ values) left right pointwise =
  ℚP.+-mono-≤
    (pointwise value)
    (sumMono values left right pointwise)

mulNN : ∀ {left right : ℚ} → 0ℚ ≤ left → 0ℚ ≤ right → 0ℚ ≤ left * right
mulNN {left} {right} leftNN rightNN =
  let
    instance
      leftNonnegative : NonNegative left
      leftNonnegative = ℚ.nonNegative leftNN
      rightNonnegative : NonNegative right
      rightNonnegative = ℚ.nonNegative rightNN
  in
  ℚP.nonNegative⁻¹ (left * right)

record WeightedFiniteInfluenceMajorant (Site : Set) : Set₁ where
  field
    sites : List Site
    influence weight : Site → Site → ℚ

    influenceNonnegative : ∀ x y → 0ℚ ≤ influence x y
    weightNonnegative : ∀ x y → 0ℚ ≤ weight x y
    weightAtLeastOne : ∀ x y → 1ℚ ≤ weight x y
    weightTriangle : ∀ x middle y →
      weight x y ≤ weight x middle * weight middle y

    weightedRowMass : ℚ
    weightedRowMassNonnegative : 0ℚ ≤ weightedRowMass
    weightedRowMassBound : ∀ x →
      Sums.sumRational sites (λ y → weight x y * influence x y)
      ≤ weightedRowMass

open WeightedFiniteInfluenceMajorant public

influenceBelowWeightedInfluence :
  ∀ {Site} (dataSet : WeightedFiniteInfluenceMajorant Site) x y →
  influence dataSet x y
  ≤ weight dataSet x y * influence dataSet x y
influenceBelowWeightedInfluence dataSet x y =
  let
    scaled = Norm.scaleʳ-nonNeg
      (influenceNonnegative dataSet x y)
      (weightAtLeastOne dataSet x y)
  in
  subst
    (λ left → left ≤ weight dataSet x y * influence dataSet x y)
    (ℚP.*-identityˡ (influence dataSet x y))
    scaled

unweightedRowBound :
  ∀ {Site} (dataSet : WeightedFiniteInfluenceMajorant Site) x →
  Sums.sumRational (sites dataSet) (influence dataSet x)
  ≤ weightedRowMass dataSet
unweightedRowBound dataSet x =
  ℚP.≤-trans
    (sumMono
      (sites dataSet)
      (influence dataSet x)
      (λ y → weight dataSet x y * influence dataSet x y)
      (influenceBelowWeightedInfluence dataSet x))
    (weightedRowMassBound dataSet x)

asUnweightedMajorant :
  ∀ {Site} → WeightedFiniteInfluenceMajorant Site →
  Power.NonnegativeFiniteInfluenceMajorant Site
asUnweightedMajorant dataSet = record
  { Power.NonnegativeFiniteInfluenceMajorant.sites = sites dataSet
  ; Power.NonnegativeFiniteInfluenceMajorant.majorant = influence dataSet
  ; Power.NonnegativeFiniteInfluenceMajorant.majorantNonnegative =
      influenceNonnegative dataSet
  ; Power.NonnegativeFiniteInfluenceMajorant.rowMass = weightedRowMass dataSet
  ; Power.NonnegativeFiniteInfluenceMajorant.rowMassNonnegative =
      weightedRowMassNonnegative dataSet
  ; Power.NonnegativeFiniteInfluenceMajorant.rowMassBound =
      unweightedRowBound dataSet
  }

influencePower :
  ∀ {Site} → WeightedFiniteInfluenceMajorant Site → Nat → Site → Site → ℚ
influencePower dataSet =
  Power.majorantPowerPositive (asUnweightedMajorant dataSet)

influencePowerNonnegative :
  ∀ {Site} (dataSet : WeightedFiniteInfluenceMajorant Site) n x y →
  0ℚ ≤ influencePower dataSet n x y
influencePowerNonnegative dataSet =
  Positive.powerEntriesNonnegative (asUnweightedMajorant dataSet)

weightedPowerRow :
  ∀ {Site} → WeightedFiniteInfluenceMajorant Site → Nat → Site → ℚ
weightedPowerRow dataSet n x =
  Sums.sumRational (sites dataSet)
    (λ y → weight dataSet x y * influencePower dataSet n x y)

weightedPowerRowZero :
  ∀ {Site} (dataSet : WeightedFiniteInfluenceMajorant Site) x →
  weightedPowerRow dataSet zero x
  ≤ weightedRowMass dataSet
weightedPowerRowZero dataSet = weightedRowMassBound dataSet

weightedProductPointwise :
  ∀ {Site} (dataSet : WeightedFiniteInfluenceMajorant Site)
    n x middle y →
  weight dataSet x y
    * (influencePower dataSet n x middle * influence dataSet middle y)
  ≤ (weight dataSet x middle * influencePower dataSet n x middle)
      * (weight dataSet middle y * influence dataSet middle y)
weightedProductPointwise dataSet n x middle y =
  let
    p = influencePower dataSet n x middle
    m = influence dataSet middle y

    pmNN = mulNN
      (influencePowerNonnegative dataSet n x middle)
      (influenceNonnegative dataSet middle y)

    weightedTriangle = Norm.scaleʳ-nonNeg pmNN
      (weightTriangle dataSet x middle y)
  in
  subst
    (λ left → left ≤
      (weight dataSet x middle * p)
        * (weight dataSet middle y * m))
    (ℚRing.solve-∀
      (weight dataSet x y) p m)
    (subst
      (λ right →
        weight dataSet x y * (p * m) ≤ right)
      (ℚRing.solve-∀
        (weight dataSet x middle)
        (weight dataSet middle y) p m)
      weightedTriangle)

weightedInnerProductBound :
  ∀ {Site} (dataSet : WeightedFiniteInfluenceMajorant Site)
    n x middle →
  Sums.sumRational (sites dataSet)
    (λ y →
      weight dataSet x y
        * (influencePower dataSet n x middle * influence dataSet middle y))
  ≤ (weight dataSet x middle * influencePower dataSet n x middle)
      * weightedRowMass dataSet
weightedInnerProductBound dataSet n x middle =
  let
    pointwise = sumMono
      (sites dataSet)
      (λ y →
        weight dataSet x y
          * (influencePower dataSet n x middle * influence dataSet middle y))
      (λ y →
        (weight dataSet x middle * influencePower dataSet n x middle)
          * (weight dataSet middle y * influence dataSet middle y))
      (weightedProductPointwise dataSet n x middle)

    scale = weight dataSet x middle * influencePower dataSet n x middle
    scaleNN = mulNN
      (weightNonnegative dataSet x middle)
      (influencePowerNonnegative dataSet n x middle)

    factored :
      Sums.sumRational (sites dataSet)
        (λ y → scale * (weight dataSet middle y * influence dataSet middle y))
      ≡ scale * Sums.sumRational (sites dataSet)
        (λ y → weight dataSet middle y * influence dataSet middle y)
    factored = Sums.sumRationalScale
      scale (sites dataSet)
      (λ y → weight dataSet middle y * influence dataSet middle y)

    scaledRow = Norm.scaleNonnegative scale scaleNN
      (weightedRowMassBound dataSet middle)
  in
  ℚP.≤-trans pointwise
    (subst
      (λ left → left ≤ scale * weightedRowMass dataSet)
      (sym factored)
      scaledRow)

weightedPowerSuccessorExpansion :
  ∀ {Site} (dataSet : WeightedFiniteInfluenceMajorant Site)
    n x →
  weightedPowerRow dataSet (suc n) x
  ≡ Sums.sumRational (sites dataSet)
      (λ middle →
        Sums.sumRational (sites dataSet)
          (λ y →
            weight dataSet x y
              * (influencePower dataSet n x middle
                * influence dataSet middle y)))
weightedPowerSuccessorExpansion dataSet n x =
  let
    base = asUnweightedMajorant dataSet

    distributeOuter :
      weightedPowerRow dataSet (suc n) x
      ≡ Sums.sumRational (sites dataSet)
          (λ y →
            Sums.sumRational (sites dataSet)
              (λ middle →
                weight dataSet x y
                  * (influencePower dataSet n x middle
                    * influence dataSet middle y)))
    distributeOuter =
      Sums.sumRationalCong
        (sites dataSet)
        (λ y →
          weight dataSet x y *
            Power.matrixCompose base
              (Power.majorantPowerPositive base n)
              (Power.majorant base) x y)
        (λ y →
          Sums.sumRational (sites dataSet)
            (λ middle →
              weight dataSet x y
                * (influencePower dataSet n x middle
                  * influence dataSet middle y)))
        (λ y →
          Sums.sumRationalScale
            (weight dataSet x y)
            (sites dataSet)
            (λ middle →
              influencePower dataSet n x middle * influence dataSet middle y))
  in
  trans distributeOuter
    (Power.sumSwap
      (sites dataSet)
      (sites dataSet)
      (λ middle y →
        weight dataSet x y
          * (influencePower dataSet n x middle * influence dataSet middle y)))

weightedPowerStep :
  ∀ {Site} (dataSet : WeightedFiniteInfluenceMajorant Site)
    n x →
  weightedPowerRow dataSet (suc n) x
  ≤ weightedRowMass dataSet * weightedPowerRow dataSet n x
weightedPowerStep dataSet n x =
  let
    expanded = weightedPowerSuccessorExpansion dataSet n x

    innerBound = sumMono
      (sites dataSet)
      (λ middle →
        Sums.sumRational (sites dataSet)
          (λ y →
            weight dataSet x y
              * (influencePower dataSet n x middle * influence dataSet middle y)))
      (λ middle →
        (weight dataSet x middle * influencePower dataSet n x middle)
          * weightedRowMass dataSet)
      (weightedInnerProductBound dataSet n x)

    factored :
      Sums.sumRational (sites dataSet)
        (λ middle →
          (weight dataSet x middle * influencePower dataSet n x middle)
            * weightedRowMass dataSet)
      ≡ weightedRowMass dataSet * weightedPowerRow dataSet n x
    factored =
      trans
        (Sums.sumRationalCong
          (sites dataSet)
          (λ middle →
            (weight dataSet x middle * influencePower dataSet n x middle)
              * weightedRowMass dataSet)
          (λ middle →
            weightedRowMass dataSet
              * (weight dataSet x middle * influencePower dataSet n x middle))
          (λ middle → ℚP.*-comm
            (weight dataSet x middle * influencePower dataSet n x middle)
            (weightedRowMass dataSet)))
        (Sums.sumRationalScale
          (weightedRowMass dataSet)
          (sites dataSet)
          (λ middle →
            weight dataSet x middle * influencePower dataSet n x middle))
  in
  subst
    (λ left → left ≤ weightedRowMass dataSet * weightedPowerRow dataSet n x)
    expanded
    (subst
      (λ right →
        Sums.sumRational (sites dataSet)
          (λ middle →
            Sums.sumRational (sites dataSet)
              (λ y →
                weight dataSet x y
                  * (influencePower dataSet n x middle
                    * influence dataSet middle y)))
        ≤ right)
      factored
      innerBound)

weightedPowerRowBound :
  ∀ {Site} (dataSet : WeightedFiniteInfluenceMajorant Site)
    n x →
  weightedPowerRow dataSet n x
  ≤ Power.rationalPower (weightedRowMass dataSet) (suc n)
weightedPowerRowBound dataSet zero x = weightedPowerRowZero dataSet x
weightedPowerRowBound dataSet (suc n) x =
  let
    step = weightedPowerStep dataSet n x
    scaled = Norm.scaleNonnegative
      (weightedRowMass dataSet)
      (weightedRowMassNonnegative dataSet)
      (weightedPowerRowBound dataSet n x)
  in
  ℚP.≤-trans step
    (subst
      (λ right →
        weightedRowMass dataSet * weightedPowerRow dataSet n x ≤ right)
      (ℚP.*-comm
        (weightedRowMass dataSet)
        (Power.rationalPower (weightedRowMass dataSet) (suc n)))
      scaled)

finiteWeightedInfluencePowerAlgebraLevel : ProofLevel
finiteWeightedInfluencePowerAlgebraLevel = machineChecked

finiteWeightedInfluenceAllPowerRowLevel : ProofLevel
finiteWeightedInfluenceAllPowerRowLevel = machineChecked

-- Physical Row-C spatial leaf after this theorem: instantiate the literal
-- derivative generator and an exponential/submultiplicative weight from the SAME
-- spatial metric used by the CMP116 Hessian mark.  The one weighted row estimate
-- then propagates through all finite Dyson powers automatically.
literalYMWeightedDerivativeGeneratorLevel : ProofLevel
literalYMWeightedDerivativeGeneratorLevel = conditional


------------------------------------------------------------------------
-- Terminal Perron half-cylinder: inhomogeneous positive comparison.
-- Reuse the same finite sums and nonnegative row algebra. The physical
-- left-boundary forcing is not silently discarded in a homogeneous
-- power estimate. A positive geometric/Perron supersolution bounds every
-- finite Neumann iterate, even when the unweighted row exceeds one.
------------------------------------------------------------------------

affineInfluenceIterate :
  ∀ {Site : Set} → List Site → (Site → Site → ℚ) →
  (Site → ℚ) → Nat → Site → ℚ
affineInfluenceIterate sites influence source zero x = 0ℚ
affineInfluenceIterate sites influence source (suc n) x =
  source x + Sums.sumRational sites
    (λ y → influence x y * affineInfluenceIterate sites influence source n y)

affineInfluenceNonnegative :
  ∀ {Site : Set} (sites : List Site) (influence : Site → Site → ℚ)
    (source : Site → ℚ) →
  (∀ x y → 0ℚ ≤ influence x y) →
  (∀ x → 0ℚ ≤ source x) →
  ∀ n x → 0ℚ ≤ affineInfluenceIterate sites influence source n x
affineInfluenceNonnegative sites influence source inn snn zero x = ℚP.≤-refl
affineInfluenceNonnegative sites influence source inn snn (suc n) x =
  subst (λ lower → lower ≤ affineInfluenceIterate sites influence source (suc n) x)
    (ℚP.+-identityˡ 0ℚ)
    (ℚP.+-mono-≤ (snn x)
      (Positive.sumRationalNonnegative sites _
        (λ y → mulNN (inn x y)
          (affineInfluenceNonnegative sites influence source inn snn n y))))

affineInfluenceBelowSupersolution :
  ∀ {Site : Set} (sites : List Site) (influence : Site → Site → ℚ)
    (source barrier : Site → ℚ) →
  (∀ x y → 0ℚ ≤ influence x y) →
  (∀ x → 0ℚ ≤ barrier x) →
  (∀ x → source x + Sums.sumRational sites
      (λ y → influence x y * barrier y) ≤ barrier x) →
  ∀ n x → affineInfluenceIterate sites influence source n x ≤ barrier x
affineInfluenceBelowSupersolution sites influence source barrier inn bnn super zero x =
  bnn x
affineInfluenceBelowSupersolution sites influence source barrier inn bnn super (suc n) x =
  ℚP.≤-trans
    (ℚP.+-mono-≤ ℚP.≤-refl
      (sumMono sites _ _
        (λ y → Norm.scaleNonnegative (influence x y) (inn x y)
          (affineInfluenceBelowSupersolution
            sites influence source barrier inn bnn super n y))))
    (super x)


------------------------------------------------------------------------
-- Paper 0 scale-graph barrier: arbitrary original trajectory and
-- time-dependent rows, forcing, and comparison profile.
-- Reuse the exact finite sum monotonicity and scaling laws above.
-- No equality with a freshly constructed zero-start Neumann iterate
-- is required; the physical trajectory supplies its actual row inequality.
------------------------------------------------------------------------

affineTrajectoryBelowSupersolution :
  ∀ {Site : Set} (sites : List Site)
    (influence : Nat → Site → Site → ℚ)
    (source trajectory barrier : Nat → Site → ℚ) →
  (∀ n x y → 0ℚ ≤ influence n x y) →
  (∀ x → trajectory zero x ≤ barrier zero x) →
  (∀ n x → trajectory (suc n) x ≤
    source n x + Sums.sumRational sites
      (λ y → influence n x y * trajectory n y)) →
  (∀ n x → source n x + Sums.sumRational sites
    (λ y → influence n x y * barrier n y) ≤ barrier (suc n) x) →
  ∀ n x → trajectory n x ≤ barrier n x
affineTrajectoryBelowSupersolution sites influence source trajectory barrier
  inn initial step super zero x = initial x
affineTrajectoryBelowSupersolution sites influence source trajectory barrier
  inn initial step super (suc n) x =
  ℚP.≤-trans (step n x)
    (ℚP.≤-trans
      (ℚP.+-mono-≤ ℚP.≤-refl
        (sumMono sites _ _
          (λ y → Norm.scaleNonnegative (influence n x y) (inn n x y)
            (affineTrajectoryBelowSupersolution sites influence source
              trajectory barrier inn initial step super n y))))
      (super n x))

-- For Paper 0, choose a constant barrier strictly below one, or a
-- varying positive weighted profile with each entry below one.
-- The actual ratio update, projection fidelity and lane-specific
-- supersolution inequalities remain physical/source obligations.
-- Source-written extension; no fresh native acceptance.
