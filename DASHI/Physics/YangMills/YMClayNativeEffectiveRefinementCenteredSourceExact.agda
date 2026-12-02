module DASHI.Physics.YangMills.YMClayNativeEffectiveRefinementCenteredSourceExact where

-- Actual fine Wilson pullback versus actual bare coarse Wilson law.
-- Preserve the entire fibre/spectator density. Use the native dyadic
-- cutoff itself (not an unproved definitional identification with the
-- tower's arithmetic expression). No physical tail estimate asserted.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Vec.Base using (Vec)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using
  (cong; cong₂; sym; trans; subst)
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ; 0ℝ; 1ℝ; _+ℝ_; _*ℝ_; _-ℝ_; -ℝ_; absℝ; _≤ℝ_;
    ≤ℝ-refl; ≤ℝ-trans; ≤ℝ-total; subNonnegative; subAddCancel;
    addSubCancel; +-identityʳ; +-identityˡ; *-comm; *-assoc;
    mulOneʳ; mulZeroʳ; mulZeroˡ; subSelf; subEqAddNeg; negℝ-mulˡ;
    subMulDistributes; mulSubDistributes; absMul; leAbs; negLeAbs;
    absOfNonnegative; absOfNonpositive; absNonnegative; +-mono-≤)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.YangMills.YMClaySUNPeriodicWilsonDensityCoreExact as Density
import DASHI.Physics.YangMills.YMClaySUNVariablePhysicalCutoffFamilyExact as Phys
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.YangMillsPhysicalFiniteMeasureCylinderAlgebraExact as Finite
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayNative1024WeightedWilsonReindexExact as Cong
import DASHI.Physics.YangMills.YMClayOriginalWilsonF19ConcreteWeightExact as Original
import DASHI.Physics.YangMills.YMClayOriginalWilsonPairSpectatorDecoderExact as Split
import DASHI.Physics.YangMills.YMClaySUNWeightedDisjointPairFibreReparamExact as Fibre
import DASHI.Physics.YangMills.YMClayW1VariableScaleSourceFamilyExact as Var
import DASHI.Physics.YangMills.YMClayW1ActualVariableWilsonSourceExact as Actual
import DASHI.Physics.YangMills.YMClayR445VariableDyadicBondSlotExact as Geo
import DASHI.Physics.YangMills.YMClaySUNNativeBlockedPositiveHolonomyExact as Block
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus

open import Data.Sum using (inj₁; inj₂)
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as Ordered
import DASHI.Physics.YangMills.YMClayW1NativePhysicalIntegralWeldExact as Weld
import DASHI.Physics.YangMills.YMClayE1OriginalDyadicRefinementSourceExact as DRef

module _
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    (divide : ℝ → ℝ → ℝ)
    (ordered : Ordered.OneLinkOrderedHaarAlgebra oneLink)
    where

  Link = SUN.SUNMatrixElement theory
  Pair = Torus.Product Link Link
  CoarseVec : Nat → Set
  CoarseVec m = Vec Link (Actual.pairCount m)

  join = Actual.joinFineBonds theory traceData exponential beta
    oneLink bilateral divide

  measure = Phys.physicalFiniteCutoffMeasure theory traceData exponential
    beta oneLink bilateral divide

  castIntegral = Weld.castIntegral theory traceData exponential beta
    oneLink bilateral divide

  canonicalFine = Weld.canonicalIntegralIsFineCoefficient theory traceData
    exponential beta oneLink bilateral divide

  canonicalCoarse = Weld.canonicalIntegralIsCoarseCoefficient theory traceData
    exponential beta oneLink bilateral divide

  blockVector = Weld.nativeBlockedVectorIsW1PairVector theory traceData
    exponential beta oneLink bilateral divide

  module Source = Var.Variable theory oneLink bilateral
    Actual.pairCount Actual.spectatorCount

  I : ∀ {n} → (Vec Link n → ℝ) → ℝ
  I = Haar.productIntegral oneLink

  IExt : ∀ {n} (f g : Vec Link n → ℝ) →
    (∀ v → f v ≡ g v) → I f ≡ I g
  IExt = Cong.productIntegralCongruent oneLink

  IRightScale : ∀ {n} (f : Vec Link n → ℝ) c →
    I (λ v → f v *ℝ c) ≡ I f *ℝ c
  IRightScale f c =
    trans (IExt _ _ (λ v → *-comm (f v) c))
      (trans (Ordered.productIntegralScale oneLink ordered c f)
        (*-comm c (I f)))

  ISub : ∀ {n} (f g : Vec Link n → ℝ) →
    I (λ v → f v -ℝ g v) ≡ I f -ℝ I g
  ISub f g =
    trans
      (sym (addSubCancel (I (λ v → f v -ℝ g v)) (I g)))
      (cong (λ x → x -ℝ I g)
        (trans
          (sym (Ordered.productIntegralAdd oneLink ordered
            (λ v → f v -ℝ g v) g))
          (IExt _ f (λ v → subAddCancel (f v) (g v)))))

  IMono : ∀ {n} (f g : Vec Link n → ℝ) →
    (∀ v → f v ≤ℝ g v) → I f ≤ℝ I g
  IMono f g order =
    let diff = Ordered.productIntegralPositive oneLink ordered
          (λ v → g v -ℝ f v) (λ v → subNonnegative (order v))
        nonnegative = subst (λ x → 0ℝ ≤ℝ x) (ISub g f) diff
    in subst (λ x → I f ≤ℝ x) (subAddCancel (I g) (I f))
      (subst (λ x → x ≤ℝ (I g -ℝ I f) +ℝ I f)
        (+-identityˡ (I f))
        (+-mono-≤ nonnegative ≤ℝ-refl))

  minusOneTimes : ∀ a → (-ℝ 1ℝ) *ℝ a ≡ -ℝ a
  minusOneTimes a =
    trans (negℝ-mulˡ 1ℝ a)
      (cong (-ℝ_) (trans (*-comm 1ℝ a) (mulOneʳ a)))

  INeg : ∀ {n} (f : Vec Link n → ℝ) →
    I (λ v → -ℝ f v) ≡ -ℝ I f
  INeg f =
    trans (IExt _ _ (λ v → sym (minusOneTimes (f v))))
      (trans (Ordered.productIntegralScale oneLink ordered (-ℝ 1ℝ) f)
        (minusOneTimes (I f)))

  IAbsBound : ∀ {n} (f : Vec Link n → ℝ) →
    absℝ (I f) ≤ℝ I (λ v → absℝ (f v))
  IAbsBound f with ≤ℝ-total (I f) 0ℝ
  ... | inj₁ nonpositive =
    subst (λ x → x ≤ℝ I (λ v → absℝ (f v)))
      (sym (absOfNonpositive nonpositive))
      (subst (λ x → x ≤ℝ I (λ v → absℝ (f v)))
        (INeg f) (IMono (λ v → -ℝ f v) (λ v → absℝ (f v))
          (λ v → negLeAbs (f v))))
  ... | inj₂ nonnegative =
    subst (λ x → x ≤ℝ I (λ v → absℝ (f v)))
      (sym (absOfNonnegative nonnegative))
      (IMono f (λ v → absℝ (f v)) (λ v → leAbs (f v)))

  -- A fine chart at the literal native cutoff, with the original
  -- canonical decoder. Its arity cast is the existing geometry equality.
  nativeField : ∀ m → Vec Pair (Actual.pairCount m) →
    Vec Link (Actual.spectatorCount m) →
    Geo.Geometry.FineBond (suc m) → Link
  nativeField m pairs spectators =
    Codec.decodeOriginalBonds (suc m * 2)
      (subst (Vec Link) (sym (Actual.geometryCountExact m))
        (join m pairs spectators))

  fieldEncodesJoin : ∀ m pairs spectators →
    Actual.Positional.canonicalVector m (nativeField m pairs spectators)
      ≡ join m pairs spectators
  fieldEncodesJoin m pairs spectators =
    let v = join m pairs spectators
        eq = Actual.geometryCountExact m
    in trans (cong (subst (Vec Link) eq)
      (Codec.originalBondsEncodeDecodeExactly (suc m * 2)
        (subst (Vec Link) (sym eq) v)))
      (Actual.substThenUnsubst eq v)

  chartReadout : ∀ m pairs spectators →
    Torus.pair
      (Actual.Positional.selectedPairs m (nativeField m pairs spectators))
      (Actual.Positional.spectators m (nativeField m pairs spectators))
      ≡ Torus.pair pairs spectators
  chartReadout m pairs spectators =
    trans (sym (Actual.splitOriginalFieldAtPhysicalPositions
      theory traceData exponential beta oneLink bilateral divide
      m (nativeField m pairs spectators)))
      (trans
        (cong (Actual.splitFineBonds theory traceData exponential beta
          oneLink bilateral divide m) (fieldEncodesJoin m pairs spectators))
        (Actual.splitJoinFineBonds theory traceData exponential beta
          oneLink bilateral divide m pairs spectators))

  chartBlockVector : ∀ m pairs spectators →
    Codec.encodeOriginalBonds (suc m)
      (Block.nativeSUNBlockLinks {m = m} {l = 1} theory
        (nativeField m pairs spectators))
      ≡ Fibre.actualPairBlockVector theory oneLink bilateral pairs
  chartBlockVector m pairs spectators =
    trans (sym (blockVector m (nativeField m pairs spectators)))
      (cong (Fibre.actualPairBlockVector theory oneLink bilateral)
        (cong Torus.first (chartReadout m pairs spectators)))

  actualFineWeight : ∀ m → Vec Pair (Actual.pairCount m) →
    Vec Link (Actual.spectatorCount m) → ℝ
  actualFineWeight m pairs spectators =
    Physical.density (measure (DRef.nextCutoff m))
      (nativeField m pairs spectators)

  spectatorIntegrated : ∀ m → Vec Pair (Actual.pairCount m) → ℝ
  spectatorIntegrated m pairs = I (actualFineWeight m pairs)

  effective : ∀ m → CoarseVec m → ℝ
  effective m = Fibre.originalAllPairsEffectiveDensity
    theory oneLink bilateral (spectatorIntegrated m)

  bare : ∀ m → CoarseVec m → ℝ
  bare m blocks = Physical.density (measure m)
    (Codec.decodeOriginalBonds (suc m) blocks)

  Zf : Nat → ℝ
  Zf m = I (effective m)

  Zb : Nat → ℝ
  Zb m = I (bare m)

  -- Actual fine partition, with the same literal native cutoff beta.
  actualFinePartition : ∀ m →
    Physical.partitionFunction (measure (DRef.nextCutoff m)) ≡ Zf m
  actualFinePartition m =
    let weight = λ v → Physical.density (measure (DRef.nextCutoff m))
          (Codec.decodeOriginalBonds (suc m * 2) v)
        eq = Actual.geometryCountExact m
    in trans (sym (castIntegral (sym eq) weight))
      (canonicalCoarse m (λ v → weight (subst (Vec Link) (sym eq) v)))

  actualBarePartition : ∀ m →
    Physical.partitionFunction (measure m) ≡ Zb m
  actualBarePartition m = refl

  pairIntegralCongruent : ∀ {n} (f g : Vec Pair n → ℝ) →
    (∀ v → f v ≡ g v) →
    Fibre.finePairsIntegral theory oneLink bilateral f
      ≡ Fibre.finePairsIntegral theory oneLink bilateral g
  pairIntegralCongruent {n = zero} f g same = same V.[]
  pairIntegralCongruent {n = suc n} f g same =
    Haar.integrateCongruent oneLink _ _
      (λ first → Haar.integrateCongruent oneLink _ _
        (λ second → pairIntegralCongruent
          (λ tail → f (Torus.pair first second V.∷ tail))
          (λ tail → g (Torus.pair first second V.∷ tail))
          (λ tail → same (Torus.pair first second V.∷ tail))))

  -- Same coarse test pulled back through the actual native holonomy.
  -- Nothing is averaged in place of the observable's full product.
  actualFinePullbackNumerator : ∀ m (f : CoarseVec m → ℝ) →
    Finite.unnormalizedNumerator (measure (DRef.nextCutoff m))
      (λ links → f (Codec.encodeOriginalBonds (suc m)
        (Block.nativeSUNBlockLinks {m = m} {l = 1} theory links)))
    ≡ I (λ blocks → effective m blocks *ℝ f blocks)
  actualFinePullbackNumerator m f =
    let weight = λ v → let links = Codec.decodeOriginalBonds (suc m * 2) v in
          Physical.density (measure (DRef.nextCutoff m)) links *ℝ
          f (Codec.encodeOriginalBonds (suc m)
            (Block.nativeSUNBlockLinks {m = m} {l = 1} theory links))
        eq = Actual.geometryCountExact m
    in trans (sym (castIntegral (sym eq) weight))
      (trans
        (canonicalFine m (λ v → weight (subst (Vec Link) (sym eq) v)))
        (trans
          (pairIntegralCongruent _ _
            (λ pairs →
              trans (IExt _ _
                (λ spectators → cong (λ v → actualFineWeight m pairs spectators *ℝ f v)
                  (chartBlockVector m pairs spectators)))
                (IRightScale (actualFineWeight m pairs)
                  (f (Fibre.actualPairBlockVector theory oneLink bilateral pairs)))))
          (Fibre.originalAllPairsWeightedHaarDisintegration
            theory oneLink bilateral ordered (spectatorIntegrated m) f)))

  actualBareNumerator : ∀ m (f : CoarseVec m → ℝ) →
    Finite.unnormalizedNumerator (measure m)
      (λ links → f (Codec.encodeOriginalBonds (suc m) links))
    ≡ I (λ blocks → bare m blocks *ℝ f blocks)
  actualBareNumerator m f =
    IExt _ _ (λ blocks →
      cong (λ v → bare m blocks *ℝ f v)
        (Codec.originalBondsEncodeDecodeExactly (suc m) blocks))

  -- The centered signed density, before division: exact normalization
  -- removes the extensive vacuum mode without discarding any source.
  crossDensity : ∀ m → CoarseVec m → ℝ
  crossDensity m v = Zb m *ℝ effective m v -ℝ Zf m *ℝ bare m v

  crossIntegral : ∀ m (f : CoarseVec m → ℝ) →
    I (λ v → crossDensity m v *ℝ f v)
      ≡ I (λ v → effective m v *ℝ f v) *ℝ Zb m
        -ℝ I (λ v → bare m v *ℝ f v) *ℝ Zf m
  crossIntegral m f =
    trans
      (IExt _ _ (λ v →
        trans (subMulDistributes (Zb m *ℝ effective m v)
          (Zf m *ℝ bare m v) (f v))
          (cong₂ _-ℝ_
            (*-assoc (Zb m) (effective m v) (f v))
            (*-assoc (Zf m) (bare m v) (f v)))))
      (trans (ISub _ _)
        (cong₂ _-ℝ_
          (trans (Ordered.productIntegralScale oneLink ordered
            (Zb m) (λ v → effective m v *ℝ f v))
            (*-comm (Zb m) (I (λ v → effective m v *ℝ f v))))
          (trans (Ordered.productIntegralScale oneLink ordered
            (Zf m) (λ v → bare m v *ℝ f v))
            (*-comm (Zf m) (I (λ v → bare m v *ℝ f v))))))

  crossMassZero : ∀ m → I (crossDensity m) ≡ 0ℝ
  crossMassZero m =
    trans (ISub _ _)
      (trans (cong₂ _-ℝ_
        (Ordered.productIntegralScale oneLink ordered (Zb m) (effective m))
        (Ordered.productIntegralScale oneLink ordered (Zf m) (bare m)))
        (trans (cong (λ x → x -ℝ Zf m *ℝ Zb m) (*-comm (Zb m) (Zf m)))
          (subSelf (Zf m *ℝ Zb m))))

  crossCentered : ∀ m (f : CoarseVec m → ℝ) c →
    I (λ v → crossDensity m v *ℝ (f v -ℝ c))
      ≡ I (λ v → crossDensity m v *ℝ f v)
  crossCentered m f c =
    trans (IExt _ _ (λ v → mulSubDistributes (crossDensity m v) (f v) c))
      (trans (ISub _ _)
        (trans (cong (λ x → I (λ v → crossDensity m v *ℝ f v) -ℝ x)
          (trans (IRightScale (crossDensity m) c)
            (trans (cong (λ x → x *ℝ c) (crossMassZero m)) (mulZeroˡ c))))
          (trans (sym (+-identityʳ (I (λ v → crossDensity m v *ℝ f v) -ℝ 0ℝ)))
            (subAddCancel (I (λ v → crossDensity m v *ℝ f v)) 0ℝ))))

  -- Exact actual cross numerator, prior to division by both partitions.
  nativeCross : ∀ m → (CoarseVec m → ℝ) → ℝ
  nativeCross m f =
    Finite.unnormalizedNumerator (measure (DRef.nextCutoff m))
      (λ links → f (Codec.encodeOriginalBonds (suc m)
        (Block.nativeSUNBlockLinks {m = m} {l = 1} theory links)))
      *ℝ Physical.partitionFunction (measure m)
    -ℝ Finite.unnormalizedNumerator (measure m)
      (λ links → f (Codec.encodeOriginalBonds (suc m) links))
      *ℝ Physical.partitionFunction (measure (DRef.nextCutoff m))

  nativeCrossIsCentered : ∀ m (f : CoarseVec m → ℝ) c →
    nativeCross m f ≡ I (λ v → crossDensity m v *ℝ (f v -ℝ c))
  nativeCrossIsCentered m f c =
    trans
      (cong₂ _-ℝ_
        (cong₂ _*ℝ_ (actualFinePullbackNumerator m f) (actualBarePartition m))
        (cong₂ _*ℝ_ (actualBareNumerator m f) (actualFinePartition m)))
      (trans (sym (crossIntegral m f)) (sym (crossCentered m f c)))

  -- A source-derived estimate: the unnormalized relative cross target
  -- is controlled by the actual weighted centered density residual.
  -- This does not yet bound that residual by a vanishing physical tail.
  actualCenteredCrossBound : ∀ m (f : CoarseVec m → ℝ) c →
    absℝ (nativeCross m f) ≤ℝ
      I (λ v → absℝ (crossDensity m v) *ℝ absℝ (f v -ℝ c))
  actualCenteredCrossBound m f c =
    subst (λ x → x ≤ℝ I (λ v →
      absℝ (crossDensity m v) *ℝ absℝ (f v -ℝ c)))
      (sym (cong absℝ (nativeCrossIsCentered m f c)))
      (subst (λ x → absℝ (I (λ v → crossDensity m v *ℝ (f v -ℝ c))) ≤ℝ x)
        (IExt _ _ (λ v → absMul (crossDensity m v) (f v -ℝ c)))
        (IAbsBound (λ v → crossDensity m v *ℝ (f v -ℝ c))))

  -- Local marginal BEFORE absolute value. A global TV bound would
  -- charge remote changes even if the selected local word cannot see
  -- them. A support ordering is an existing finite Haar permutation;
  -- the arity equality only transports vector lengths.
  prefixDisintegration :
    ∀ {k e} (h : Vec Link (k + e) → ℝ) →
    I h ≡ I (λ (front : Vec Link k) →
      I (λ (outside : Vec Link e) → h (Original.appendVec front outside)))
  prefixDisintegration {k = zero} h = refl
  prefixDisintegration {k = suc k} {e} h =
    Haar.integrateCongruent oneLink _ _
      (λ first → prefixDisintegration {k = k} {e = e}
        (λ rest → h (first V.∷ rest)))

  originalOfSorted :
    ∀ {m k e} → k + e ≡ Actual.pairCount m →
    Haar.LinkPermutation (k + e) → Vec Link k → Vec Link e → CoarseVec m
  originalOfSorted eq order front outside =
    subst (Vec Link) eq
      (Haar.permuteLinks (Cong.inverseProgram order)
        (Original.appendVec front outside))

  localCrossDensity :
    ∀ {m k e} → (eq : k + e ≡ Actual.pairCount m) →
    Haar.LinkPermutation (k + e) → Vec Link k → ℝ
  localCrossDensity {m} {k} {e} eq order front =
    I (λ (outside : Vec Link e) →
      crossDensity m (originalOfSorted {m} {k} {e} eq order front outside))

  localIntegral :
    ∀ {m k e} (eq : k + e ≡ Actual.pairCount m)
      (order : Haar.LinkPermutation (k + e))
      (h : CoarseVec m → ℝ) →
    I h ≡ I (λ (front : Vec Link k) →
      I (λ (outside : Vec Link e) →
        h (originalOfSorted {m} {k} {e} eq order front outside)))
  localIntegral {k = k} {e} eq order h =
    trans (sym (castIntegral eq h))
      (trans
        (Cong.actualWeightedReindex oneLink order
          (λ v → h (subst (Vec Link) eq v)))
        (prefixDisintegration {k = k} {e = e}
          (λ v → h (subst (Vec Link) eq
            (Haar.permuteLinks (Cong.inverseProgram order) v)))))

  localCrossMassZero :
    ∀ {m k e} (eq : k + e ≡ Actual.pairCount m)
      (order : Haar.LinkPermutation (k + e)) →
    I (localCrossDensity {m} eq order) ≡ 0ℝ
  localCrossMassZero {m} {k} {e} eq order =
    trans (sym (localIntegral {m} {k} {e} eq order (crossDensity m))) (crossMassZero m)

  -- For an ACTUAL local observable the exact signed marginal is its
  -- entire cross residual. No independence of outside links assumed;
  -- all their interactions remain inside localCrossDensity.
  nativeCrossIsLocalCentered :
    ∀ {m k e} (eq : k + e ≡ Actual.pairCount m)
      (order : Haar.LinkPermutation (k + e))
      (f : CoarseVec m → ℝ) (local : Vec Link k → ℝ) c →
    (∀ front outside →
      f (originalOfSorted {m} {k} {e} eq order front outside) ≡ local front) →
    nativeCross m f ≡ I (λ front →
      localCrossDensity {m} eq order front *ℝ (local front -ℝ c))
  nativeCrossIsLocalCentered {m} {k} {e} eq order f local c support =
    trans (nativeCrossIsCentered m f c)
      (trans
        (localIntegral {m} {k} {e} eq order (λ v → crossDensity m v *ℝ (f v -ℝ c)))
        (IExt _ _
          (λ front →
            trans
              (IExt _ _
                (λ outside →
                  cong (λ x → crossDensity m
                    (originalOfSorted {m} {k} {e} eq order front outside) *ℝ (x -ℝ c))
                    (support front outside)))
              (IRightScale
                (λ outside → crossDensity m
                  (originalOfSorted {m} {k} {e} eq order front outside))
                (local front -ℝ c)))))

  nativeCrossLocalAbsoluteBound :
    ∀ {m k e} (eq : k + e ≡ Actual.pairCount m)
      (order : Haar.LinkPermutation (k + e))
      (f : CoarseVec m → ℝ) (local : Vec Link k → ℝ) c →
    (∀ front outside →
      f (originalOfSorted {m} {k} {e} eq order front outside) ≡ local front) →
    absℝ (nativeCross m f) ≤ℝ
      I (λ front → absℝ (localCrossDensity {m} eq order front)
        *ℝ absℝ (local front -ℝ c))
  nativeCrossLocalAbsoluteBound {m} {k} {e} eq order f local c support =
    subst (λ x → x ≤ℝ I (λ front →
      absℝ (localCrossDensity {m} eq order front)
        *ℝ absℝ (local front -ℝ c)))
      (sym (cong absℝ
        (nativeCrossIsLocalCentered {m} {k} {e} eq order f local c support)))
      (subst
        (λ x → absℝ (I (λ front →
          localCrossDensity {m} eq order front *ℝ (local front -ℝ c))) ≤ℝ x)
        (IExt _ _ (λ front → absMul
          (localCrossDensity {m} eq order front) (local front -ℝ c)))
        (IAbsBound (λ front →
          localCrossDensity {m} eq order front *ℝ (local front -ℝ c))))
