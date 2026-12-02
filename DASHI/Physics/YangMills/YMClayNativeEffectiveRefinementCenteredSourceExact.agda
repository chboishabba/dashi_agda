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
    I (localCrossDensity {m} {k} {e} eq order) ≡ 0ℝ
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
      localCrossDensity {m} {k} {e} eq order front *ℝ (local front -ℝ c))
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
      I (λ front → absℝ (localCrossDensity {m} {k} {e} eq order front)
        *ℝ absℝ (local front -ℝ c))
  nativeCrossLocalAbsoluteBound {m} {k} {e} eq order f local c support =
    subst (λ x → x ≤ℝ I (λ front →
      absℝ (localCrossDensity {m} {k} {e} eq order front)
        *ℝ absℝ (local front -ℝ c)))
      (sym (cong absℝ
        (nativeCrossIsLocalCentered {m} {k} {e} eq order f local c support)))
      (subst
        (λ x → absℝ (I (λ front →
          localCrossDensity {m} {k} {e} eq order front *ℝ (local front -ℝ c))) ≤ℝ x)
        (IExt _ _ (λ front → absMul
          (localCrossDensity {m} {k} {e} eq order front) (local front -ℝ c)))
        (IAbsBound (λ front →
          localCrossDensity {m} {k} {e} eq order front *ℝ (local front -ℝ c))))

  -- Reuse one-link-across-product Fubini to exchange two full support
  -- vectors. No independence of the Gibbs marginal is inferred.
  vectorFubini :
    ∀ {k l} (h : Vec Link k → Vec Link l → ℝ) →
    I (λ x → I (h x)) ≡ I (λ y → I (λ x → h x y))
  vectorFubini {k = zero} h = refl
  vectorFubini {k = suc k} {l} h =
    trans
      (Haar.integrateCongruent oneLink _ _
        (λ first → vectorFubini {k = k} {l = l}
          (λ tail y → h (first V.∷ tail) y)))
      (Fibre.oneLinkAcrossProductFubini theory oneLink bilateral
        (λ first y → I (λ tail → h (first V.∷ tail) y)))

  -- B: actual joint support marginal of the original Wilson density,
  -- with the entire interacting exterior integrated. The partition
  -- is Zb m, not a product of two independent partition functions.
  module Joint
      (m k l e : Nat)
      (eq : k + (l + e) ≡ Actual.pairCount m)
      (order : Haar.LinkPermutation (k + (l + e)))
      where

    X = Vec Link k
    Y = Vec Link l

    original : X → Y → Vec Link e → CoarseVec m
    original x y outside =
      originalOfSorted {m} {k} {l + e} eq order x
        (Original.appendVec y outside)

    joint : X → Y → ℝ
    joint x y = I (λ outside → bare m (original x y outside))

    leftMarginal : X → ℝ
    leftMarginal x = I (joint x)

    rightMarginal : Y → ℝ
    rightMarginal y = I (λ x → joint x y)

    J : (X → Y → ℝ) → ℝ
    J h = I (λ x → I (h x))

    JExt : ∀ f g → (∀ x y → f x y ≡ g x y) → J f ≡ J g
    JExt f g same = IExt _ _ (λ x → IExt _ _ (same x))

    JSub : ∀ f g →
      J (λ x y → f x y -ℝ g x y) ≡ J f -ℝ J g
    JSub f g =
      trans (IExt _ _ (λ x → ISub (f x) (g x)))
        (ISub (λ x → I (f x)) (λ x → I (g x)))

    JScale : ∀ c f → J (λ x y → c *ℝ f x y) ≡ c *ℝ J f
    JScale c f =
      trans (IExt _ _ (λ x → Ordered.productIntegralScale oneLink ordered c (f x)))
        (Ordered.productIntegralScale oneLink ordered c (λ x → I (f x)))

    JAbsolute : ∀ f → absℝ (J f) ≤ℝ J (λ x y → absℝ (f x y))
    JAbsolute f =
      ≤ℝ-trans (IAbsBound (λ x → I (f x)))
        (IMono _ _ (λ x → IAbsBound (f x)))

    JProduct : ∀ (f : X → ℝ) (g : Y → ℝ) →
      J (λ x y → f x *ℝ g y) ≡ I f *ℝ I g
    JProduct f g =
      trans (IExt _ _ (λ x → Ordered.productIntegralScale oneLink ordered (f x) g))
        (IRightScale f (I g))

    -- Complete native integral on the two selected supports.
    jointMarkedIntegral :
      (f : CoarseVec m → ℝ) (h : X → Y → ℝ) →
      (∀ x y outside → f (original x y outside) ≡ h x y) →
      I (λ v → bare m v *ℝ f v) ≡ J (λ x y → joint x y *ℝ h x y)
    jointMarkedIntegral f h support =
      trans
        (localIntegral {m} {k} {l + e} eq order (λ v → bare m v *ℝ f v))
        (IExt _ _ (λ x →
          trans
            (prefixDisintegration {k = l} {e = e}
              (λ tail →
                bare m (originalOfSorted {m} {k} {l + e} eq order x tail)
                  *ℝ f (originalOfSorted {m} {k} {l + e} eq order x tail)))
            (IExt _ _ (λ y →
              trans
                (IExt _ _ (λ outside →
                  cong (λ z → bare m (original x y outside) *ℝ z)
                    (support x y outside)))
                (IRightScale (λ outside → bare m (original x y outside)) (h x y))))))

    jointPartition : Zb m ≡ J joint
    jointPartition =
      trans (sym (IExt _ _ (λ v → mulOneʳ (bare m v))))
        (trans (jointMarkedIntegral (λ _ → 1ℝ) (λ _ _ → 1ℝ) (λ _ _ _ → refl))
          (JExt _ _ (λ x y → mulOneʳ (joint x y))))

    leftPartition : I leftMarginal ≡ Zb m
    leftPartition = sym jointPartition

    rightPartition : I rightMarginal ≡ Zb m
    rightPartition = trans (sym (vectorFubini joint)) (sym jointPartition)

    connected : X → Y → ℝ
    connected x y = Zb m *ℝ joint x y -ℝ leftMarginal x *ℝ rightMarginal y

    -- Both marginal directions vanish EXACTLY. Thus arbitrary constant
    -- shifts of the two marks cannot create a connected contribution.
    connectedLeftZero : ∀ x → I (connected x) ≡ 0ℝ
    connectedLeftZero x =
      trans (ISub _ _)
        (trans
          (cong₂ _-ℝ_
            (Ordered.productIntegralScale oneLink ordered (Zb m) (joint x))
            (trans
              (Ordered.productIntegralScale oneLink ordered (leftMarginal x) rightMarginal)
              (cong (λ z → leftMarginal x *ℝ z) rightPartition)))
          (trans (cong (λ z → z -ℝ leftMarginal x *ℝ Zb m)
            (*-comm (Zb m) (leftMarginal x)))
            (subSelf (leftMarginal x *ℝ Zb m))))

    connectedRightZero : ∀ y → I (λ x → connected x y) ≡ 0ℝ
    connectedRightZero y =
      trans (ISub _ _)
        (trans
          (cong₂ _-ℝ_
            (Ordered.productIntegralScale oneLink ordered (Zb m) (λ x → joint x y))
            (trans (IRightScale leftMarginal (rightMarginal y))
              (cong (λ z → z *ℝ rightMarginal y) leftPartition)))
          (subSelf (Zb m *ℝ rightMarginal y)))

    leftMark : (X → ℝ) → ℝ
    leftMark f = I (λ x → leftMarginal x *ℝ f x)

    rightMark : (Y → ℝ) → ℝ
    rightMark g = I (λ y → rightMarginal y *ℝ g y)

    mixedMark : (X → ℝ) → (Y → ℝ) → ℝ
    mixedMark f g = J (λ x y → joint x y *ℝ (f x *ℝ g y))

    leftMarkExact : ∀ f → J (λ x y → joint x y *ℝ f x) ≡ leftMark f
    leftMarkExact f = IExt _ _ (λ x → IRightScale (joint x) (f x))

    rightMarkExact : ∀ g → J (λ x y → joint x y *ℝ g y) ≡ rightMark g
    rightMarkExact g =
      trans (vectorFubini (λ x y → joint x y *ℝ g y))
        (IExt _ _ (λ y → IRightScale (λ x → joint x y) (g y)))

    interleaveScalars : ∀ a b c d →
      (a *ℝ b) *ℝ (c *ℝ d) ≡ (a *ℝ c) *ℝ (b *ℝ d)
    interleaveScalars a b c d =
      trans (*-assoc a b (c *ℝ d))
        (trans (cong (λ z → a *ℝ z) (sym (*-assoc b c d)))
          (trans (cong (λ z → a *ℝ (z *ℝ d)) (*-comm b c))
            (trans (cong (λ z → a *ℝ z) (*-assoc c b d))
              (sym (*-assoc a c (b *ℝ d))))))

    connectedNumerator : ∀ f g →
      J (λ x y → connected x y *ℝ (f x *ℝ g y))
      ≡ Zb m *ℝ mixedMark f g -ℝ leftMark f *ℝ rightMark g
    connectedNumerator f g =
      trans
        (JExt _ _ (λ x y →
          trans (subMulDistributes
            (Zb m *ℝ joint x y) (leftMarginal x *ℝ rightMarginal y)
            (f x *ℝ g y))
            (cong₂ _-ℝ_
              (*-assoc (Zb m) (joint x y) (f x *ℝ g y))
              (interleaveScalars (leftMarginal x) (rightMarginal y) (f x) (g y)))))
        (trans (JSub _ _)
          (cong₂ _-ℝ_
            (JScale (Zb m) (λ x y → joint x y *ℝ (f x *ℝ g y)))
            (JProduct (λ x → leftMarginal x *ℝ f x)
              (λ y → rightMarginal y *ℝ g y))))

    -- Literal covariance numerator of three ORIGINAL normalized
    -- moments, prior to cancelling Z^2. Support equations are the
    -- physical readout conditions, not arbitrary new marginal laws.
    nativeCovarianceCross :
      (f g : CoarseVec m → ℝ) → ℝ
    nativeCovarianceCross f g =
      Zb m *ℝ I (λ v → bare m v *ℝ (f v *ℝ g v))
        -ℝ I (λ v → bare m v *ℝ f v) *ℝ I (λ v → bare m v *ℝ g v)

    nativeCovarianceCrossIsConnected :
      ∀ f g (F : X → ℝ) (G : Y → ℝ) →
      (∀ x y outside → f (original x y outside) ≡ F x) →
      (∀ x y outside → g (original x y outside) ≡ G y) →
      nativeCovarianceCross f g
        ≡ J (λ x y → connected x y *ℝ (F x *ℝ G y))
    nativeCovarianceCrossIsConnected f g F G fs gs =
      trans
        (cong₂ _-ℝ_
          (cong (Zb m *ℝ_)
            (jointMarkedIntegral (λ v → f v *ℝ g v)
              (λ x y → F x *ℝ G y)
              (λ x y outside → cong₂ _*ℝ_ (fs x y outside) (gs x y outside))))
          (cong₂ _*ℝ_
            (trans (jointMarkedIntegral f (λ x _ → F x) fs) (leftMarkExact F))
            (trans (jointMarkedIntegral g (λ _ y → G y) gs) (rightMarkExact G))))
        (sym (connectedNumerator F G))

    nativeCovarianceCrossBound :
      ∀ f g (F : X → ℝ) (G : Y → ℝ) →
      (∀ x y outside → f (original x y outside) ≡ F x) →
      (∀ x y outside → g (original x y outside) ≡ G y) →
      absℝ (nativeCovarianceCross f g) ≤ℝ
        J (λ x y → absℝ (connected x y) *ℝ (absℝ (F x) *ℝ absℝ (G y)))
    nativeCovarianceCrossBound f g F G fs gs =
      subst
        (λ z → z ≤ℝ J (λ x y → absℝ (connected x y) *ℝ
          (absℝ (F x) *ℝ absℝ (G y))))
        (sym (cong absℝ (nativeCovarianceCrossIsConnected f g F G fs gs)))
        (subst
          (λ z → absℝ (J (λ x y → connected x y *ℝ (F x *ℝ G y))) ≤ℝ z)
          (JExt _ _ (λ x y →
            trans (absMul (connected x y) (F x *ℝ G y))
              (cong (absℝ (connected x y) *ℝ_) (absMul (F x) (G y)))))
          (JAbsolute (λ x y → connected x y *ℝ (F x *ℝ G y))))

    -- B P0: the actual two-sided signed connected marginal annihilates
    -- independently shifted local marks.  Prove this on the original
    -- joint Wilson density, without a second observable law or a
    -- mixing/localization assumption.  The actual physical distance
    -- estimate is NOT supplied by this algebraic cancellation.

    integralZero : ∀ {n} →
      I {n = n} (λ _ → 0ℝ) ≡ 0ℝ
    integralZero = Ordered.productIntegralZero oneLink ordered

    jointZero : J (λ _ _ → 0ℝ) ≡ 0ℝ
    jointZero =
      trans
        (IExt _ _ (λ x → integralZero))
        integralZero

    leftConnectedWeightedZero : ∀ (f : X → ℝ) →
      J (λ x y → connected x y *ℝ f x) ≡ 0ℝ
    leftConnectedWeightedZero f =
      trans
        (IExt _ _
          (λ x →
            trans (IRightScale (connected x) (f x))
              (trans
                (cong (λ z → z *ℝ f x) (connectedLeftZero x))
                (mulZeroˡ (f x)))))
        integralZero

    rightConnectedWeightedZero : ∀ (g : Y → ℝ) →
      J (λ x y → connected x y *ℝ g y) ≡ 0ℝ
    rightConnectedWeightedZero g =
      trans
        (vectorFubini (λ x y → connected x y *ℝ g y))
        (trans
          (IExt _ _
            (λ y →
              trans (IRightScale (λ x → connected x y) (g y))
                (trans
                  (cong (λ z → z *ℝ g y) (connectedRightZero y))
                  (mulZeroˡ (g y)))))
          integralZero)

    subZeroLocal : ∀ a → a -ℝ 0ℝ ≡ a
    subZeroLocal a =
      trans
        (sym (+-identityʳ (a -ℝ 0ℝ)))
        (subAddCancel a 0ℝ)

    -- Constant in X may be moved outside the Y-centered connected
    -- integral.  This uses the actual right marginal annihilation.
    leftCenterConnected :
      ∀ (f : X → ℝ) (g : Y → ℝ) c →
      J (λ x y →
        connected x y *ℝ ((f x -ℝ c) *ℝ g y))
      ≡
      J (λ x y → connected x y *ℝ (f x *ℝ g y))
    leftCenterConnected f g c =
      let base = λ x y → connected x y *ℝ (f x *ℝ g y)
          shift = λ x y → connected x y *ℝ (c *ℝ g y)
          swapFactor = λ x y →
            trans (*-assoc (connected x y) c (g y))
              (trans
                (cong (λ z → z *ℝ g y)
                  (*-comm (connected x y) c))
                (sym (*-assoc c (connected x y) (g y))))
          shiftIsZero =
            trans
              (JExt shift
                (λ x y → c *ℝ (connected x y *ℝ g y))
                swapFactor)
              (trans
                (JScale c (λ x y → connected x y *ℝ g y))
                (trans
                  (cong (λ z → c *ℝ z)
                    (rightConnectedWeightedZero g))
                  (mulZeroʳ c)))
      in trans
        (JExt _ _
          (λ x y →
            trans
              (cong (connected x y *ℝ_)
                (subMulDistributes (f x) c (g y)))
              (mulSubDistributes
                (connected x y) (f x *ℝ g y) (c *ℝ g y))))
        (trans
          (JSub base shift)
          (trans
            (cong (λ z → J base -ℝ z) shiftIsZero)
            (subZeroLocal (J base))))

    -- Constant in Y is paid by the other actual marginal.  Combining
    -- the two identities permits separate optimal centering of F and
    -- G, without assigning remote nonconnecting sectors a cost.
    rightCenterConnected :
      ∀ (f : X → ℝ) (g : Y → ℝ) d →
      J (λ x y →
        connected x y *ℝ (f x *ℝ (g y -ℝ d)))
      ≡
      J (λ x y → connected x y *ℝ (f x *ℝ g y))
    rightCenterConnected f g d =
      let base = λ x y → connected x y *ℝ (f x *ℝ g y)
          shift = λ x y → connected x y *ℝ (f x *ℝ d)
          swapFactor = λ x y →
            trans (*-assoc (connected x y) (f x) d)
              (trans
                (*-comm (connected x y *ℝ f x) d)
                refl)
          shiftIsZero =
            trans
              (JExt shift
                (λ x y → d *ℝ (connected x y *ℝ f x))
                swapFactor)
              (trans
                (JScale d (λ x y → connected x y *ℝ f x))
                (trans
                  (cong (λ z → d *ℝ z)
                    (leftConnectedWeightedZero f))
                  (mulZeroʳ d)))
      in trans
        (JExt _ _
          (λ x y →
            trans
              (cong (connected x y *ℝ_)
                (mulSubDistributes (f x) (g y) d))
              (mulSubDistributes
                (connected x y) (f x *ℝ g y) (f x *ℝ d))))
        (trans
          (JSub base shift)
          (trans
            (cong (λ z → J base -ℝ z) shiftIsZero)
            (subZeroLocal (J base))))

    connectedTwoSideCentered :
      ∀ (f : X → ℝ) (g : Y → ℝ) c d →
      J (λ x y →
        connected x y *ℝ
          ((f x -ℝ c) *ℝ (g y -ℝ d)))
      ≡
      J (λ x y → connected x y *ℝ (f x *ℝ g y))
    connectedTwoSideCentered f g c d =
      trans
        (leftCenterConnected f (λ y → g y -ℝ d) c)
        (rightCenterConnected f g d)

    -- The existing original Wilson covariance identity now pays a
    -- strictly sharper TWO-SIDED local estimate.  Uniform physical
    -- distance decay of the remaining weighted integral is still an
    -- open quantitative source theorem.
    nativeCovarianceCenteredBound :
      ∀ f g (F : X → ℝ) (G : Y → ℝ) c d →
      (∀ x y outside → f (original x y outside) ≡ F x) →
      (∀ x y outside → g (original x y outside) ≡ G y) →
      absℝ (nativeCovarianceCross f g) ≤ℝ
        J (λ x y →
          absℝ (connected x y) *ℝ
            (absℝ (F x -ℝ c) *ℝ absℝ (G y -ℝ d)))
    nativeCovarianceCenteredBound f g F G c d fs gs =
      subst
        (λ z → z ≤ℝ
          J (λ x y → absℝ (connected x y) *ℝ
            (absℝ (F x -ℝ c) *ℝ absℝ (G y -ℝ d))))
        (sym (cong absℝ
          (trans (nativeCovarianceCrossIsConnected f g F G fs gs)
            (sym (connectedTwoSideCentered F G c d)))))
        (subst
          (λ z →
            absℝ
              (J (λ x y →
                connected x y *ℝ
                  ((F x -ℝ c) *ℝ (G y -ℝ d)))) ≤ℝ z)
          (JExt _ _
            (λ x y →
              trans
                (absMul
                  (connected x y)
                  ((F x -ℝ c) *ℝ (G y -ℝ d)))
                (cong
                  (absℝ (connected x y) *ℝ_)
                  (absMul (F x -ℝ c) (G y -ℝ d)))))
          (JAbsolute
            (λ x y →
              connected x y *ℝ
                ((F x -ℝ c) *ℝ (G y -ℝ d)))))
