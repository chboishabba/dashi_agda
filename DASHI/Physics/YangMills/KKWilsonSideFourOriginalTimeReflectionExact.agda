module DASHI.Physics.YangMills.KKWilsonSideFourOriginalTimeReflectionExact where

-- Actual R445 side-four temporal mirror on every KK layer. The compact
-- fifth coordinate is not reflected. Temporal links reverse orientation;
-- all spatial and fifth links pull back at the actual reflected site.
-- This is a finite source geometry, not a claim of physical OS positivity.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ; _/ℝ_)
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as T
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.YMClayR445SelectedTimeReflectionForwardExact as R
import DASHI.Physics.YangMills.YMClaySUNMatrixNativeInversePlaquetteRealTraceExact as InvTrace
import DASHI.Physics.YangMills.KKWilsonSharedPeriodicFibreExact as KK
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar

module _
  {Matrix Complex : Set} {N : Nat}
  (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
  (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
  (exponential : Exp.StrictPositiveRealExponential)
  (k : Nat) where

  module K = KK theory traceData exponential 3 k

  open K using (Link; Site; Layer; Horizontal; Vertical; Links; mul; inv; group)
  open K.Links using (horizontal; vertical)

  time : T.Axis4
  time = T.zeroᵢ

  mirrorSite : Site → Site
  mirrorSite = R.reflectFineSite

  reversedOrigin : Site → Site
  reversedOrigin x = Bond.negativeStep (mirrorSite x) time

  -- The original R445 field formula, including the negative temporal
  -- origin and actual SU(N) inverse; no new time map.
  mirrorHorizontal : Horizontal → Horizontal
  mirrorHorizontal U (T.pair x T.zeroᵢ) =
    inv (U (T.pair (reversedOrigin x) time))
  mirrorHorizontal U (T.pair x (T.sucᵢ i)) =
    U (T.pair (mirrorSite x) (T.sucᵢ i))

  mirrorVertical : Vertical → Vertical
  mirrorVertical V y x = V y (mirrorSite x)

  mirror : Links → Links
  mirror = K.layerwise mirrorHorizontal mirrorVertical

  mirrorRetain : (U : Links) → K.retain (mirror U) ≡ mirrorHorizontal (K.retain U)
  mirrorRetain = K.retainLayerwise mirrorHorizontal mirrorVertical

  mirrorMark : (f : Horizontal → ℝ) (U : Links) →
    K.pull f (mirror U) ≡ K.pull (λ b → f (mirrorHorizontal b)) U
  mirrorMark = K.markLayerwise mirrorHorizontal mirrorVertical

  siteInvolution : (x : Site) → mirrorSite (mirrorSite x) ≡ x
  siteInvolution (T.pair (T.pair t x) (T.pair y z))
    rewrite R.fineReflectionInvolutive t = refl

  reversedOriginInvolution : (x : Site) → reversedOrigin (reversedOrigin x) ≡ x
  reversedOriginInvolution (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) = refl
  reversedOriginInvolution (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) = refl
  reversedOriginInvolution (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) = refl
  reversedOriginInvolution (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) = refl

  temporalEndpoint : (x : Site) →
    mirrorSite (Bond.positiveStep x time) ≡ reversedOrigin x
  temporalEndpoint (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) = refl
  temporalEndpoint (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) = refl
  temporalEndpoint (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) = refl
  temporalEndpoint (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) = refl

  reversedEndpoint : (x : Site) →
    Bond.positiveStep (reversedOrigin x) time ≡ mirrorSite x
  reversedEndpoint (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) = refl
  reversedEndpoint (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) = refl
  reversedEndpoint (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) = refl
  reversedEndpoint (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) = refl

  spatialEndpoint : (x : Site) (i : T.CyclicIndex 3) →
    mirrorSite (Bond.positiveStep x (T.sucᵢ i)) ≡
    Bond.positiveStep (mirrorSite x) (T.sucᵢ i)
  spatialEndpoint (T.pair (T.pair t x) (T.pair y z)) T.zeroᵢ = refl
  spatialEndpoint (T.pair (T.pair t x) (T.pair y z)) (T.sucᵢ T.zeroᵢ) = refl
  spatialEndpoint (T.pair (T.pair t x) (T.pair y z)) (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = refl

  horizontalInvolution : (U : Horizontal) (b : T.PositiveBond 4) →
    mirrorHorizontal (mirrorHorizontal U) b ≡ U b
  horizontalInvolution U (T.pair x T.zeroᵢ) =
    trans (cong (λ z → inv (inv (U (T.pair z time)))) (reversedOriginInvolution x))
      (Bond.inverseInverse group (U (T.pair x time)))
  horizontalInvolution U (T.pair x (T.sucᵢ i)) =
    cong (λ z → U (T.pair z (T.sucᵢ i))) (siteInvolution x)

  verticalInvolution : (V : Vertical) (y : Layer) (x : Site) →
    mirrorVertical (mirrorVertical V) y x ≡ V y x
  verticalInvolution V y x = cong (V y) (siteInvolution x)

  -- Mixed spatial plaquettes are simply reindexed.
  mixedSpatial : (U : Links) (y : Layer) (x : Site) (i : T.CyclicIndex 3) →
    K.mixedPlaquette (mirror U) y x (T.sucᵢ i) ≡
    K.mixedPlaquette U y (mirrorSite x) (T.sucᵢ i)
  mixedSpatial U y x i rewrite spatialEndpoint x i = refl

  -- Temporal plaquette word reversal, keeping its actual base corner.
  -- P=a b (c d)^-1 in the lower/upper-path convention; here the
  -- original four edges are a, b, c, d in oriented order a*b*c^-1*d^-1.
  word : Link → Link → Link → Link → Link
  word a b c d = mul (mul a b) (inv (mul d c))

  reversedWord : Link → Link → Link → Link → Link
  reversedWord a b c d = mul (mul (inv a) d) (inv (mul b (inv c)))

  -- The reflected mixed plaquette uses exactly this word.
  actualTemporalWord : (U : Links) (y : Layer) (x : Site) →
    K.mixedPlaquette (mirror U) y x time ≡
    reversedWord (horizontal U y (T.pair (reversedOrigin x) time))
      (vertical U y (mirrorSite x))
      (horizontal U (K.next y) (T.pair (reversedOrigin x) time))
      (vertical U y (reversedOrigin x))
  actualTemporalWord U y x rewrite temporalEndpoint x = refl

  originalTemporalWord : (U : Links) (y : Layer) (x : Site) →
    K.mixedPlaquette U y (reversedOrigin x) time ≡
    word (horizontal U y (T.pair (reversedOrigin x) time))
      (vertical U y (mirrorSite x))
      (horizontal U (K.next y) (T.pair (reversedOrigin x) time))
      (vertical U y (reversedOrigin x))
  originalTemporalWord U y x rewrite reversedEndpoint x = refl

  -- Reversal modulo conjugation in the original noncommutative group.
  reversal : (a b c d : Link) →
    reversedWord a b c d ≡ mul (mul (inv a) (inv (word a b c d))) a
  reversal a b c d = trans leftNormal (sym rightNormal)
    where
    normal : Link
    normal = mul (inv a) (mul (mul d c) (inv b))

    leftNormal : reversedWord a b c d ≡ normal
    leftNormal =
      trans (cong (mul (mul (inv a) d))
        (trans (Bond.inverseProduct group b (inv c))
          (cong (λ z → mul z (inv b)) (Bond.inverseInverse group c))))
        (trans (Bond.multiplyAssociative group (inv a) d (mul c (inv b)))
          (cong (mul (inv a)) (sym (Bond.multiplyAssociative group d c (inv b)))))

    cancelTail : mul (mul (inv b) (inv a)) a ≡ inv b
    cancelTail =
      trans (Bond.multiplyAssociative group (inv b) (inv a) a)
        (trans (cong (mul (inv b)) (Bond.inverseLeft group a))
          (Bond.identityRight group (inv b)))

    rightNormal : mul (mul (inv a) (inv (word a b c d))) a ≡ normal
    rightNormal =
      trans (cong (λ z → mul (mul (inv a) z) a)
        (trans (Bond.inverseProduct group (mul a b) (inv (mul d c)))
          (cong₂ mul (Bond.inverseInverse group (mul d c))
            (Bond.inverseProduct group a b))))
        (trans (Bond.multiplyAssociative group (inv a) (mul (mul d c) (mul (inv b) (inv a))) a)
          (cong (mul (inv a))
            (trans (Bond.multiplyAssociative group (mul d c) (mul (inv b) (inv a)) a)
              (cong (mul (mul d c)) cancelTail))))

  temporalWordConjugate : (U : Links) (y : Layer) (x : Site) →
    K.mixedPlaquette (mirror U) y x time ≡
    mul (mul (inv (horizontal U y (T.pair (reversedOrigin x) time)))
      (inv (K.mixedPlaquette U y (reversedOrigin x) time)))
      (horizontal U y (T.pair (reversedOrigin x) time))
  temporalWordConjugate U y x =
    trans (actualTemporalWord U y x)
      (trans (reversal _ _ _ _)
        (cong (λ z → mul (mul (inv (horizontal U y (T.pair (reversedOrigin x) time)))
          (inv z)) (horizontal U y (T.pair (reversedOrigin x) time)))
          (sym (originalTemporalWord U y x))))

  temporalTrace : InvTrace.SUNRealTraceInverseOnNative theory traceData →
    (U : Links) (y : Layer) (x : Site) →
    Trace.matrixWilsonValue traceData (K.mixedPlaquette (mirror U) y x time) ≡
    Trace.matrixWilsonValue traceData (K.mixedPlaquette U y (reversedOrigin x) time)
  temporalTrace law U y x =
    trans (cong (Trace.matrixWilsonValue traceData) (temporalWordConjugate U y x))
      (trans
        (cong (Trace.matrixWilsonValue traceData)
          (cong (mul (mul (inv (horizontal U y (T.pair (reversedOrigin x) time)))
            (inv (K.mixedPlaquette U y (reversedOrigin x) time))))
            (sym (Bond.inverseInverse group (horizontal U y (T.pair (reversedOrigin x) time))))))
        (trans (Trace.sunTraceConjugationInvariant traceData
          (inv (horizontal U y (T.pair (reversedOrigin x) time)))
          (inv (K.mixedPlaquette U y (reversedOrigin x) time)))
          (InvTrace.normalizedRealTraceInverse law (K.mixedPlaquette U y (reversedOrigin x) time))))

  -- Normalized real reflected mark on the actual same density, using
  -- the existing finite flat/nested equality and partition equality.
  normalizedReflectedEquality : (source : Haar.OneLinkProductHaar Link)
    (beta eta : ℝ) (f g : Horizontal → ℝ) →
    (Haar.productIntegral source
      (K.markedFlat beta eta (K.retainedReflectedMark mirrorHorizontal f g))
       /ℝ K.actualFlatPartition source beta eta) ≡
    (K.retainedReflectedNumerator source beta eta mirrorHorizontal f g
       /ℝ K.actualEffectivePartition source beta eta)
  normalizedReflectedEquality source beta eta f g = cong₂ _/ℝ_
    (K.retainedReflectedEqualsFine source beta eta mirrorHorizontal f g)
    (K.flatEqualsEffective source beta eta)

  -- Finite site time translation is not automatically OS transfer.
  shiftSite : Site → Site
  shiftSite x = Bond.positiveStep x time

  shiftHorizontal : Horizontal → Horizontal
  shiftHorizontal U (T.pair x i) = U (T.pair (shiftSite x) i)

  shiftVertical : Vertical → Vertical
  shiftVertical V y x = V y (shiftSite x)

  shift : Links → Links
  shift = K.layerwise shiftHorizontal shiftVertical

  shiftRetain : (U : Links) → K.retain (shift U) ≡ shiftHorizontal (K.retain U)
  shiftRetain = K.retainLayerwise shiftHorizontal shiftVertical
