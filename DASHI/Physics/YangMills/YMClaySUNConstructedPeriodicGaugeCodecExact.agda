module DASHI.Physics.YangMills.YMClaySUNConstructedPeriodicGaugeCodecExact where

------------------------------------------------------------------------
-- R443/R445 P0: ACTUAL VARIABLE-PERIODIC SU(N) BOND-VECTOR GAUGE CODEC.
--
-- This constructs the previously UNINHABITED
-- OriginalPeriodicGaugeVectorNaturality from the original duplicate-free
-- positive-bond enumeration, not from another stipulated gauge equality.
-- Original (suc n)^4 four-torus bonds, original signed Wilson paths, and
-- source-site/target-site factors are used without a second lattice.
--
-- The group associativity step is essential: the Balaban native bond
-- transform is (gamma(x)*U)*gamma(y)^(-1), while the existing one-link
-- Haar theorem uses gamma(x)*(U*gamma(y)^(-1)).
--
-- No compact Haar producer, scalar model, cutoff-uniform decay, selected
-- R124 source, OS reconstruction or Clay gap is supplied by this codec.
-- Original Wilson, Balaban, Haar and in-repo owners retain authorship.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
import Agda.Builtin.List as List
import Data.Vec.Base as Vec
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ; 0ℝ; _<ℝ_)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieLatticeGauge as Gauge
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Variable
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicBondPointwiseExact as Pointwise
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayNativeFiniteGaugeVectorNaturalitySafeExact as FiniteSafe
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Product
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as Ordered
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicProductHaarExact as VariableHaar
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGaugeHaarExact as GaugeHaar
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical

module GroupCodec
    {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (exponential : Exp.StrictPositiveRealExponential)
    (n : Nat) (beta : ℝ)
    (oneLink : Product.OneLinkProductHaar Carrier)
    (bilateral : Bilateral.OneLinkGroupBilateralHaar groupHere oneLink)
    (divide : ℝ → ℝ → ℝ)
  where

  Link : Set
  Link = Carrier

  Gamma : Set
  Gamma = Variable.GroupPeriodicGauge groupHere n

  positiveBondCount : Nat
  positiveBondCount = Codec.originalPositiveBondCount (suc n)

  nativeDecode :
    Vec.Vec Link positiveBondCount → Variable.GroupPeriodicLinks groupHere n
  nativeDecode = Codec.decodeOriginalBonds (suc n)

  nativeEncode :
    Variable.GroupPeriodicLinks groupHere n → Vec.Vec Link positiveBondCount
  nativeEncode = Codec.encodeOriginalBonds (suc n)

  -- These are the exact original gauge factors for each positive bond.
  leftField : Gamma → Torus.BondField (suc n) Link
  leftField gamma (Torus.pair site axis) = gamma site

  rightField : Gamma → Torus.BondField (suc n) Link
  rightField gamma (Torus.pair site axis) =
    Core.inverse groupHere (gamma (Bond.positiveStep site axis))

  leftFactors : Gamma → Vec.Vec Link positiveBondCount
  leftFactors gamma = nativeEncode (leftField gamma)

  rightFactors : Gamma → Vec.Vec Link positiveBondCount
  rightFactors gamma = nativeEncode (rightField gamma)

  -- Reuse the prior product-Haar gauge action, vector by vector, at the
  -- canonical *unmodified* original bond enumeration.
  gaugeVectorOfList :
    ∀ {A : Set} (labels : List.List A)
      (left right bonds : A → Link) →
    Bilateral.GroupBilateral.gaugeBondVector groupHere oneLink bilateral
      (Codec.listValues labels left)
      (Codec.listValues labels right)
      (Codec.listValues labels bonds)
    ≡
    Codec.listValues labels
      (λ label →
        Bilateral.GroupBilateral.gaugeOneLink groupHere oneLink bilateral
          (left label) (right label) (bonds label))
  gaugeVectorOfList List.[] left right bonds = refl
  gaugeVectorOfList (List._∷_ label labels) left right bonds =
    cong
      (Vec._∷_
        (Bilateral.GroupBilateral.gaugeOneLink groupHere oneLink bilateral
          (left label) (right label) (bonds label)))
      (gaugeVectorOfList labels left right bonds)

  -- The decoder is a genuine two-sided finite codec. We need its
  -- vector roundtrip to replace an arbitrary vector by encode(decode v).
  actualGaugeVectorEncoded :
    (gamma : Gamma) (vector : Vec.Vec Link positiveBondCount) →
    Bilateral.GroupBilateral.gaugeBondVector groupHere oneLink bilateral
      (leftFactors gamma) (rightFactors gamma) vector
    ≡ nativeEncode
        (λ bond →
          Bilateral.GroupBilateral.gaugeOneLink groupHere oneLink bilateral
            (leftField gamma bond) (rightField gamma bond)
            (nativeDecode vector bond))
  actualGaugeVectorEncoded gamma vector =
    trans
      (cong
        (λ selected →
          Bilateral.GroupBilateral.gaugeBondVector groupHere oneLink bilateral
            (leftFactors gamma) (rightFactors gamma) selected)
        (sym (Codec.originalBondsEncodeDecodeExactly (suc n) vector)))
      (gaugeVectorOfList
        (Torus.elements (Codec.originalPositiveBondFinite (suc n)))
        (leftField gamma) (rightField gamma) (nativeDecode vector))

  actualGaugeVectorDecodedAt :
    (gamma : Gamma) (vector : Vec.Vec Link positiveBondCount)
    (bond : Torus.PositiveBond (suc n)) →
    nativeDecode
      (Bilateral.GroupBilateral.gaugeBondVector groupHere oneLink bilateral
        (leftFactors gamma) (rightFactors gamma) vector)
      bond
    ≡
    Bilateral.GroupBilateral.gaugeOneLink groupHere oneLink bilateral
      (leftField gamma bond) (rightField gamma bond)
      (nativeDecode vector bond)
  actualGaugeVectorDecodedAt gamma vector bond =
    trans
      (cong (λ selected → nativeDecode selected bond)
        (actualGaugeVectorEncoded gamma vector))
      (Codec.originalBondsDecodeEncodeAt (suc n)
        (λ label →
          Bilateral.GroupBilateral.gaugeOneLink groupHere oneLink bilateral
            (leftField gamma label) (rightField gamma label)
            (nativeDecode vector label))
        bond)

  -- The truly finite proof lives in the --safe owner. This adapter only
  -- identifies the original periodic SU(N) target with its gauge action,
  -- and the independent bilateral-Haar Vec action with that finite action.
  originalTarget :
    Torus.PositiveBond (suc n) →
    Torus.periodicTorus4Definition (suc n)
  originalTarget (Torus.pair site axis) = Bond.positiveStep site axis

  safeVectorMatchesBilateral :
    ∀ {count} (left right values : Vec.Vec Link count) →
    FiniteSafe.vectorGauge
      (suc n) groupHere originalTarget
      left right values
    ≡
    Bilateral.GroupBilateral.gaugeBondVector groupHere oneLink bilateral
      left right values
  safeVectorMatchesBilateral Vec.[] Vec.[] Vec.[] = refl
  safeVectorMatchesBilateral
      (left Vec.∷ lefts) (right Vec.∷ rights)
      (value Vec.∷ values) =
    cong
      (Vec._∷_
        (Bilateral.GroupBilateral.gaugeOneLink groupHere oneLink bilateral
          left right value))
      (safeVectorMatchesBilateral lefts rights values)

  safeNativeGaugeDecodeAt :
    ∀ gamma vector bond →
    Variable.periodicGroupGaugeTransform groupHere n
      (nativeDecode vector) gamma bond
    ≡
    nativeDecode
      (Bilateral.GroupBilateral.gaugeBondVector groupHere oneLink bilateral
        (leftFactors gamma) (rightFactors gamma) vector)
      bond
  safeNativeGaugeDecodeAt gamma vector bond =
    trans
      (FiniteSafe.originalGaugeDecodedAt
        (suc n) groupHere originalTarget
        gamma vector bond)
      (cong
        (λ transformed → nativeDecode transformed bond)
        (safeVectorMatchesBilateral
          (leftFactors gamma) (rightFactors gamma) vector))

  -- PAY the original dependent physical naturality record, pointwise.
  -- No arbitrary lattice-level gauge/Haar transformation is assumed.
  constructedOriginalPeriodicGaugeNaturality :
    GaugeHaar.GroupGaugeHaar.OriginalPeriodicGaugeVectorNaturality
      groupHere value classValue exponential n beta oneLink bilateral
      nativeDecode divide
  constructedOriginalPeriodicGaugeNaturality = record
    { leftFactors =
        leftFactors
    ; rightFactors =
        rightFactors
    ; gaugeDecodeAt =
        safeNativeGaugeDecodeAt
    }

  actualPeriodicProductMeasure :
    Physical.PhysicalFiniteYMMeasure
      (Variable.GroupPeriodicLinks groupHere n) ℝ
  actualPeriodicProductMeasure =
    VariableHaar.GroupProduct.periodicProductFiniteMeasure
      groupHere value classValue exponential n beta oneLink nativeDecode divide

  -- The exact previous one-link -> all-link positivity compiler,
  -- now with the ORIGINAL decoder constructed rather than assumed.
  actualPeriodicPartitionPositive :
    Ordered.OneLinkStrictlyPositiveIntegration oneLink →
    0ℝ <ℝ Physical.partitionFunction actualPeriodicProductMeasure
  actualPeriodicPartitionPositive strict =
    VariableHaar.GroupProduct.periodicProductPartitionStrictPositive
      groupHere value classValue exponential n beta oneLink nativeDecode divide strict

  -- The one-link Haar left/right invariance now yields local gauge
  -- invariance on the same native physical source for every cutoff n.
  actualPeriodicGaugeHaar :
    (observable : Variable.GroupPeriodicLinks groupHere n → ℝ) →
    GaugeHaar.GroupGaugeHaar.PeriodicPointwiseObservable
      groupHere value classValue exponential n beta oneLink bilateral
      nativeDecode divide observable →
    (gamma : Gamma) →
    Physical.haarIntegral actualPeriodicProductMeasure
      (λ links →
        observable (Variable.periodicGroupGaugeTransform
          groupHere n links gamma))
    ≡ Physical.haarIntegral actualPeriodicProductMeasure observable
  actualPeriodicGaugeHaar observable pointwise gamma =
    GaugeHaar.GroupGaugeHaar.periodicProductGaugeHaarInvariant
      groupHere value classValue exponential n beta oneLink bilateral
      nativeDecode divide
      constructedOriginalPeriodicGaugeNaturality
      observable pointwise gamma

  actualPeriodicGaugeNormalized :
    (observable : Variable.GroupPeriodicLinks groupHere n → ℝ) →
    GaugeHaar.GroupGaugeHaar.PeriodicPointwiseObservable
      groupHere value classValue exponential n beta oneLink bilateral
      nativeDecode divide observable →
    (gamma : Gamma) →
    Physical.normalizedExpectation actualPeriodicProductMeasure
      (λ links →
        observable (Variable.periodicGroupGaugeTransform
          groupHere n links gamma))
    ≡ Physical.normalizedExpectation actualPeriodicProductMeasure observable
  actualPeriodicGaugeNormalized observable pointwise gamma =
    GaugeHaar.GroupGaugeHaar.periodicGaugeNormalizedExpectationInvariant
      groupHere value classValue exponential n beta oneLink bilateral
      nativeDecode divide
      constructedOriginalPeriodicGaugeNaturality
      observable pointwise gamma

  -- Literal source observable, not an independently supplied test: the
  -- original variable-size six-positive-plane Wilson deficit itself.
  actualSixDeficitPointwise :
    GaugeHaar.GroupGaugeHaar.PeriodicPointwiseObservable
      groupHere value classValue exponential n beta oneLink bilateral
      nativeDecode divide
      (Variable.periodicGroupSixDeficit groupHere value classValue n)
  actualSixDeficitPointwise = record
    { congruentAt =
        Pointwise.groupVariableSixWilsonDeficitPointwise groupHere value classValue n
    }

  actualSixDeficitGaugeNormalized :
    (gamma : Gamma) →
    Physical.normalizedExpectation actualPeriodicProductMeasure
      (λ links →
        Variable.periodicGroupSixDeficit groupHere value classValue n
          (Variable.periodicGroupGaugeTransform
            groupHere n links gamma))
    ≡ Physical.normalizedExpectation actualPeriodicProductMeasure
        (Variable.periodicGroupSixDeficit groupHere value classValue n)
  actualSixDeficitGaugeNormalized =
    actualPeriodicGaugeNormalized
      (Variable.periodicGroupSixDeficit groupHere value classValue n)
      actualSixDeficitPointwise


-- The old matrix source is definitionally the specialization of this codec.
module _
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (n : Nat) (beta : ℝ)
    (oneLink : Product.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    (divide : ℝ → ℝ → ℝ)
  where

  open GroupCodec (SUN.sunMatrixGroup theory)
    (Trace.matrixWilsonValue traceData) (Trace.sunTraceClass traceData)
    exponential n beta oneLink (Bilateral.sunAsGroupBilateral theory oneLink bilateral)
    divide public
