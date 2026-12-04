module DASHI.Physics.YangMills.KKAdmittedSharedPeriodicFibreExact where

-- Actual KK finite source on the admitted Haar owner from YM #1557.
-- All intermediate integrals have explicit admission witnesses.
-- No unrestricted positive integral on all functions.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; _/ℝ_; _≤ℝ_; _<ℝ_;
   *-assoc; *-comm; *-distribʳ-+; mulOneʳ; mulNonnegative;
   strictToNonnegative; divℝ-nonnegative)
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieAnalyticPackage as A
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as P
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.KKWilsonSharedPeriodicFibreExact as KK

module Split {Link : Set} {G : Core.Group Link} (haar : A.NormalizedHaarTheory G) where
  module H = P.AdmittedHaarProduct haar
  append : ∀ {m n} → Vec Link m → Vec Link n → Vec Link (m + n)
  append [] b = b
  append (x ∷ a) b = x ∷ append a b

  -- Evidence for both orders is explicit; equality is derived by
  -- recursion using the existing admitted one-link extensionality.
  nested : ∀ {m n} (g : Vec Link m → Vec Link n → ℝ) →
    (∀ a → H.ProductAdmitted n (g a)) → Vec Link m → ℝ
  nested {n = n} g p a = H.admittedIntegral n (g a) (p a)

  splitIntegral : H.OneExtensional → ∀ m n
    (f : Vec Link (m + n) → ℝ) (g : Vec Link m → Vec Link n → ℝ)
    (pf : H.ProductAdmitted (m + n) f)
    (pg : ∀ a → H.ProductAdmitted n (g a))
    (po : H.ProductAdmitted m (nested g pg)) →
    (∀ a b → f (append a b) ≡ g a b) →
    H.admittedIntegral (m + n) f pf ≡ H.admittedIntegral m (nested g pg) po
  splitIntegral ext zero n f g pf pg po eq =
    H.admittedCongruent ext n f (g []) pf (pg []) (eq [])
  splitIntegral ext (suc m) n f g (fs , fo) pg (os , oo) eq =
    ext _ _ fo oo (λ x →
      splitIntegral ext m n (λ tail → f (x ∷ tail))
        (λ a b → g (x ∷ a) b) (fs x)
        (λ a → pg (x ∷ a)) (os x) (λ a b → eq (x ∷ a) b))

module _
  {Matrix Complex : Set} {N : Nat}
  (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
  (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
  (exponential : Exp.StrictPositiveRealExponential)
  (n k : Nat)
  (haar : A.NormalizedHaarTheory (SUN.sunMatrixGroup theory)) where

  module K = KK theory traceData exponential n k
  module H = P.AdmittedHaarProduct haar
  module S = Split haar
  open K using (Link; Links; Horizontal; Fibre; UpperVec; VerticalVec;
    baseCount; upperCount; verticalCount; assemble; decodeFibre)

  BaseVec = Vec Link baseCount
  Count = baseCount + (upperCount + verticalCount)
  FullVec = Vec Link Count

  fieldAt : BaseVec → UpperVec → VerticalVec → Links
  fieldAt b u v = assemble (Codec.decodeOriginalBonds (suc n) b) (decodeFibre u v)

  -- Reuse literal base/upper/vertical ordering of the existing source.
  unpackAppend : ∀ {m j} (a : Vec Link m) (b : Vec Link j) →
    K.unpack m (S.append a b) ≡ (a , b)
  unpackAppend [] b = refl
  unpackAppend (x ∷ a) b rewrite unpackAppend a b = refl

  flatAppend : ∀ {m j} (f : Vec Link m → Vec Link j → ℝ)
    (a : Vec Link m) (b : Vec Link j) →
    K.flatTerm m f (S.append a b) ≡ f a b
  flatAppend f a b rewrite unpackAppend a b = refl

  FullAdmission : (FullVec → ℝ) → Set
  FullAdmission = H.ProductAdmitted Count

  weight : ℝ → ℝ → FullVec → ℝ
  weight = K.flatDensity

  marked : ℝ → ℝ → (Links → ℝ) → FullVec → ℝ
  marked = K.markedFlat

  partition : (beta eta : ℝ) → FullAdmission (weight beta eta) → ℝ
  partition beta eta = H.admittedIntegral Count (weight beta eta)

  numerator : (beta eta : ℝ) (f : Links → ℝ) → FullAdmission (marked beta eta f) → ℝ
  numerator beta eta f = H.admittedIntegral Count (marked beta eta f)

  expectation : (beta eta : ℝ) → FullAdmission (weight beta eta) →
    (f : Links → ℝ) → FullAdmission (marked beta eta f) → ℝ
  expectation beta eta pw f pf = numerator beta eta f pf /ℝ partition beta eta pw

  weightPositive : (beta eta : ℝ) (v : FullVec) → 0ℝ <ℝ weight beta eta v
  weightPositive beta eta v with K.unpack baseCount v
  ... | b , uv with K.unpack upperCount uv
  ... | u , w = Exp.expPositive exponential _

  partitionPositive : H.OneStrictlyPositive → (beta eta : ℝ)
    (pw : FullAdmission (weight beta eta)) → 0ℝ <ℝ partition beta eta pw
  partitionPositive strict beta eta pw =
    H.admittedStrictlyPositive strict Count _ pw (weightPositive beta eta)

  markedUnitAt : (beta eta : ℝ) (v : FullVec) →
    marked beta eta (λ _ → 1ℝ) v ≡ weight beta eta v
  markedUnitAt beta eta v with K.unpack baseCount v
  ... | b , uv with K.unpack upperCount uv
  ... | u , w = trans (*-comm 1ℝ _) (mulOneʳ _)

  unitNumerator : H.OneExtensional → (beta eta : ℝ)
    (pw : FullAdmission (weight beta eta))
    (pu : FullAdmission (marked beta eta (λ _ → 1ℝ))) →
    numerator beta eta (λ _ → 1ℝ) pu ≡ partition beta eta pw
  unitNumerator ext beta eta pw pu =
    H.admittedCongruent ext Count _ _ pu pw (markedUnitAt beta eta)

  markedNN : (beta eta : ℝ) (f : Links → ℝ) →
    (∀ U → 0ℝ ≤ℝ f U) → (v : FullVec) → 0ℝ ≤ℝ marked beta eta f v
  markedNN beta eta f nn v with K.unpack baseCount v
  ... | b , uv with K.unpack upperCount uv
  ... | u , w = mulNonnegative (nn (fieldAt b u w))
    (strictToNonnegative (Exp.expPositive exponential _))

  expectationPositive : H.OneNonnegative → H.OneStrictlyPositive →
    (beta eta : ℝ) (pw : FullAdmission (weight beta eta))
    (f : Links → ℝ) (pf : FullAdmission (marked beta eta f)) →
    (∀ U → 0ℝ ≤ℝ f U) → 0ℝ ≤ℝ expectation beta eta pw f pf
  expectationPositive nn strict beta eta pw f pf pos =
    divℝ-nonnegative (H.admittedNonnegative nn Count _ pf (markedNN beta eta f pos))
      (partitionPositive strict beta eta pw)

  markAddAt : (beta eta : ℝ) (f g : Links → ℝ) (v : FullVec) →
    marked beta eta (λ U → f U +ℝ g U) v ≡
    marked beta eta f v +ℝ marked beta eta g v
  markAddAt beta eta f g v with K.unpack baseCount v
  ... | b , uv with K.unpack upperCount uv
  ... | u , w = *-distribʳ-+ (f (fieldAt b u w)) (g (fieldAt b u w)) _

  numeratorAdd : H.OneAdd → (beta eta : ℝ) (f g : Links → ℝ)
    (pf : FullAdmission (marked beta eta f))
    (pg : FullAdmission (marked beta eta g))
    (ps : FullAdmission (marked beta eta (λ U → f U +ℝ g U))) →
    numerator beta eta (λ U → f U +ℝ g U) ps ≡
    numerator beta eta f pf +ℝ numerator beta eta g pg
  numeratorAdd add beta eta f g pf pg ps =
    H.admittedAdd add Count _ _ _ pf pg ps (markAddAt beta eta f g)

  markScaleAt : (beta eta a : ℝ) (f : Links → ℝ) (v : FullVec) →
    marked beta eta (λ U → a *ℝ f U) v ≡ a *ℝ marked beta eta f v
  markScaleAt beta eta a f v with K.unpack baseCount v
  ... | b , uv with K.unpack upperCount uv
  ... | u , w = *-assoc a (f (fieldAt b u w)) _

  numeratorScale : H.OneScale → (beta eta a : ℝ) (f : Links → ℝ)
    (pf : FullAdmission (marked beta eta f))
    (ps : FullAdmission (marked beta eta (λ U → a *ℝ f U))) →
    numerator beta eta (λ U → a *ℝ f U) ps ≡ a *ℝ numerator beta eta f pf
  numeratorScale scale beta eta a f pf ps =
    H.admittedScale scale Count a _ _ pf ps (markScaleAt beta eta a f)

  -- The admitted nested induced source is exactly the flat source,
  -- for arbitrary retained marks, not only the partition.
  module Nested (term : Links → ℝ) where
    inner : BaseVec → UpperVec → VerticalVec → ℝ
    inner b u v = term (fieldAt b u v)

    flat : FullVec → ℝ
    flat = K.flatTerm baseCount (λ b → K.flatTerm upperCount (inner b))

    fibreFlat : BaseVec → Vec Link (upperCount + verticalCount) → ℝ
    fibreFlat b = K.flatTerm upperCount (inner b)

    module _ (pv : ∀ b u → H.ProductAdmitted verticalCount (inner b u)) where
      upper : BaseVec → UpperVec → ℝ
      upper b u = H.admittedIntegral verticalCount (inner b u) (pv b u)

      module _ (pu : ∀ b → H.ProductAdmitted upperCount (upper b)) where
        effective : BaseVec → ℝ
        effective b = H.admittedIntegral upperCount (upper b) (pu b)

        exact : H.OneExtensional →
          (pf : H.ProductAdmitted Count flat)
          (pi : ∀ b → H.ProductAdmitted (upperCount + verticalCount) (fibreFlat b)) →
          H.ProductAdmitted baseCount (λ b → H.admittedIntegral
            (upperCount + verticalCount) (fibreFlat b) (pi b)) →
          (po : H.ProductAdmitted baseCount effective) →
          H.admittedIntegral Count flat pf ≡ H.admittedIntegral baseCount effective po
        exact ext pf pi pm po =
          trans (S.splitIntegral ext baseCount (upperCount + verticalCount)
            flat fibreFlat pf pi pm (flatAppend fibreFlat))
            (H.admittedCongruent ext baseCount _ _ pm po (λ b →
              S.splitIntegral ext upperCount verticalCount (fibreFlat b) (inner b)
                (pi b) (pv b) (pu b) (flatAppend (inner b))))

  -- Instantiating Nested with K.gibbs beta eta or
  -- K.markedDensity beta eta f gives definitionally the original
  -- flatDensity or markedFlat, with no change of physical source.
  weightSame : (beta eta : ℝ) → Nested.flat (K.gibbs beta eta) ≡ weight beta eta
  weightSame beta eta = refl

  markSame : (beta eta : ℝ) (f : Links → ℝ) →
    Nested.flat (K.markedDensity beta eta f) ≡ marked beta eta f
  markSame beta eta f = refl
