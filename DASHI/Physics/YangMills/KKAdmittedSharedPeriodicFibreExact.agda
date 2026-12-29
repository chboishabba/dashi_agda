module DASHI.Physics.YangMills.KKAdmittedSharedPeriodicFibreExact where

-- Actual KK finite source on the admitted Haar owner from YM #1557.
-- All intermediate integrals have explicit admission witnesses.
-- No unrestricted positive integral on all functions.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; _/ℝ_; _≤ℝ_; _<ℝ_;
   *-assoc; *-comm; *-distribʳ-+; mulOneʳ; mulNonnegative;
   strictToNonnegative; divℝ-nonnegative; subAddCancel; subAddDistributes;
   subSelf; +-identityʳ; +-comm; subAddCancelMiddle)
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


  -- The admitted, real analogue of the existing finite rational
  -- BalabanFiniteRGTotalCovarianceExact. Retain BOTH terms; the
  -- relative covariance does not bound the retained covariance.
  -- Work with denominator-cleared moments to avoid any division
  -- identity at zero or a new total observable algebra.
  module Conditional (beta eta : ℝ) where
    FibreVec = Vec Link (upperCount + verticalCount)

    fibreWeight : BaseVec → FibreVec → ℝ
    fibreWeight = Nested.fibreFlat (K.gibbs beta eta)

    fibreMark : (Links → ℝ) → BaseVec → FibreVec → ℝ
    fibreMark f = Nested.fibreFlat (K.markedDensity beta eta f)

    weightAdmission : Set
    weightAdmission = ∀ b → H.ProductAdmitted (upperCount + verticalCount) (fibreWeight b)

    markAdmission : (Links → ℝ) → Set
    markAdmission f = ∀ b → H.ProductAdmitted (upperCount + verticalCount) (fibreMark f b)

    mass : weightAdmission → BaseVec → ℝ
    mass p b = H.admittedIntegral (upperCount + verticalCount) (fibreWeight b) (p b)

    moment : (f : Links → ℝ) → markAdmission f → BaseVec → ℝ
    moment f p b = H.admittedIntegral (upperCount + verticalCount) (fibreMark f b) (p b)

    fibrePositive : (b : BaseVec) (v : FibreVec) → 0ℝ <ℝ fibreWeight b v
    fibrePositive b v with K.unpack upperCount v
    ... | u , w = Exp.expPositive exponential _

    massPositive : H.OneStrictlyPositive → (p : weightAdmission) →
      (b : BaseVec) → 0ℝ <ℝ mass p b
    massPositive strict p b =
      H.admittedStrictlyPositive strict (upperCount + verticalCount) _ (p b) (fibrePositive b)

    mean : weightAdmission → (f : Links → ℝ) → markAdmission f → BaseVec → ℝ
    mean pw f pf b = moment f pf b /ℝ mass pw b

    baseIntegral : (f : BaseVec → ℝ) → H.ProductAdmitted baseCount f → ℝ
    baseIntegral = H.admittedIntegral baseCount

    massTransport : H.OneExtensional →
      (p : weightAdmission) (pw : FullAdmission (weight beta eta)) →
      (po : H.ProductAdmitted baseCount (mass p)) →
      partition beta eta pw ≡ baseIntegral (mass p) po
    massTransport ext p pw po =
      S.splitIntegral ext baseCount (upperCount + verticalCount)
        (weight beta eta) fibreWeight pw p po (flatAppend fibreWeight)

    momentTransport : H.OneExtensional → (f : Links → ℝ)
      (p : markAdmission f) (pf : FullAdmission (marked beta eta f)) →
      (po : H.ProductAdmitted baseCount (moment f p)) →
      numerator beta eta f pf ≡ baseIntegral (moment f p) po
    momentTransport ext f p pf po =
      S.splitIntegral ext baseCount (upperCount + verticalCount)
        (marked beta eta f) (fibreMark f) pf p po (flatAppend (fibreMark f))

    -- Division is only used on strictly positive actual fibre mass.
    -- State the needed real field cancellation law at the boundary:
    -- RealAnalysisAxioms does not provide a lawful field division
    -- cancellation theorem. Do not silently use its division symbol.
    PositiveDivisionCancel : Set
    PositiveDivisionCancel = ∀ x y → 0ℝ <ℝ y → y *ℝ (x /ℝ y) ≡ x

    meanTransport : H.OneExtensional → H.OneStrictlyPositive → PositiveDivisionCancel →
      (p : weightAdmission) (f : Links → ℝ)
      (q : markAdmission f) (pf : FullAdmission (marked beta eta f))
      (po : H.ProductAdmitted baseCount (moment f q))
      (pm : H.ProductAdmitted baseCount (λ b → mass p b *ℝ mean p f q b)) →
      numerator beta eta f pf ≡ baseIntegral (λ b → mass p b *ℝ mean p f q b) pm
    meanTransport ext strict cancel p f q pf po pm =
      trans (momentTransport ext f q pf po)
        (H.admittedCongruent ext baseCount _ _ po pm
          (λ b → sym (cancel (moment f q b) (mass p b) (massPositive strict p b))))

    module Joint (pw : weightAdmission)
      (f g : Links → ℝ) (pf : markAdmission f) (pg : markAdmission g)
      (pj : markAdmission (K.pairMark f g)) where

      -- Marginal weight times product of actual conditional means.
      retained : BaseVec → ℝ
      retained b = mass pw b *ℝ (mean pw f pf b *ℝ mean pw g pg b)

      -- Weighted conditional covariance, defined without a second
      -- independently normalized conditional law.
      relative : BaseVec → ℝ
      relative b = moment (K.pairMark f g) pj b -ℝ retained b

      jointSplit : H.OneExtensional → H.OneAdd →
        (pfull : FullAdmission (marked beta eta (K.pairMark f g)))
        (po : H.ProductAdmitted baseCount (moment (K.pairMark f g) pj))
        (pr : H.ProductAdmitted baseCount retained)
        (pe : H.ProductAdmitted baseCount relative) →
        numerator beta eta (K.pairMark f g) pfull ≡
        baseIntegral retained pr +ℝ baseIntegral relative pe
      jointSplit ext add pfull po pr pe =
        trans (momentTransport ext (K.pairMark f g) pj pfull po)
          (H.admittedAdd add baseCount _ _ _ pr pe po (λ b →
            sym (trans (+-comm (retained b) (relative b))
              (subAddCancel (moment (K.pairMark f g) pj b) (retained b)))))

      -- Denominator-cleared covariance identity:
      -- Z² Cov(F,G) = Z² Cov(retained means) + Z² E[relative covariance].
      -- Under positive division cancellation above, the marginals
      -- really are the conditional means on the same original law.
      covarianceSplit : H.OneExtensional → H.OneAdd →
        (pfull : FullAdmission (marked beta eta (K.pairMark f g)))
        (po : H.ProductAdmitted baseCount (moment (K.pairMark f g) pj))
        (pr : H.ProductAdmitted baseCount retained)
        (pe : H.ProductAdmitted baseCount relative)
        (Z nf ng : ℝ) →
        numerator beta eta (K.pairMark f g) pfull *ℝ Z -ℝ nf *ℝ ng ≡
        (baseIntegral retained pr *ℝ Z -ℝ nf *ℝ ng) +ℝ baseIntegral relative pe *ℝ Z
      covarianceSplit ext add pfull po pr pe Z nf ng =
        trans (cong (λ x → x *ℝ Z -ℝ nf *ℝ ng) (jointSplit ext add pfull po pr pe))
          (trans (cong (λ x → x -ℝ nf *ℝ ng)
            (*-distribʳ-+ (baseIntegral retained pr) (baseIntegral relative pe) Z))
            (trans (cong (λ x → (baseIntegral retained pr *ℝ Z +ℝ baseIntegral relative pe *ℝ Z) -ℝ x)
              (sym (+-identityʳ (nf *ℝ ng))))
              (trans (subAddDistributes (baseIntegral retained pr *ℝ Z)
                (baseIntegral relative pe *ℝ Z) (nf *ℝ ng) 0ℝ)
                (cong ((baseIntegral retained pr *ℝ Z -ℝ nf *ℝ ng) +ℝ_)
                  (subZero (baseIntegral relative pe *ℝ Z))))))
        where
          subZero : ∀ x → x -ℝ 0ℝ ≡ x
          subZero x = trans (sym (+-identityʳ (x -ℝ 0ℝ))) (subAddCancel x 0ℝ)

      actualCovarianceSplit : H.OneExtensional → H.OneAdd →
        (pZ : FullAdmission (weight beta eta))
        (pF : FullAdmission (marked beta eta f)) (pG : FullAdmission (marked beta eta g))
        (pfull : FullAdmission (marked beta eta (K.pairMark f g)))
        (po : H.ProductAdmitted baseCount (moment (K.pairMark f g) pj))
        (pr : H.ProductAdmitted baseCount retained)
        (pe : H.ProductAdmitted baseCount relative) →
        numerator beta eta (K.pairMark f g) pfull *ℝ partition beta eta pZ
          -ℝ numerator beta eta f pF *ℝ numerator beta eta g pG ≡
        (baseIntegral retained pr *ℝ partition beta eta pZ
          -ℝ numerator beta eta f pF *ℝ numerator beta eta g pG)
          +ℝ baseIntegral relative pe *ℝ partition beta eta pZ
      actualCovarianceSplit ext add pZ pF pG pfull po pr pe =
        covarianceSplit ext add pfull po pr pe (partition beta eta pZ)
          (numerator beta eta f pF) (numerator beta eta g pG)
