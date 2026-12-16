module DASHI.Physics.YangMills.YMClayE1D1NativeDyadicWilsonWordPhysicalSourceExact where

-- Actual original Wilson word support, gauge invariance and joint marked
-- moments on the accepted dyadic trajectory. All support lists preserve
-- repeated source slots (including periodic wrap). No new source carrier,
-- function extensionality axiom, or physical decay assertion.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality using
  (cong; cong₂; sym; trans; subst)
open import DASHI.Foundations.RealAnalysisAxioms
  using (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; absℝ; _≤ℝ_; _<ℝ_;
         ≤ℝ-refl; ≤ℝ-trans; absZero; subSelf; strictToNonnegative;
         absAddSubadditive; subAddCancelMiddle; +-mono-≤;
         +-identityʳ; *-comm; *-assoc; mulOneʳ; subMulDistributes;
         +-comm; subNonnegative; subAddCancel; absMul;
         mulNonnegative; absOfNonnegative)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.Foundations.CMP119AntigravityRealGibbsDensityPositiveExact as Exp
import DASHI.Physics.YangMills.BalabanRealSequenceLimitByVanishingErrorExact as Seq
import DASHI.Physics.YangMills.BalabanCanonicalRealLimitAlgebraExact as RealLimit
import DASHI.Physics.YangMills.BalabanNormalizedExpectationConvergenceExact as Quotient
import DASHI.Physics.YangMills.BalabanNormalizedCylinderExpectationLimitExact as Division
import DASHI.Physics.YangMills.YMClayE1OriginalSUNFiniteCylinderLawsExact as E1
import DASHI.Physics.YangMills.YMClayE1OriginalNormalizedRefinementCauchyExact as Ref
import DASHI.Physics.YangMills.YMClaySUNNativeBlockedPositiveHolonomyExact as Block
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.YangMillsPhysicalFiniteMeasureCylinderAlgebraExact as Finite
import DASHI.Physics.YangMills.YMClayE1OriginalSUNDependentCylinderExact as Native
import DASHI.Physics.YangMills.YMClayOriginalVariableWilsonCovarianceSourceExact as Wilson

open import Agda.Builtin.List using (List; []; _∷_)
import DASHI.Physics.YangMills.YMClayE1OriginalDyadicRefinementSourceExact as DRef
import DASHI.Physics.YangMills.YMClayE1D1OriginalVariablePlaquetteWordsExact as Words
import DASHI.Physics.YangMills.YMClayD1OriginalWilsonPathSupportExtensionalExact as Path
import DASHI.Physics.YangMills.YMClayNativeBlockedPositiveHolonomyGaugeExact as NativeBlock
import DASHI.Physics.YangMills.YMClayNativeEvenSiteReflectionGeometryExact as Slots
import DASHI.Physics.YangMills.YMClaySUNPeriodicWilsonDensityCoreExact as Density
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Variable
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanClayGate4LiteralPeriodicPlaquetteWitnessExact as Plaquette

module _
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    {sequenceLimit : Seq.RealSequenceLimitByVanishingError}
    (limitLaws : RealLimit.CanonicalRealLimitLaws sequenceLimit)
    (quotient :
      Quotient.RealQuotientConvergenceAuthority
        (RealLimit.Converges sequenceLimit))
    (division :
      Division.RealDivisionAlgebra
        (RealLimit.canonicalCylinderAlgebra limitLaws) quotient)
  where

  private
    group = Density.periodicSUNLinkGroup theory
    divide = Quotient.divide quotient

  Links : Nat → Set
  Links = Variable.SUNPeriodicLinks theory

  Gauge : Nat → Set
  Gauge = Variable.SUNPeriodicGauge theory

  Word : Nat → Set
  Word n = List (Plaquette.PeriodicPlaquette n)

  wordValue : (n : Nat) → Word n → Links n → ℝ
  wordValue =
    Words.originalWordObservable theory traceData exponential beta
      oneLink bilateral divide

  wordSupport : (n : Nat) → Word n → List (Torus.PositiveBond (suc n))
  wordSupport n [] = []
  wordSupport n (p ∷ ps) =
    Torus._++_ (Path.sourcePlaquettePositiveBondSupport p) (wordSupport n ps)

  wordLocal :
    ∀ n (word : Word n) (left right : Links n) →
    (∀ bond → Torus._∈_ bond (wordSupport n word) →
      left bond ≡ right bond) →
    wordValue n word left ≡ wordValue n word right
  wordLocal n [] left right same = refl
  wordLocal n (p ∷ ps) left right same =
    cong₂ _*ℝ_
      (cong (Trace.matrixWilsonValue traceData)
        (Path.originalWilsonPlaquetteHolonomyExtensional
          (Variable.periodicSUNRealization theory n left
            (λ _ → SUN.sunIdentity theory))
          (Variable.periodicSUNRealization theory n right
            (λ _ → SUN.sunIdentity theory))
          p
          (λ bond membership →
            same bond (Torus.appendMembershipLeft
              {ys = wordSupport n ps} membership))))
      (wordLocal n ps left right
        (λ bond membership →
          same bond (Torus.appendMembershipRight
            {xs = Path.sourcePlaquettePositiveBondSupport p} membership)))

  -- Each coarse source bond has its literal two positive fine slots.
  -- The actual block origin and cyclic successor are those of native
  -- holonomy, rather than a separate arithmetic path reconstruction.
  refineBondSupport :
    ∀ n → Torus.PositiveBond (suc n) →
    List (Torus.PositiveBond (suc (DRef.nextCutoff n)))
  refineBondSupport n (Torus.pair site axis) =
    let start = NativeBlock.fineBlockOrigin {m = n} {l = 1} group site
    in Torus.pair start axis ∷
       Torus.pair (Bond.positiveStep start axis) axis ∷ []

  refineSupport :
    ∀ n → List (Torus.PositiveBond (suc n)) →
    List (Torus.PositiveBond (suc (DRef.nextCutoff n)))
  refineSupport n [] = []
  refineSupport n (bond ∷ bonds) =
    Torus._++_ (refineBondSupport n bond) (refineSupport n bonds)

  refinedMembership :
    ∀ n {coarse : Torus.PositiveBond (suc n)}
      {support : List (Torus.PositiveBond (suc n))}
      {fine : Torus.PositiveBond (suc (DRef.nextCutoff n))} →
    Torus._∈_ coarse support →
    Torus._∈_ fine (refineBondSupport n coarse) →
    Torus._∈_ fine (refineSupport n support)
  refinedMembership n {support = _ ∷ tail} Torus.here fineIn =
    Torus.appendMembershipLeft {ys = refineSupport n tail} fineIn
  refinedMembership n {support = head ∷ tail} (Torus.there inTail) fineIn =
    Torus.appendMembershipRight {xs = refineBondSupport n head}
      (refinedMembership n inTail fineIn)

  blockBondLocal :
    ∀ n (bond : Torus.PositiveBond (suc n))
      (left right : Links (DRef.nextCutoff n)) →
    (∀ fine → Torus._∈_ fine (refineBondSupport n bond) →
      left fine ≡ right fine) →
    Block.nativeSUNBlockLinks {m = n} {l = 1} theory left bond
      ≡ Block.nativeSUNBlockLinks {m = n} {l = 1} theory right bond
  blockBondLocal n (Torus.pair site axis) left right same =
    let start = NativeBlock.fineBlockOrigin {m = n} {l = 1} group site
    in cong₂ (Bond.multiply group)
      (same (Torus.pair start axis) Torus.here)
      (cong (λ value → Bond.multiply group value (Bond.identity group))
        (same (Torus.pair (Bond.positiveStep start axis) axis)
          (Torus.there Torus.here)))

  iteratedWord : (root : Nat) → Word root → (stage : Nat) →
    Links (DRef.dyadicCutoff root stage) → ℝ
  iteratedWord root word zero links = wordValue root word links
  iteratedWord root word (suc stage) fine =
    iteratedWord root word stage
      (Block.nativeSUNBlockLinks
        {m = DRef.dyadicCutoff root stage} {l = 1} theory fine)

  iteratedWordSupport :
    (root : Nat) → Word root → (stage : Nat) →
    List (Torus.PositiveBond (suc (DRef.dyadicCutoff root stage)))
  iteratedWordSupport root word zero = wordSupport root word
  iteratedWordSupport root word (suc stage) =
    refineSupport (DRef.dyadicCutoff root stage)
      (iteratedWordSupport root word stage)

  iteratedWordLocal :
    ∀ root (word : Word root) stage
      (left right : Links (DRef.dyadicCutoff root stage)) →
    (∀ bond → Torus._∈_ bond (iteratedWordSupport root word stage) →
      left bond ≡ right bond) →
    iteratedWord root word stage left ≡ iteratedWord root word stage right
  iteratedWordLocal root word zero left right same =
    wordLocal root word left right same
  iteratedWordLocal root word (suc stage) left right same =
    let n = DRef.dyadicCutoff root stage
    in iteratedWordLocal root word stage
      (Block.nativeSUNBlockLinks {m = n} {l = 1} theory left)
      (Block.nativeSUNBlockLinks {m = n} {l = 1} theory right)
      (λ bond inWord → blockBondLocal n bond left right
        (λ fine inBond →
          same fine (refinedMembership n inWord inBond)))

  -- Use the actual pointwise coarse gauge law on precisely these read
  -- slots. Avoid equality of whole functions or an assumed extensional
  -- test. The root word gauge theorem is an existing original owner.
  iteratedWordGaugeInvariant :
    ∀ root (word : Word root) stage
      (gamma : Gauge (DRef.dyadicCutoff root stage))
      (links : Links (DRef.dyadicCutoff root stage)) →
    iteratedWord root word stage
      (Variable.periodicSUNGaugeTransform theory
        (DRef.dyadicCutoff root stage) links gamma)
    ≡ iteratedWord root word stage links
  iteratedWordGaugeInvariant root word zero gamma links =
    Words.originalAllLengthWordsAreGaugeInvariant
      theory traceData exponential beta oneLink bilateral divide
      root word gamma links
  iteratedWordGaugeInvariant root word (suc stage) gamma links =
    let n = DRef.dyadicCutoff root stage
        coarse = Block.nativeSUNBlockLinks {m = n} {l = 1} theory links
        coarseGauge = Block.nativeSUNBlockGauge {m = n} {l = 1} theory gamma
    in trans
      (iteratedWordLocal root word stage
        (Block.nativeSUNBlockLinks {m = n} {l = 1} theory
          (Variable.periodicSUNGaugeTransform theory
            (DRef.nextCutoff n) links gamma))
        (Variable.periodicSUNGaugeTransform theory n coarse coarseGauge)
        (λ bond _ → Block.nativeSUNBlockGaugeLawOnCoarse
          {m = n} {l = 1} theory
          (Slots.nativeDyadicEndpoint {m = n} group) links gamma bond))
      (iteratedWordGaugeInvariant root word stage coarseGauge coarse)

  -- Literal product of words on the SAME block field, not independent
  -- transported means. Preserve the mixed mark under every refinement.
  rootWordProduct :
    ∀ n (left right : Word n) links →
    wordValue n (Torus._++_ left right) links
      ≡ wordValue n left links *ℝ wordValue n right links
  rootWordProduct n [] right links =
    sym (trans (*-comm 1ℝ (wordValue n right links))
      (mulOneʳ (wordValue n right links)))
  rootWordProduct n (p ∷ ps) right links =
    trans
      (cong (λ value →
        Wilson.originalLocalPlaquetteTraceAt theory traceData exponential
          beta oneLink bilateral divide n p links *ℝ value)
        (rootWordProduct n ps right links))
      (sym (*-assoc
        (Wilson.originalLocalPlaquetteTraceAt theory traceData exponential
          beta oneLink bilateral divide n p links)
        (wordValue n ps links) (wordValue n right links)))

  iteratedWordProduct :
    ∀ root (left right : Word root) stage links →
    iteratedWord root (Torus._++_ left right) stage links
      ≡ iteratedWord root left stage links *ℝ
        iteratedWord root right stage links
  iteratedWordProduct root left right zero links =
    rootWordProduct root left right links
  iteratedWordProduct root left right (suc stage) links =
    iteratedWordProduct root left right stage
      (Block.nativeSUNBlockLinks
        {m = DRef.dyadicCutoff root stage} {l = 1} theory links)

  -- Same original normalized measure as light101.
  nativeWordMoment : (root : Nat) → Word root → Nat → ℝ
  nativeWordMoment root word stage =
    DRef.sourceMoment theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
      (DRef.dyadicCutoff root stage) (iteratedWord root word stage)

  nativeWordCovariance : (root : Nat) → Word root → Word root → Nat → ℝ
  nativeWordCovariance root left right stage =
    Wilson.originalWilsonConnectedCovariance
      theory traceData exponential beta oneLink bilateral divide
      (DRef.dyadicCutoff root stage)
      (iteratedWord root left stage) (iteratedWord root right stage)

  nativeWordCovarianceIsThreeMoments :
    ∀ root (left right : Word root) stage →
    nativeWordCovariance root left right stage
      ≡ nativeWordMoment root (Torus._++_ left right) stage
        -ℝ (nativeWordMoment root left stage *ℝ
            nativeWordMoment root right stage)
  nativeWordCovarianceIsThreeMoments root left right stage =
    cong (λ value → value -ℝ
      (nativeWordMoment root left stage *ℝ nativeWordMoment root right stage))
      (Wilson.originalWilsonExpectationExtensional
        theory traceData exponential beta oneLink bilateral divide
        (DRef.dyadicCutoff root stage)
        (λ links → iteratedWord root left stage links *ℝ
          iteratedWord root right stage links)
        (iteratedWord root (Torus._++_ left right) stage)
        (λ links → sym (iteratedWordProduct root left right stage links)))

  -- The existing light101 recursive test and this word presentation
  -- agree pointwise; no new continuum measure or independent marks.
  iteratedWordIsNativeTest :
    ∀ root (word : Word root) stage links →
    iteratedWord root word stage links
    ≡ DRef.iteratedNativeTest
        theory traceData exponential beta oneLink bilateral
        {sequenceLimit = sequenceLimit} limitLaws quotient division
        root (wordValue root word) stage links
  iteratedWordIsNativeTest root word zero links = refl
  iteratedWordIsNativeTest root word (suc stage) links =
    iteratedWordIsNativeTest root word stage
      (Block.nativeSUNBlockLinks
        {m = DRef.dyadicCutoff root stage} {l = 1} theory links)

  -- Direct selected-sequence OS2 transport. No total limit on arbitrary
  -- scalar sequences is used. The selected reflection must be justified
  -- as the actual physical time reflection; finite positivity and
  -- convergence of the actual words are mathematical inputs, not tags.
  Topology : Set₁
  Topology =
    E1.PhysicalRealSequentialConvergenceLaws
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  Converges : (Nat → ℝ) → ℝ → Set
  Converges =
    E1.PhysicalRealConverges
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  MarkedWord : Nat → Set
  MarkedWord root = Σ (Word root) (λ _ → ℝ)

  markWord : ∀ {root} → MarkedWord root → Word root
  markWord (word , coefficient) = word

  markCoefficient : ∀ {root} → MarkedWord root → ℝ
  markCoefficient (word , coefficient) = coefficient

  sumMarks : ∀ {A : Set} → List A → (A → ℝ) → ℝ
  sumMarks [] term = 0ℝ
  sumMarks (value ∷ values) term =
    term value +ℝ sumMarks values term

  selectedFiniteSumConverges :
    (topology : Topology) →
    ∀ {A : Set} (values : List A)
      (sequence : A → Nat → ℝ) (target : A → ℝ) →
    (∀ value → Converges (sequence value) (target value)) →
    Converges
      (λ stage → sumMarks values (λ value → sequence value stage))
      (sumMarks values target)
  selectedFiniteSumConverges topology [] sequence target converges =
    E1.constantConverges topology 0ℝ
  selectedFiniteSumConverges topology (value ∷ values) sequence target converges =
    E1.addConverges topology
      (sequence value)
      (λ stage → sumMarks values (λ item → sequence item stage))
      (target value) (sumMarks values target)
      (converges value)
      (selectedFiniteSumConverges topology values sequence target converges)

  reflectedWord :
    ∀ root → (Word root → Word root) →
    MarkedWord root → MarkedWord root → Word root
  reflectedWord root reflect left right =
    Torus._++_ (reflect (markWord left)) (markWord right)

  nativeWordGram :
    (root : Nat) → (Word root → Word root) →
    List (MarkedWord root) → Nat → ℝ
  nativeWordGram root reflect family stage =
    sumMarks family (λ left →
      sumMarks family (λ right →
        (markCoefficient left *ℝ markCoefficient right)
          *ℝ nativeWordMoment root
            (reflectedWord root reflect left right) stage))

  selectedLimitWordGram :
    (root : Nat) → (Word root → Word root) →
    (Word root → ℝ) → List (MarkedWord root) → ℝ
  selectedLimitWordGram root reflect limit family =
    sumMarks family (λ left →
      sumMarks family (λ right →
        (markCoefficient left *ℝ markCoefficient right)
          *ℝ limit (reflectedWord root reflect left right)))

  nativeWordGramConverges :
    (topology : Topology) →
    (root : Nat) →
    (reflect : Word root → Word root) →
    (limit : Word root → ℝ) →
    (∀ word → Converges (nativeWordMoment root word) (limit word)) →
    (family : List (MarkedWord root)) →
    Converges (nativeWordGram root reflect family)
      (selectedLimitWordGram root reflect limit family)
  nativeWordGramConverges topology root reflect limit wordConverges family =
    selectedFiniteSumConverges topology family
      (λ left stage → sumMarks family (λ right →
        (markCoefficient left *ℝ markCoefficient right)
          *ℝ nativeWordMoment root
            (reflectedWord root reflect left right) stage))
      (λ left → sumMarks family (λ right →
        (markCoefficient left *ℝ markCoefficient right)
          *ℝ limit (reflectedWord root reflect left right)))
      (λ left → selectedFiniteSumConverges topology family
        (λ right stage →
          (markCoefficient left *ℝ markCoefficient right)
            *ℝ nativeWordMoment root
              (reflectedWord root reflect left right) stage)
        (λ right →
          (markCoefficient left *ℝ markCoefficient right)
            *ℝ limit (reflectedWord root reflect left right))
        (λ right → E1.multiplyConstantConverges topology
          (markCoefficient left *ℝ markCoefficient right)
          (nativeWordMoment root (reflectedWord root reflect left right))
          (limit (reflectedWord root reflect left right))
          (wordConverges (reflectedWord root reflect left right))))

  -- Actual finite real reflected quadratic forms yield the corresponding
  -- selected continuum real Gram positivity. This is the OS2 passage on
  -- this real word algebra, not full complex OS reconstruction or an
  -- assertion of finite RP for an arbitrary chosen reflection.
  nativeWordLimitGramNonnegative :
    (topology : Topology) →
    (root : Nat) →
    (reflect : Word root → Word root) →
    (limit : Word root → ℝ) →
    (∀ word → Converges (nativeWordMoment root word) (limit word)) →
    (family : List (MarkedWord root)) →
    (∀ stage → 0ℝ ≤ℝ nativeWordGram root reflect family stage) →
    0ℝ ≤ℝ selectedLimitWordGram root reflect limit family
  nativeWordLimitGramNonnegative topology root reflect limit
      wordConverges family finitePositive =
    E1.nonnegativeClosed topology
      (nativeWordGram root reflect family)
      (selectedLimitWordGram root reflect limit family)
      (nativeWordGramConverges topology root reflect limit
        wordConverges family)
      finitePositive
