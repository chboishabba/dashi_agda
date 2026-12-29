module DASHI.Physics.YangMills.KKWilsonSharedPeriodicFibreExact where

-- Literal periodic 4D base times a cyclic fifth coordinate. Original
-- SU(N) matrix group, original four-dimensional Wilson action and
-- original positive bond steps. Unlike independent P0.39 square slabs,
-- vertical links are shared by all mixed plaquettes incident on them.
-- No temporal gauge fixing removes the cyclic vertical holonomy.
-- Wilson, Haar, Kaluza/Klein, Balaban retain source attribution.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym; subst)
import DASHI.Foundations.RealAnalysisAxioms as RealAnalysisAxioms
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; _/ℝ_; -ℝ_; _<ℝ_; _≤ℝ_; *-assoc; *-distribˡ-+; mulOneʳ; mulNonnegative; strictToNonnegative)
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as W
import DASHI.Physics.YangMills.YMClaySUNPeriodicWilsonDensityCoreExact as Density
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanClayT2PeriodicBlockPolymerCarrierExact as P
import DASHI.Physics.YangMills.BalabanClayT2PeriodicAdjacencyBFSExact as Adj
import DASHI.Physics.YangMills.BalabanCyclicFullWindingExact as Cycle
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicOrientedLinkCovarianceExact as Cov
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.BalabanFiniteEnumerationDistinctExact as Unique
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as Ordered
import DASHI.Physics.YangMills.YMClayOriginalWilsonAffineMarkedPartitionExact as Affine
import DASHI.Physics.YangMills.NormalizedTwoSourceConnectedCumulantExact as Cumulant
import Data.Vec.Base as Vec
open import Data.Product using (_×_; _,_)

module _
  {Matrix Complex : Set} {N : Nat}
  (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
  (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
  (exponential : Exp.StrictPositiveRealExponential)
  (n k : Nat) where

  Link : Set
  Link = SUN.SUNMatrixElement theory

  Site : Set
  Site = P.PeriodicBlock n

  Layer : Set
  Layer = Torus.CyclicIndex (suc k)

  next : Layer → Layer
  next = Adj.cyclicSuccessor

  Horizontal : Set
  Horizontal = W.SUNPeriodicLinks theory n

  Vertical : Set
  Vertical = Layer → Site → Link

  Gauge : Set
  Gauge = Layer → Site → Link

  record Links : Set where
    constructor links
    field
      horizontal : Layer → Horizontal
      vertical : Vertical
  open Links

  group : Bond.ExactLinkGroup Link
  group = Density.periodicSUNLinkGroup theory

  mul : Link → Link → Link
  mul = Bond.multiply group

  inv : Link → Link
  inv = Bond.inverse group

  transport : Link → Link → Link → Link
  transport a u b = mul (mul a u) (inv b)

  transform : Links → Gauge → Links
  transform U g = links
    (λ y → W.periodicSUNGaugeTransform theory n (horizontal U y) (g y))
    (λ y x → transport (g y x) (vertical U y x) (g (next y) x))

  -- Two actual length-two paths from (x,y) to (x+mu,y+1).
  lowerThenVertical verticalThenUpper : Links → Layer → Site → Torus.Axis4 → Link
  lowerThenVertical U y x mu =
    mul (horizontal U y (Torus.pair x mu))
      (vertical U y (Bond.positiveStep x mu))
  verticalThenUpper U y x mu =
    mul (vertical U y x) (horizontal U (next y) (Torus.pair x mu))

  mixedPlaquette : Links → Layer → Site → Torus.Axis4 → Link
  mixedPlaquette U y x mu =
    mul (lowerThenVertical U y x mu) (inv (verticalThenUpper U y x mu))

  lowerPathGauge : (U : Links) (g : Gauge) (y : Layer) (x : Site) (mu : Torus.Axis4) →
    lowerThenVertical (transform U g) y x mu ≡
    transport (g y x) (lowerThenVertical U y x mu) (g (next y) (Bond.positiveStep x mu))
  lowerPathGauge U g y x mu =
    Bond.composeGaugeSegments group (g y x) (g y (Bond.positiveStep x mu))
      (g (next y) (Bond.positiveStep x mu))
      (horizontal U y (Torus.pair x mu)) (vertical U y (Bond.positiveStep x mu))

  upperPathGauge : (U : Links) (g : Gauge) (y : Layer) (x : Site) (mu : Torus.Axis4) →
    verticalThenUpper (transform U g) y x mu ≡
    transport (g y x) (verticalThenUpper U y x mu) (g (next y) (Bond.positiveStep x mu))
  upperPathGauge U g y x mu =
    Bond.composeGaugeSegments group (g y x) (g (next y) x)
      (g (next y) (Bond.positiveStep x mu))
      (vertical U y x) (horizontal U (next y) (Torus.pair x mu))

  mixedGauge : (U : Links) (g : Gauge) (y : Layer) (x : Site) (mu : Torus.Axis4) →
    mixedPlaquette (transform U g) y x mu ≡ transport (g y x) (mixedPlaquette U y x mu) (g y x)
  mixedGauge U g y x mu =
    trans
      (cong₂ mul (lowerPathGauge U g y x mu) (cong inv (upperPathGauge U g y x mu)))
      (trans
        (cong (mul (transport (g y x) (lowerThenVertical U y x mu)
          (g (next y) (Bond.positiveStep x mu))))
          (Cov.inverseGaugeTransformedLink group (g y x)
            (verticalThenUpper U y x mu) (g (next y) (Bond.positiveStep x mu))))
        (Bond.composeGaugeSegments group (g y x)
          (g (next y) (Bond.positiveStep x mu)) (g y x)
          (lowerThenVertical U y x mu) (inv (verticalThenUpper U y x mu))))

  mixedTraceGauge : (U : Links) (g : Gauge) (y : Layer) (x : Site) (mu : Torus.Axis4) →
    Trace.matrixWilsonValue traceData (mixedPlaquette (transform U g) y x mu) ≡
    Trace.matrixWilsonValue traceData (mixedPlaquette U y x mu)
  mixedTraceGauge U g y x mu =
    trans (cong (Trace.matrixWilsonValue traceData) (mixedGauge U g y x mu))
      (Trace.sunTraceConjugationInvariant traceData (g y x) (mixedPlaquette U y x mu))

  mixedDeficit : Links → Layer → ℝ
  mixedDeficit U y =
    W.realSumMap (Torus.elements (W.periodicSUNSites n))
      (λ x → W.realSumMap (Torus.allCyclicIndices Torus.four)
        (λ mu → 1ℝ -ℝ Trace.matrixWilsonValue traceData (mixedPlaquette U y x mu)))

  mixedDeficitGauge : (U : Links) (g : Gauge) (y : Layer) →
    mixedDeficit (transform U g) y ≡ mixedDeficit U y
  mixedDeficitGauge U g y =
    W.realSumMapCong (Torus.elements (W.periodicSUNSites n))
      (λ x → W.realSumMapCong (Torus.allCyclicIndices Torus.four)
        (λ mu → cong (λ v → 1ℝ -ℝ v) (mixedTraceGauge U g y x mu)))

  -- Each layer includes all six original horizontal planes and all
  -- four mixed mu-5 planes. No independent plaquette factorization.
  action : ℝ → ℝ → Links → ℝ
  action beta eta U =
    W.realSumMap (Torus.allCyclicIndices (suc k))
      (λ y → W.periodicSUNWilsonAction theory traceData n beta (horizontal U y)
         +ℝ eta *ℝ mixedDeficit U y)

  actionGauge : (beta eta : ℝ) (U : Links) (g : Gauge) →
    action beta eta (transform U g) ≡ action beta eta U
  actionGauge beta eta U g =
    W.realSumMapCong (Torus.allCyclicIndices (suc k))
      (λ y → cong₂ _+ℝ_
        (W.periodicSUNWilsonActionGaugeInvariant theory traceData n beta (horizontal U y) (g y))
        (cong (ηmul eta) (mixedDeficitGauge U g y)))
    where
    ηmul : ℝ → ℝ → ℝ
    ηmul a b = a *ℝ b

  gibbs : ℝ → ℝ → Links → ℝ
  gibbs beta eta U = Exp.expReal exponential (-ℝ action beta eta U)

  gibbsGauge : (beta eta : ℝ) (U : Links) (g : Gauge) →
    gibbs beta eta (transform U g) ≡ gibbs beta eta U
  gibbsGauge beta eta U g = cong (λ s → Exp.expReal exponential (-ℝ s)) (actionGauge beta eta U g)

  -- Keep the base layer, integrate all remaining horizontal layers
  -- and all shared vertical links. The finite integration functional
  -- must be instantiated by the actual product Haar source.
  record Fibre : Set where
    constructor fibre
    field
      remaining : Torus.CyclicIndex k → Horizontal
      allVertical : Vertical
  open Fibre

  assemble : Horizontal → Fibre → Links
  assemble base f = links (λ { Torus.zeroᵢ → base ; (Torus.sucᵢ y) → remaining f y }) (allVertical f)

  split : Links → Fibre
  split U = fibre (λ y → horizontal U (Torus.sucᵢ y)) (vertical U)

  baseRound : (base : Horizontal) (f : Fibre) →
    horizontal (assemble base f) Torus.zeroᵢ ≡ base
  baseRound base f = refl

  horizontalRound : (U : Links) (y : Layer) →
    horizontal (assemble (horizontal U Torus.zeroᵢ) (split U)) y ≡ horizontal U y
  horizontalRound U Torus.zeroᵢ = refl
  horizontalRound U (Torus.sucᵢ y) = refl

  verticalRound : (U : Links) →
    vertical (assemble (horizontal U Torus.zeroᵢ) (split U)) ≡ vertical U
  verticalRound U = refl

  effectiveDensity : ((Fibre → ℝ) → ℝ) → ℝ → ℝ → Horizontal → ℝ
  effectiveDensity integrate beta eta base =
    integrate (λ f → gibbs beta eta (assemble base f))

  -- Same original coupled integrand, no multiplication of single-square
  -- kernels. Integration order and Haar instantiation remain explicit.
  effectivePartition : ((Horizontal → ℝ) → ℝ) → ((Fibre → ℝ) → ℝ) → ℝ → ℝ → ℝ
  effectivePartition outer inner beta eta = outer (effectiveDensity inner beta eta)


  -- Actual finite coordinate enumeration for all shared links.
  -- The existing generic finite codec supplies both directions.
  UpperLabel : Set
  UpperLabel = Torus.Product (Torus.CyclicIndex k) (Torus.PositiveBond (suc n))

  VerticalLabel : Set
  VerticalLabel = Torus.Product Layer Site

  upperFinite : Torus.FiniteEnumeration UpperLabel
  upperFinite = Torus.productFinite (Torus.cyclicIndexFinite k)
    (Codec.originalPositiveBondFinite (suc n))

  verticalFinite : Torus.FiniteEnumeration VerticalLabel
  verticalFinite = Torus.productFinite (Torus.cyclicIndexFinite (suc k))
    (W.periodicSUNSites n)

  upperDistinct : Unique.DuplicateFree (Torus.elements upperFinite)
  upperDistinct = Unique.cartesianDuplicateFree
    (Unique.allCyclicIndicesDuplicateFree k)
    (Codec.originalPositiveBondDistinct (suc n))

  verticalDistinct : Unique.DuplicateFree (Torus.elements verticalFinite)
  verticalDistinct = Unique.cartesianDuplicateFree
    (Unique.allCyclicIndicesDuplicateFree (suc k))
    (Codec.originalSiteDistinct (suc n))

  UpperVec : Set
  UpperVec = Vec.Vec Link (Codec.listLength (Torus.elements upperFinite))

  VerticalVec : Set
  VerticalVec = Vec.Vec Link (Codec.listLength (Torus.elements verticalFinite))

  encodeUpper : Fibre → UpperVec
  encodeUpper f = Codec.encodeField upperFinite
    (λ { (Torus.pair y b) → remaining f y b })

  encodeVertical : Fibre → VerticalVec
  encodeVertical f = Codec.encodeField verticalFinite
    (λ { (Torus.pair y x) → allVertical f y x })

  decodeFibre : UpperVec → VerticalVec → Fibre
  decodeFibre u v = fibre
    (λ y b → Codec.decodeField upperFinite u (Torus.pair y b))
    (λ y x → Codec.decodeField verticalFinite v (Torus.pair y x))

  decodeUpperAt : (f : Fibre) (y : Torus.CyclicIndex k) (b : Torus.PositiveBond (suc n)) →
    remaining (decodeFibre (encodeUpper f) (encodeVertical f)) y b ≡ remaining f y b
  decodeUpperAt f y b = Codec.decodeEncodeAt upperFinite
    (λ { (Torus.pair z c) → remaining f z c }) (Torus.pair y b)

  decodeVerticalAt : (f : Fibre) (y : Layer) (x : Site) →
    allVertical (decodeFibre (encodeUpper f) (encodeVertical f)) y x ≡ allVertical f y x
  decodeVerticalAt f y x = Codec.decodeEncodeAt verticalFinite
    (λ { (Torus.pair z s) → allVertical f z s }) (Torus.pair y x)

  upperRound : (u : UpperVec) (v : VerticalVec) → encodeUpper (decodeFibre u v) ≡ u
  upperRound u v =
    trans (Codec.encodeFieldPointwise upperFinite _ _
      (λ { (Torus.pair y b) → refl }))
      (Codec.encodeDecodeExactly upperFinite upperDistinct u)

  verticalVectorRound : (u : UpperVec) (v : VerticalVec) →
    encodeVertical (decodeFibre u v) ≡ v
  verticalVectorRound u v =
    trans (Codec.encodeFieldPointwise verticalFinite _ _
      (λ { (Torus.pair y x) → refl }))
      (Codec.encodeDecodeExactly verticalFinite verticalDistinct v)

  -- Only the original one-link Haar is supplied. Every other integral
  -- here is the original recursively constructed finite product.
  fibreHaar : Haar.OneLinkProductHaar Link → (Fibre → ℝ) → ℝ
  fibreHaar source term = Haar.productIntegral source
    (λ u → Haar.productIntegral source (λ v → term (decodeFibre u v)))

  baseHaar : Haar.OneLinkProductHaar Link → (Horizontal → ℝ) → ℝ
  baseHaar source term =
    Haar.productIntegral source (λ v → term (Codec.decodeOriginalBonds (suc n) v))

  actualEffectiveDensity : Haar.OneLinkProductHaar Link → ℝ → ℝ → Horizontal → ℝ
  actualEffectiveDensity source = effectiveDensity (fibreHaar source)

  actualEffectivePartition : Haar.OneLinkProductHaar Link → ℝ → ℝ → ℝ
  actualEffectivePartition source = effectivePartition (baseHaar source) (fibreHaar source)

  -- A flat product split theorem in the same native Haar order.
  -- No second Haar law and no exchange of noncommuting matrix factors.
  unpack : (m : Nat) {j : Nat} → Vec.Vec Link (m + j) →
    Vec.Vec Link m × Vec.Vec Link j
  unpack zero xs = Vec.[] , xs
  unpack (suc m) (x Vec.∷ xs) with unpack m xs
  ... | a , b = (x Vec.∷ a) , b

  flatTerm : (m : Nat) {j : Nat} →
    (Vec.Vec Link m → Vec.Vec Link j → ℝ) → Vec.Vec Link (m + j) → ℝ
  flatTerm m f xs with unpack m xs
  ... | a , b = f a b

  productCong : (l : Nat) (source : Haar.OneLinkProductHaar Link)
    (u v : Vec.Vec Link l → ℝ) → (∀ xs → u xs ≡ v xs) →
    Haar.productIntegral source u ≡ Haar.productIntegral source v
  productCong zero source u v eq = eq Vec.[]
  productCong (suc l) source u v eq =
    Haar.integrateCongruent source _ _
      (λ x → productCong l source (λ xs → u (x Vec.∷ xs))
        (λ xs → v (x Vec.∷ xs)) (λ xs → eq (x Vec.∷ xs)))

  flatHeadAt : (m j : Nat) (f : Vec.Vec Link (suc m) → Vec.Vec Link j → ℝ)
    (x : Link) (xs : Vec.Vec Link (m + j)) →
    flatTerm (suc m) f (x Vec.∷ xs) ≡ flatTerm m (λ a b → f (x Vec.∷ a) b) xs
  flatHeadAt m j f x xs with unpack m xs
  ... | a , b = refl

  flatNested : (m j : Nat) (source : Haar.OneLinkProductHaar Link)
    (f : Vec.Vec Link m → Vec.Vec Link j → ℝ) →
    Haar.productIntegral source (flatTerm m f) ≡
    Haar.productIntegral source (λ a → Haar.productIntegral source (f a))
  flatNested zero j source f = productCong j source _ _ (λ xs → refl)
  flatNested (suc m) j source f =
    Haar.integrateCongruent source _ _
      (λ x → trans
        (productCong (m + j) source _ _ (flatHeadAt m j f x))
        (flatNested m j source (λ a b → f (x Vec.∷ a) b)))

  -- Literal full flat field ordering: base horizontal, upper horizontal,
  -- then all vertical bonds including wraparound. The exact partition
  -- is equal to the nested induced effective partition.
  baseCount upperCount verticalCount : Nat
  baseCount = Codec.originalPositiveBondCount (suc n)
  upperCount = Codec.listLength (Torus.elements upperFinite)
  verticalCount = Codec.listLength (Torus.elements verticalFinite)

  flatDensity : ℝ → ℝ → Vec.Vec Link (baseCount + (upperCount + verticalCount)) → ℝ
  flatDensity beta eta = flatTerm baseCount
    (λ b → flatTerm upperCount (λ u v →
      gibbs beta eta (assemble (Codec.decodeOriginalBonds (suc n) b) (decodeFibre u v))))

  actualFlatPartition : Haar.OneLinkProductHaar Link → ℝ → ℝ → ℝ
  actualFlatPartition source beta eta = Haar.productIntegral source (flatDensity beta eta)

  flatEqualsEffective : (source : Haar.OneLinkProductHaar Link) (beta eta : ℝ) →
    actualFlatPartition source beta eta ≡ actualEffectivePartition source beta eta
  flatEqualsEffective source beta eta =
    trans (flatNested baseCount (upperCount + verticalCount) source _)
      (productCong baseCount source _ _ (λ b → flatNested upperCount verticalCount source _))


  -- Retain the literal fifth-direction path, not a product of traces.
  -- The endpoint is computed from the same periodic successor.
  endpoint : Nat → Layer → Layer
  endpoint zero y = y
  endpoint (suc m) y = endpoint m (next y)

  verticalWord : Links → Site → Nat → Layer → Link
  verticalWord U x zero y = Bond.identity group
  verticalWord U x (suc m) y =
    mul (vertical U y x) (verticalWord U x m (next y))

  verticalWordGauge : (U : Links) (g : Gauge) (x : Site) (m : Nat) (y : Layer) →
    verticalWord (transform U g) x m y ≡
    transport (g y x) (verticalWord U x m y) (g (endpoint m y) x)
  verticalWordGauge U g x zero y = Bond.conjugateIdentity group (g y x)
  verticalWordGauge U g x (suc m) y =
    trans (cong (mul (transport (g y x) (vertical U y x) (g (next y) x)))
      (verticalWordGauge U g x m (next y)))
      (Bond.composeGaugeSegments group (g y x) (g (next y) x)
        (g (endpoint m (next y)) x) (vertical U y x)
        (verticalWord U x m (next y)))

  winding : Links → Site → Layer → Link
  winding U x y = verticalWord U x (suc k) y

  -- Explicit closure is kept as a lemma obligation on the actual
  -- cyclic-index successor, not assumed for an arbitrary path length.
  closedWordTrace : (U : Links) (g : Gauge) (x : Site) (m : Nat) (y : Layer) →
    endpoint m y ≡ y →
    Trace.matrixWilsonValue traceData (verticalWord (transform U g) x m y) ≡
    Trace.matrixWilsonValue traceData (verticalWord U x m y)
  closedWordTrace U g x m y closed =
    trans (cong (Trace.matrixWilsonValue traceData) (verticalWordGauge U g x m y))
      (trans (cong (λ z → Trace.matrixWilsonValue traceData
        (transport (g y x) (verticalWord U x m y) (g z x))) closed)
        (Trace.sunTraceConjugationInvariant traceData (g y x) (verticalWord U x m y)))

  -- Lift the partition-only theorem to arbitrary fine marks, including
  -- products, spatially separated Wilson loops and winding words. The
  -- marked source is never identified with a product of its marginals.
  markedDensity : ℝ → ℝ → (Links → ℝ) → Links → ℝ
  markedDensity beta eta mark U = mark U *ℝ gibbs beta eta U

  markedEffective : Haar.OneLinkProductHaar Link → ℝ → ℝ →
    (Links → ℝ) → Horizontal → ℝ
  markedEffective source beta eta mark base =
    fibreHaar source (λ f → markedDensity beta eta mark (assemble base f))

  markedFlat : ℝ → ℝ → (Links → ℝ) →
    Vec.Vec Link (baseCount + (upperCount + verticalCount)) → ℝ
  markedFlat beta eta mark = flatTerm baseCount
    (λ b → flatTerm upperCount (λ u v →
      markedDensity beta eta mark
        (assemble (Codec.decodeOriginalBonds (suc n) b) (decodeFibre u v))))

  markedFlatEqualsEffective : (source : Haar.OneLinkProductHaar Link)
    (beta eta : ℝ) (mark : Links → ℝ) →
    Haar.productIntegral source (markedFlat beta eta mark) ≡
    baseHaar source (markedEffective source beta eta mark)
  markedFlatEqualsEffective source beta eta mark =
    trans (flatNested baseCount (upperCount + verticalCount) source _)
      (productCong baseCount source _ _
        (λ b → flatNested upperCount verticalCount source _))

  mixedMark : Links → ℝ
  mixedMark U = W.realSumMap (Torus.allCyclicIndices (suc k)) (mixedDeficit U)

  horizontalMark : Links → ℝ
  horizontalMark U = W.realSumMap (Torus.allCyclicIndices (suc k))
    (λ y → W.periodicSUNWilsonAction theory traceData n 1ℝ (horizontal U y))

  pairMark : (Links → ℝ) → (Links → ℝ) → Links → ℝ
  pairMark a b U = a U *ℝ b U

  -- These are unnormalized moments of the very same interacting source.
  -- A logarithmic derivative additionally needs differentiation under
  -- integral and positive normalization; no such assumption is hidden.
  mixedFirstMoment : Haar.OneLinkProductHaar Link → ℝ → ℝ → Horizontal → ℝ
  mixedFirstMoment source beta eta = markedEffective source beta eta mixedMark

  mixedSecondMoment : Haar.OneLinkProductHaar Link → ℝ → ℝ → Horizontal → ℝ
  mixedSecondMoment source beta eta =
    markedEffective source beta eta (pairMark mixedMark mixedMark)

  horizontalMixedMoment : Haar.OneLinkProductHaar Link → ℝ → ℝ → Horizontal → ℝ
  horizontalMixedMoment source beta eta =
    markedEffective source beta eta (pairMark horizontalMark mixedMark)

  windingTrace : Site → Layer → Links → ℝ
  windingTrace x y U = Trace.matrixWilsonValue traceData (winding U x y)

  windingMoment : Haar.OneLinkProductHaar Link → ℝ → ℝ → Site → Layer → Horizontal → ℝ
  windingMoment source beta eta x y =
    markedEffective source beta eta (windingTrace x y)


  endpointMatchesWalk : (m : Nat) (y : Layer) → endpoint m y ≡ Cycle.walk m y
  endpointMatchesWalk zero y = refl
  endpointMatchesWalk (suc m) y = endpointMatchesWalk m (next y)

  windingCloses : (y : Layer) → endpoint (suc k) y ≡ y
  windingCloses y = trans (endpointMatchesWalk (suc k) y) (Cycle.fullPeriod y)

  windingTraceGauge : (U : Links) (g : Gauge) (x : Site) (y : Layer) →
    windingTrace x y (transform U g) ≡ windingTrace x y U
  windingTraceGauge U g x y = closedWordTrace U g x (suc k) y (windingCloses y)

  -- Exact marked OS numerator on the actual retained base. No
  -- factorization of the fine density; no assertion of fine cyclicity.
  retain : Links → Horizontal
  retain U = horizontal U Torus.zeroᵢ

  pull : (Horizontal → ℝ) → Links → ℝ
  pull f U = f (retain U)

  retainedReflectedMark : (Horizontal → Horizontal) →
    (Horizontal → ℝ) → (Horizontal → ℝ) → Links → ℝ
  retainedReflectedMark theta f g U = f (theta (retain U)) *ℝ g (retain U)

  retainedReflectedNumerator : Haar.OneLinkProductHaar Link → ℝ → ℝ →
    (Horizontal → Horizontal) → (Horizontal → ℝ) → (Horizontal → ℝ) → ℝ
  retainedReflectedNumerator source beta eta theta f g =
    baseHaar source (markedEffective source beta eta (retainedReflectedMark theta f g))

  retainedReflectedEqualsFine : (source : Haar.OneLinkProductHaar Link)
    (beta eta : ℝ) (theta : Horizontal → Horizontal) (f g : Horizontal → ℝ) →
    Haar.productIntegral source (markedFlat beta eta (retainedReflectedMark theta f g)) ≡
    retainedReflectedNumerator source beta eta theta f g
  retainedReflectedEqualsFine source beta eta theta f g =
    markedFlatEqualsEffective source beta eta (retainedReflectedMark theta f g)

  -- If the original physical time/reflection operator acts layerwise
  -- this is its literal pullback square on every real retained mark.
  layerwise : (Horizontal → Horizontal) → (Vertical → Vertical) → Links → Links
  layerwise baseOp verticalOp U =
    links (λ y → baseOp (horizontal U y)) (verticalOp (vertical U))

  retainLayerwise : (baseOp : Horizontal → Horizontal)
    (verticalOp : Vertical → Vertical) (U : Links) →
    retain (layerwise baseOp verticalOp U) ≡ baseOp (retain U)
  retainLayerwise baseOp verticalOp U = refl

  markLayerwise : (baseOp : Horizontal → Horizontal)
    (verticalOp : Vertical → Vertical) (f : Horizontal → ℝ) (U : Links) →
    pull f (layerwise baseOp verticalOp U) ≡ pull (λ b → f (baseOp b)) U
  markLayerwise baseOp verticalOp f U = refl


  -- Same selected product Haar, strict positivity of the actual
  -- coupled partition follows from the original exponential authority.
  fibreStrictPositive : (source : Haar.OneLinkProductHaar Link)
    (strict : Ordered.OneLinkStrictlyPositiveIntegration source)
    (term : Fibre → ℝ) → (∀ f → 0ℝ <ℝ term f) →
    0ℝ <ℝ fibreHaar source term
  fibreStrictPositive source strict term pos =
    Ordered.productIntegralStrictlyPositive source strict _
      (λ u → Ordered.productIntegralStrictlyPositive source strict _
        (λ v → pos (decodeFibre u v)))

  effectiveDensityPositive : (source : Haar.OneLinkProductHaar Link)
    (strict : Ordered.OneLinkStrictlyPositiveIntegration source)
    (beta eta : ℝ) (base : Horizontal) →
    0ℝ <ℝ actualEffectiveDensity source beta eta base
  effectiveDensityPositive source strict beta eta base =
    fibreStrictPositive source strict _ (λ f →
      Exp.expPositive exponential (-ℝ action beta eta (assemble base f)))

  effectivePartitionPositive : (source : Haar.OneLinkProductHaar Link)
    (strict : Ordered.OneLinkStrictlyPositiveIntegration source)
    (beta eta : ℝ) → 0ℝ <ℝ actualEffectivePartition source beta eta
  effectivePartitionPositive source strict beta eta =
    Ordered.productIntegralStrictlyPositive source strict _
      (λ b → effectiveDensityPositive source strict beta eta
        (Codec.decodeOriginalBonds (suc n) b))

  fibreAdd : (source : Haar.OneLinkProductHaar Link)
    (ordered : Ordered.OneLinkOrderedHaarAlgebra source)
    (f g : Fibre → ℝ) → fibreHaar source (λ x → f x +ℝ g x) ≡
    fibreHaar source f +ℝ fibreHaar source g
  fibreAdd source ordered f g =
    trans (productCong upperCount source _ _ (λ u →
      Ordered.productIntegralAdd source ordered
        (λ v → f (decodeFibre u v)) (λ v → g (decodeFibre u v))))
      (Ordered.productIntegralAdd source ordered _ _)

  fibreScale : (source : Haar.OneLinkProductHaar Link)
    (ordered : Ordered.OneLinkOrderedHaarAlgebra source)
    (s : ℝ) (f : Fibre → ℝ) → fibreHaar source (λ x → s *ℝ f x) ≡
    s *ℝ fibreHaar source f
  fibreScale source ordered s f =
    trans (productCong upperCount source _ _ (λ u →
      Ordered.productIntegralScale source ordered s (λ v → f (decodeFibre u v))))
      (Ordered.productIntegralScale source ordered s _)

  fibreCong : (source : Haar.OneLinkProductHaar Link)
    (f g : Fibre → ℝ) → (∀ x → f x ≡ g x) →
    fibreHaar source f ≡ fibreHaar source g
  fibreCong source f g eq = productCong upperCount source _ _
    (λ u → productCong verticalCount source _ _ (λ v → eq (decodeFibre u v)))

  markedUnit : (source : Haar.OneLinkProductHaar Link) (beta eta : ℝ)
    (base : Horizontal) →
    markedEffective source beta eta (λ _ → 1ℝ) base ≡
    actualEffectiveDensity source beta eta base
  markedUnit source beta eta base = fibreCong source _ _
    (λ f → trans (RealAnalysisAxioms.*-comm 1ℝ (gibbs beta eta (assemble base f)))
      (mulOneʳ (gibbs beta eta (assemble base f))))

  markedAdd : (source : Haar.OneLinkProductHaar Link)
    (ordered : Ordered.OneLinkOrderedHaarAlgebra source)
    (beta eta : ℝ) (base : Horizontal) (f g : Links → ℝ) →
    markedEffective source beta eta (λ U → f U +ℝ g U) base ≡
    markedEffective source beta eta f base +ℝ markedEffective source beta eta g base
  markedAdd source ordered beta eta base f g =
    trans (fibreCong source _ _ (λ x →
      RealAnalysisAxioms.*-distribʳ-+ (f (assemble base x)) (g (assemble base x))
        (gibbs beta eta (assemble base x))))
      (fibreAdd source ordered _ _)

  markedScale : (source : Haar.OneLinkProductHaar Link)
    (ordered : Ordered.OneLinkOrderedHaarAlgebra source)
    (beta eta s : ℝ) (base : Horizontal) (f : Links → ℝ) →
    markedEffective source beta eta (λ U → s *ℝ f U) base ≡
    s *ℝ markedEffective source beta eta f base
  markedScale source ordered beta eta s base f =
    trans (fibreCong source _ _ (λ x →
      *-assoc s (f (assemble base x)) (gibbs beta eta (assemble base x))))
      (fibreScale source ordered s _)

  -- Actual affine marked partition on the full interacting fibre.
  affineMarked : Haar.OneLinkProductHaar Link → ℝ → ℝ → Horizontal →
    (Links → ℝ) → (Links → ℝ) → ℝ → ℝ → ℝ
  affineMarked source beta eta base f g s t =
    markedEffective source beta eta
      (λ U → (1ℝ +ℝ s *ℝ f U) *ℝ (1ℝ +ℝ t *ℝ g U)) base

  affinePolynomial : (source : Haar.OneLinkProductHaar Link)
    (ordered : Ordered.OneLinkOrderedHaarAlgebra source)
    (beta eta : ℝ) (base : Horizontal) (f g : Links → ℝ) (s t : ℝ) →
    affineMarked source beta eta base f g s t ≡
    (actualEffectiveDensity source beta eta base +ℝ s *ℝ markedEffective source beta eta f base)
    +ℝ (t *ℝ markedEffective source beta eta g base
      +ℝ (s *ℝ t) *ℝ markedEffective source beta eta (pairMark f g) base)
  affinePolynomial source ordered beta eta base f g s t =
    trans (fibreCong source _ _ (λ x → cong (λ m → m *ℝ gibbs beta eta (assemble base x))
      (Affine.affineFactorExpansion s t (f (assemble base x)) (g (assemble base x)))))
      (trans (markedAdd source ordered beta eta base _ _)
        (cong₂ _+ℝ_
          (trans (markedAdd source ordered beta eta base _ _)
            (cong₂ _+ℝ_ (markedUnit source beta eta base)
              (markedScale source ordered beta eta s base f)))
          (trans (markedAdd source ordered beta eta base _ _)
            (cong₂ _+ℝ_ (markedScale source ordered beta eta t base g)
              (markedScale source ordered beta eta (s *ℝ t) base (pairMark f g))))))

  normalizedMoment : Haar.OneLinkProductHaar Link → ℝ → ℝ → Horizontal →
    (Links → ℝ) → ℝ
  normalizedMoment source beta eta base f =
    markedEffective source beta eta f base /ℝ actualEffectiveDensity source beta eta base

  actualMomentAlgebra : Haar.OneLinkProductHaar Link → ℝ → ℝ → Horizontal →
    Cumulant.TwoSourceMomentAlgebra (Links → ℝ) ℝ
  actualMomentAlgebra source beta eta base = record
    { subtract = _-ℝ_
    ; multiply = _*ℝ_
    ; productObservable = pairMark
    ; expectation = normalizedMoment source beta eta base
    }

  connectedMoment : Haar.OneLinkProductHaar Link → ℝ → ℝ → Horizontal →
    (Links → ℝ) → (Links → ℝ) → ℝ
  connectedMoment source beta eta base =
    Cumulant.connectedCovariance (actualMomentAlgebra source beta eta base)

  -- Exact affine coefficients are now actual integrated quantities.
  -- Exponential source differentiation and log quotient rules on the
  -- continuous Haar test class remain analytic, not refl assertions.
