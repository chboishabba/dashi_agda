module DASHI.Physics.YangMills.KKWilsonSharedPeriodicFibreExact where

-- Literal periodic 4D base times a cyclic fifth coordinate. Original
-- SU(N) matrix group, original four-dimensional Wilson action and
-- original positive bond steps. Unlike independent P0.39 square slabs,
-- vertical links are shared by all mixed plaquettes incident on them.
-- No temporal gauge fixing removes the cyclic vertical holonomy.
-- Wilson, Haar, Kaluza/Klein, Balaban retain source attribution.
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans)
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; -ℝ_)
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as W
import DASHI.Physics.YangMills.YMClaySUNPeriodicWilsonDensityCoreExact as Density
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanClayT2PeriodicBlockPolymerCarrierExact as P
import DASHI.Physics.YangMills.BalabanClayT2PeriodicAdjacencyBFSExact as Adj
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicOrientedLinkCovarianceExact as Cov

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
