module DASHI.Physics.YangMills.BalabanP33EffectiveSchurGapStepExact where

------------------------------------------------------------------------
-- PRIMARY SOURCES
--
-- Volker Bach, Thomas Chen, Jürg Fröhlich and Israel Michael Sigal,
-- "Smooth Feshbach Map and Operator-Theoretic Renormalization Group
-- Methods", Journal of Functional Analysis 203 (2003), 44--92.
-- DOI: 10.1016/S0022-1236(03)00057-0.
--
-- Roger A. Horn and Charles R. Johnson,
-- "Matrix Analysis", second edition, Cambridge University Press, 2012.
-- DOI: 10.1017/CBO9781139020411.
--
-- Tadeusz Bałaban,
-- "Propagators and Renormalization Transformations for Lattice Gauge
-- Theories. II", Communications in Mathematical Physics 96 (1984), 223--250.
-- DOI: 10.1007/BF01240221.
--
-- DASHI CONTRIBUTION
--
-- Formalize the exact signed bookkeeping for one Hessian RG/Feshbach step.
-- The effective coarse quadratic contribution is represented literally as
--
--   retained - SchurFeedback + effectiveRemainder.
--
-- A retained lower floor, an upper bound on the positive Schur feedback, and
-- a signed lower bound on the remainder imply
--
--   retainedFloor - couplingLoss - remainderLoss
--     <= retained - SchurFeedback + effectiveRemainder.
--
-- The coarse--fine coupling loss and the residual effective-action loss remain
-- separate named quantities.  They are combined only when constructing the
-- exact GapTransferStep consumed by the terminal pullback chain:
--
--   coarse <= 2*fine + couplingLoss + remainderLoss
--   ------------------------------------------------
--   (coarse-couplingLoss-remainderLoss)/2 <= fine.
--
-- No physical RG estimate is asserted here.  A later producer must derive the
-- retained floor, coupling bound, norm-rescaling factor and signed remainder
-- estimate from the repository's actual block map and effective action.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Rational.Base as ℚ using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; NonNegative)
import Data.Rational.Properties as ℚP
import Data.Rational.Tactic.RingSolver as ℚRing
open import Relation.Binary.PropositionalEquality using (subst; sym)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanP33TerminalScaleGapPullbackExact as Pullback

------------------------------------------------------------------------
-- Signed Schur-complement lower bookkeeping.
------------------------------------------------------------------------

effectiveSchurQuadratic : ℚ → ℚ → ℚ → ℚ
effectiveSchurQuadratic retained feedback remainder =
  retained - feedback + remainder

effectiveSchurLower :
  ∀ retainedFloor retained feedback feedbackUpper remainder remainderLoss →
  retainedFloor ≤ retained →
  feedback ≤ feedbackUpper →
  - remainderLoss ≤ remainder →
  retainedFloor - feedbackUpper - remainderLoss
  ≤ effectiveSchurQuadratic retained feedback remainder
effectiveSchurLower
    retainedFloor retained feedback feedbackUpper remainder remainderLoss
    retainedLower feedbackUpperBound remainderLower =
  let
    negativeFeedbackLower : - feedbackUpper ≤ - feedback
    negativeFeedbackLower = ℚP.neg-antimono-≤ feedbackUpperBound

    retainedMinusFeedbackLower :
      retainedFloor + (- feedbackUpper)
      ≤ retained + (- feedback)
    retainedMinusFeedbackLower =
      ℚP.+-mono-≤ retainedLower negativeFeedbackLower

    withRemainderLower :
      (retainedFloor + (- feedbackUpper)) + (- remainderLoss)
      ≤ (retained + (- feedback)) + remainder
    withRemainderLower =
      ℚP.+-mono-≤ retainedMinusFeedbackLower remainderLower
  in
  subst
    (λ lower →
      lower ≤ effectiveSchurQuadratic retained feedback remainder)
    (ℚRing.solve-∀ retainedFloor feedbackUpper remainderLoss)
    (subst
      (λ upper →
        (retainedFloor + (- feedbackUpper)) + (- remainderLoss)
        ≤ upper)
      (ℚRing.solve-∀ retained feedback remainder)
      withRemainderLower)

------------------------------------------------------------------------
-- Keep the two analytic losses separate until the transfer step is formed.
------------------------------------------------------------------------

totalRGStepLoss : ℚ → ℚ → ℚ
totalRGStepLoss couplingLoss remainderLoss =
  couplingLoss + remainderLoss

record SplitRGGapStep
    (fine coarse couplingLoss remainderLoss : ℚ) : Set where
  field
    coarseControlledByFineWithSplitLoss :
      coarse ≤
        Pullback.two * fine + couplingLoss + remainderLoss

open SplitRGGapStep public

splitStepAsGapTransferStep :
  ∀ {fine coarse couplingLoss remainderLoss} →
  SplitRGGapStep fine coarse couplingLoss remainderLoss →
  Pullback.GapTransferStep
    fine coarse (totalRGStepLoss couplingLoss remainderLoss)
splitStepAsGapTransferStep
    {fine} {coarse} {couplingLoss} {remainderLoss} split =
  record
    { Pullback.GapTransferStep.coarseControlledByFine =
        subst
          (λ upper →
            coarse ≤ upper)
          (ℚRing.solve-∀ fine couplingLoss remainderLoss)
          (coarseControlledByFineWithSplitLoss split)
    }

splitOneStepPullbackLower :
  ∀ {fine coarse couplingLoss remainderLoss} →
  SplitRGGapStep fine coarse couplingLoss remainderLoss →
  Pullback.half
    * (coarse - couplingLoss - remainderLoss)
  ≤ fine
splitOneStepPullbackLower
    {fine} {coarse} {couplingLoss} {remainderLoss} split =
  let
    combined :
      Pullback.half
        * (coarse - totalRGStepLoss couplingLoss remainderLoss)
      ≤ fine
    combined =
      Pullback.oneStepPullbackLower
        (splitStepAsGapTransferStep split)
  in
  subst
    (λ lower → lower ≤ fine)
    (ℚRing.solve-∀ coarse couplingLoss remainderLoss)
    combined

splitPullbackArgumentExact :
  ∀ coarse couplingLoss remainderLoss →
  Pullback.half
    * (coarse - totalRGStepLoss couplingLoss remainderLoss)
  ≡ Pullback.half
    * (coarse - couplingLoss - remainderLoss)
splitPullbackArgumentExact = ℚRing.solve-∀

------------------------------------------------------------------------
-- A quantitative local producer can feed the abstract split step directly.
------------------------------------------------------------------------

splitStepFromCoarseEstimate :
  ∀ fine coarse couplingLoss remainderLoss →
  coarse ≤ Pullback.two * fine + couplingLoss + remainderLoss →
  SplitRGGapStep fine coarse couplingLoss remainderLoss
splitStepFromCoarseEstimate
    fine coarse couplingLoss remainderLoss estimate =
  record
    { coarseControlledByFineWithSplitLoss = estimate }

schurSignedLowerBookkeepingLevel : ProofLevel
schurSignedLowerBookkeepingLevel = machineChecked

coarseFineSplitGapStepLevel : ProofLevel
coarseFineSplitGapStepLevel = machineChecked

physicalEffectiveActionSecondDerivativeLevel : ProofLevel
physicalEffectiveActionSecondDerivativeLevel = conditional

physicalCoarseFineCouplingLossLevel : ProofLevel
physicalCoarseFineCouplingLossLevel = conditional

physicalEffectiveRemainderLossLevel : ProofLevel
physicalEffectiveRemainderLossLevel = conditional


------------------------------------------------------------------------
-- Physical slab, conditional-variance pullback at ONE physical scale.
-- The ordinary-math proof uses the actual positive Wilson transfer and
-- its stationary two-boundary law.  No exact Markov lumpability assumed.
-- p,r are the orthogonal retained and residual squared norms of f.
-- e is its actual Dirichlet energy, not an auxiliary heat-bath energy.
-- k*r <= 2*e comes from conditional residual forgetting;
-- d*p <= 2*(e+r) comes from the compressed coarse gap and positivity.
-- The following denominator-cleared bound admits rational envelopes on
-- real forms; this arithmetic alone does not prove either source bound.
------------------------------------------------------------------------

scaleNonnegativeLeft : ∀ {x y} c → 0ℚ ≤ c → x ≤ y →
  c * x ≤ c * y
scaleNonnegativeLeft {x} {y} c cn xy =
  let
    instance
      cNN : NonNegative c
      cNN = ℚ.nonNegative cn
    scaled : x * c ≤ y * c
    scaled = ℚP.*-monoʳ-≤-nonNeg c xy
  in subst (λ lower → lower ≤ c * y) (ℚRing.solve-∀ x c)
       (subst (λ upper → x * c ≤ upper) (ℚRing.solve-∀ y c) scaled)

physicalCoarseResidualEnergyBound :
  ∀ k d p r e →
  0ℚ ≤ k → 0ℚ ≤ d →
  k * r ≤ Pullback.two * e →
  d * p ≤ Pullback.two * (e + r) →
  (k * d) * (p + r) ≤
    (Pullback.two * k + Pullback.two * d
      + Pullback.two * Pullback.two) * e
physicalCoarseResidualEnergyBound k d p r e kn dn residual coarse =
  let
    a : k * (d * p) ≤ k * (Pullback.two * (e + r))
    a = scaleNonnegativeLeft k kn coarse
    b : d * (k * r) ≤ d * (Pullback.two * e)
    b = scaleNonnegativeLeft d dn residual
    sumBound : k * (d * p) + d * (k * r) ≤
      k * (Pullback.two * (e + r)) + d * (Pullback.two * e)
    sumBound = ℚP.+-mono-≤ a b
    middle : (k * d) * (p + r) ≤
      (Pullback.two * k + Pullback.two * d) * e
        + Pullback.two * (k * r)
    middle = subst
      (λ lower → lower ≤ (Pullback.two * k + Pullback.two * d) * e
        + Pullback.two * (k * r))
      (ℚRing.solve-∀ k d p r)
      (subst
        (λ upper → k * (d * p) + d * (k * r) ≤ upper)
        (ℚRing.solve-∀ k d e r)
        sumBound)
    twoNN : 0ℚ ≤ Pullback.two
    twoNN = ℚP.nonNegative⁻¹ Pullback.two
    tailBound : (Pullback.two * k + Pullback.two * d) * e
        + Pullback.two * (k * r) ≤
      (Pullback.two * k + Pullback.two * d) * e
        + Pullback.two * (Pullback.two * e)
    tailBound = ℚP.+-mono-≤ ℚP.≤-refl
      (scaleNonnegativeLeft Pullback.two twoNN residual)
  in ℚP.≤-trans middle
    (subst
      (λ upper → (Pullback.two * k + Pullback.two * d) * e
        + Pullback.two * (k * r) ≤ upper)
      (ℚRing.solve-∀ k d e) tailBound)


------------------------------------------------------------------------
-- Same physical slab power amplification: denominator-cleared scalar
-- inequality, one count = one physical microscopic time step, NOT RG depth.
-- Real operator inverse monotonicity and actual Wilson source are separate.
------------------------------------------------------------------------

slabPowerCount : Nat → ℚ
slabPowerCount zero = 1ℚ
slabPowerCount (suc n) = slabPowerCount n + 1ℚ

slabPowerDeficit : Nat → ℚ → ℚ
slabPowerDeficit zero x = x
slabPowerDeficit (suc n) x =
  x + (1ℚ - x) * slabPowerDeficit n x

slabPowerDeficitNN : ∀ n x → 0ℚ ≤ x → x ≤ 1ℚ →
  0ℚ ≤ slabPowerDeficit n x
slabPowerDeficitNN zero x xn xu = xn
slabPowerDeficitNN (suc n) x xn xu =
  let
    scaled : (1ℚ - x) * 0ℚ ≤ (1ℚ - x) * slabPowerDeficit n x
    scaled = scaleNonnegativeLeft (1ℚ - x)
      (Pullback.differenceNonnegative xu)
      (slabPowerDeficitNN n x xn xu)
    term : 0ℚ ≤ (1ℚ - x) * slabPowerDeficit n x
    term = subst (λ lower → lower ≤ (1ℚ - x) * slabPowerDeficit n x)
      (ℚRing.solve-∀ x) scaled
  in subst (λ lower → lower ≤ slabPowerDeficit (suc n) x)
       (ℚP.+-identityˡ 0ℚ) (ℚP.+-mono-≤ xn term)

slabPowerAmplificationStep : ∀ n x t →
  0ℚ ≤ x → x ≤ 1ℚ → 0ℚ ≤ t →
  n * x ≤ (1ℚ + (n - 1ℚ) * x) * t →
  (n + 1ℚ) * x ≤ (1ℚ + n * x) * (x + (1ℚ - x) * t)
slabPowerAmplificationStep n x t xn xu tn prior =
  let
    xt : 0ℚ ≤ x * t
    xt = subst (λ lower → lower ≤ x * t)
      (ℚRing.solve-∀ x) (scaleNonnegativeLeft x xn tn)
    extended : n * x ≤ (1ℚ + n * x) * t
    extended = subst (λ lower → lower ≤ (1ℚ + n * x) * t)
      (ℚRing.solve-∀ n x)
      (subst (λ upper → n * x + 0ℚ ≤ upper)
        (ℚRing.solve-∀ n x t) (ℚP.+-mono-≤ prior xt))
    scaled : (1ℚ - x) * (n * x) ≤ (1ℚ - x) * ((1ℚ + n * x) * t)
    scaled = scaleNonnegativeLeft (1ℚ - x)
      (Pullback.differenceNonnegative xu) extended
    summed :
      (1ℚ - x) * (n * x) + (1ℚ + n * x) * x
      ≤ (1ℚ - x) * ((1ℚ + n * x) * t) + (1ℚ + n * x) * x
    summed = ℚP.+-mono-≤ scaled ℚP.≤-refl
  in subst (λ lower → lower ≤ (1ℚ + n * x) * (x + (1ℚ - x) * t))
       (ℚRing.solve-∀ n x)
       (subst
         (λ upper → (1ℚ - x) * (n * x) + (1ℚ + n * x) * x ≤ upper)
         (ℚRing.solve-∀ n x t) summed)

slabPowerAmplification : ∀ n x → 0ℚ ≤ x → x ≤ 1ℚ →
  slabPowerCount n * x
  ≤ (1ℚ + (slabPowerCount n - 1ℚ) * x) * slabPowerDeficit n x
slabPowerAmplification zero x xn xu =
  subst (λ upper → 1ℚ * x ≤ upper) (ℚRing.solve-∀ x) ℚP.≤-refl
slabPowerAmplification (suc n) x xn xu =
  subst (λ upper → slabPowerCount (suc n) * x ≤ upper)
    (ℚRing.solve-∀ (slabPowerCount n) x (slabPowerDeficit n x))
    (slabPowerAmplificationStep (slabPowerCount n) x (slabPowerDeficit n x)
      xn xu (slabPowerDeficitNN n x xn xu)
      (slabPowerAmplification n x xn xu))


------------------------------------------------------------------------
-- Collective temporal channel: two-term Cauchy-Schwarz slack.
-- x = norm(f-Pf), y = sqrt(conditional output variance), s² = H.
-- This exact scalar identity is used only with separately proved real
-- stationary/input and conditional/output form bounds (physical slab §11).
------------------------------------------------------------------------

collectiveTemporalCauchySlack : ∀ s x y →
  (1ℚ + s * s) * (x * x + y * y) - (x + s * y) * (x + s * y)
  ≡ (s * x - y) * (s * x - y)
collectiveTemporalCauchySlack = ℚRing.solve-∀


------------------------------------------------------------------------
-- Retained finite physical window (P.15). Denominator-cleared part only.
-- p = ||E f||², low = ||Pi_low E f||², w = retained window quadratic form.
-- nPlus is the real/rational envelope of N+1 for ONE physical observation
-- window (not UV blocking depth). The spectral projection and actual
-- two-boundary form estimates are separate analytic obligations.
------------------------------------------------------------------------

physicalRetainedWindowLower :
  ∀ k nPlus p low w →
  0ℚ ≤ nPlus →
  k * p ≤ Pullback.two * low →
  nPlus * low ≤ Pullback.two * w →
  (k * nPlus) * p ≤ (Pullback.two * Pullback.two) * w
physicalRetainedWindowLower k nPlus p low w nn overlap window =
  let
    a : nPlus * (k * p) ≤ nPlus * (Pullback.two * low)
    a = scaleNonnegativeLeft nPlus nn overlap
    a' : (k * nPlus) * p ≤ Pullback.two * (nPlus * low)
    a' = subst
      (λ lower → lower ≤ Pullback.two * (nPlus * low))
      (ℚRing.solve-∀ nPlus k p)
      (subst
        (λ upper → nPlus * (k * p) ≤ upper)
        (ℚRing.solve-∀ nPlus low) a)
    b : Pullback.two * (nPlus * low) ≤ Pullback.two * (Pullback.two * w)
    b = scaleNonnegativeLeft Pullback.two
      (ℚP.nonNegative⁻¹ Pullback.two) window
    b' : Pullback.two * (nPlus * low) ≤ (Pullback.two * Pullback.two) * w
    b' = subst
      (λ upper → Pullback.two * (nPlus * low) ≤ upper)
      (ℚRing.solve-∀ w) b
  in ℚP.≤-trans a' b'

-- Written scalar proof, pending exact-head Agda acceptance. No physical
-- retained window bound, uniform residual floor, or continuum claim here.


------------------------------------------------------------------------
-- P.18 same-period relative spectral geometry.
-- w is the nonnegative weighted matrix entry on the reference split.
-- ratio = lambda_j / lambda_i for positive transfer eigenvalues; zero
-- eigenvalues are handled separately by positive blank arcs.
-- The actual reflected matrix element and its normalization are paid by
-- the original periodic source, not by this scalar proof.
------------------------------------------------------------------------

relativePower : ℚ → Nat → ℚ
relativePower x zero = 1ℚ
relativePower x (suc k) = x * relativePower x k

relativePowerNonnegative : ∀ x k → 0ℚ ≤ x → 0ℚ ≤ relativePower x k
relativePowerNonnegative x zero xn = ℚP.nonNegative⁻¹ 1ℚ
relativePowerNonnegative x (suc k) xn =
  let
    instance
      xNN : NonNegative x
      xNN = ℚ.nonNegative xn
      pNN : NonNegative (relativePower x k)
      pNN = ℚ.nonNegative (relativePowerNonnegative x k xn)
    productNN : NonNegative (x * relativePower x k)
    productNN = ℚP.nonNeg*nonNeg⇒nonNeg x (relativePower x k)
  in ℚP.nonNegative⁻¹ (x * relativePower x k)

relativePowerMonotone : ∀ x q k →
  0ℚ ≤ x → 0ℚ ≤ q → x ≤ q →
  relativePower x k ≤ relativePower q k
relativePowerMonotone x q zero xn qn xq = ℚP.≤-refl
relativePowerMonotone x q (suc k) xn qn xq =
  let
    a : x * relativePower x k ≤ x * relativePower q k
    a = scaleNonnegativeLeft x xn (relativePowerMonotone x q k xn qn xq)
    b : relativePower q k * x ≤ relativePower q k * q
    b = scaleNonnegativeLeft (relativePower q k)
          (relativePowerNonnegative q k qn) xq
    b' : x * relativePower q k ≤ q * relativePower q k
    b' = subst (λ upper → x * relativePower q k ≤ upper)
      (ℚP.*-comm (relativePower q k) q)
      (subst (λ lower → lower ≤ relativePower q k * q)
        (ℚP.*-comm (relativePower q k) x) b)
  in ℚP.≤-trans a b'

samePeriodRelativeHardWeight : ∀ w x q k →
  0ℚ ≤ w → 0ℚ ≤ x → 0ℚ ≤ q → x ≤ q →
  w * relativePower x k ≤ w * relativePower q k
samePeriodRelativeHardWeight w x q k wn xn qn xq =
  scaleNonnegativeLeft w wn (relativePowerMonotone x q k xn qn xq)

samePeriodSignedDecrement : ∀ w x →
  w - w * x ≡ w * (1ℚ - x)
samePeriodSignedDecrement = ℚRing.solve-∀

-- Rational scalar controls only. No physical gap, real spectral theorem,
-- or kernel acceptance asserted.


------------------------------------------------------------------------
-- P.20 actual bridge-cube energy localization: scalar budget only.
-- The analytic source uses conditional projection onto the full frozen
-- exterior of an original Wilson cube. B is its actual conditional
-- mean upper bound, C a pointwise cap, e the exterior projection loss,
-- and d the actual physical transfer defect. No vacuum-only tail
-- estimate is used as a bound on a normalized excitation.
------------------------------------------------------------------------

spectralCubeWeightedUpper :
  ∀ w b r B C e d n →
  0ℚ ≤ C →
  w ≤ Pullback.two * (b + r) →
  b ≤ B * n →
  r ≤ C * e →
  e ≤ Pullback.two * (d * n) →
  w ≤ Pullback.two * (B * n)
        + (Pullback.two * Pullback.two) * (C * (d * n))
spectralCubeWeightedUpper w b r B C e d n Cnn wb bb rb eb =
  let
    rr : r ≤ C * (Pullback.two * (d * n))
    rr = ℚP.≤-trans rb (scaleNonnegativeLeft C Cnn eb)
    total : w ≤ Pullback.two * (B * n + C * (Pullback.two * (d * n)))
    total = ℚP.≤-trans wb
      (scaleNonnegativeLeft Pullback.two
        (ℚP.nonNegative⁻¹ Pullback.two) (ℚP.+-mono-≤ bb rr))
  in subst
    (λ upper → w ≤ upper)
    (ℚRing.solve-∀ B C d n) total

-- Open four-cube incidence polynomial identities. The natural counts
-- and actual tree/temporal peeling are established in the source proof;
-- these are only denominator-free exact arithmetic checks.
cubeTreePeelDifference : ∀ R →
  ((Pullback.two * Pullback.two) * (R - 1ℚ) * R * R * R - (R * R * R * R - 1ℚ))
    - (Pullback.two + 1ℚ) * (R - 1ℚ) * (R - 1ℚ) * R * R
  ≡ Pullback.two * R * R * R - (Pullback.two + 1ℚ) * R * R + 1ℚ
cubeTreePeelDifference = ℚRing.solve-∀

cubeBoundaryToInterior : ∀ R →
  (R - 1ℚ) * ((Pullback.two * Pullback.two * Pullback.two * (Pullback.two + 1ℚ)) * (R - 1ℚ) * R * R)
  ≡ (Pullback.two * Pullback.two) * ((Pullback.two * (Pullback.two + 1ℚ)) * (R - 1ℚ) * (R - 1ℚ) * R * R)
cubeBoundaryToInterior = ℚRing.solve-∀

-- No continuum, physical mass gap or Agda replay claim.

------------------------------------------------------------------------
-- P.21 boundary surface and two-ended spectral predictor.
-- Rational scalar identities only. The actual Wilson conditional-density
-- comparison, spectral calculus and low-band visibility remain analytic.
------------------------------------------------------------------------

cubePeriodicWrapPlaquettes : ∀ R →
  (Pullback.two + 1ℚ) * Pullback.two * R * R * R * R
    - (Pullback.two + 1ℚ) * Pullback.two * (R - 1ℚ) * (R - 1ℚ) * R * R
  ≡ (Pullback.two + 1ℚ) * Pullback.two * (Pullback.two * R - 1ℚ) * R * R
cubePeriodicWrapPlaquettes = ℚRing.solve-∀

cubeComparisonSurfaceCount : ∀ R →
  (Pullback.two * Pullback.two * Pullback.two * (Pullback.two + 1ℚ)) * (R - 1ℚ) * R * R
    + (Pullback.two + 1ℚ) * Pullback.two * (Pullback.two * R - 1ℚ) * R * R
  ≡ (Pullback.two + 1ℚ) * Pullback.two * ((Pullback.two + 1ℚ) * Pullback.two * R - (Pullback.two + Pullback.two + 1ℚ)) * R * R
cubeComparisonSurfaceCount = ℚRing.solve-∀

surfaceCutExponentUpper : ∀ cost loss →
  cost ≤ loss → cost - Pullback.two * loss ≤ - loss
surfaceCutExponentUpper cost loss budget =
  let
    step : cost + (- (Pullback.two * loss)) ≤ loss + (- (Pullback.two * loss))
    step = ℚP.+-mono-≤ budget ℚP.≤-refl
  in subst (λ upper → cost - Pullback.two * loss ≤ upper)
       (ℚRing.solve-∀ loss)
       (subst (λ lower → lower ≤ loss + (- (Pullback.two * loss)))
         (ℚRing.solve-∀ cost loss) step)

twoBoundaryDen : ℚ → ℚ → ℚ
twoBoundaryDen u v = 1ℚ - u * u * v * v

twoBoundaryLeftNumerator : ℚ → ℚ → ℚ
twoBoundaryLeftNumerator u v = u * (1ℚ - v * v)

twoBoundaryRightNumerator : ℚ → ℚ → ℚ
twoBoundaryRightNumerator u v = v * (1ℚ - u * u)

twoBoundaryNormalLeft : ∀ u v →
  twoBoundaryLeftNumerator u v + u * v * twoBoundaryRightNumerator u v
  ≡ u * twoBoundaryDen u v
twoBoundaryNormalLeft = ℚRing.solve-∀

twoBoundaryNormalRight : ∀ u v →
  twoBoundaryRightNumerator u v + u * v * twoBoundaryLeftNumerator u v
  ≡ v * twoBoundaryDen u v
twoBoundaryNormalRight = ℚRing.solve-∀

twoBoundaryLossNumerator : ∀ u v →
  twoBoundaryDen u v - (u * twoBoundaryLeftNumerator u v
                       + v * twoBoundaryRightNumerator u v)
  ≡ (1ℚ - u * u) * (1ℚ - v * v)
twoBoundaryLossNumerator = ℚRing.solve-∀

-- No positive physical margin or kernel acceptance is asserted here.

------------------------------------------------------------------------
-- P.22: BBLR, One Cube Estimate Implies the Yang–Mills Mass Gap, v7
-- (Bhattacharjee, Bhattacharya, Lockwood, Romanov, 2026),
-- Definition 99 and Theorems 100–101, 114. DOI archive
-- 10.5281/zenodo.23992883; release 0dd5192d35e17002836d6b2eda9680e599c5e013.
-- DASHI: weighted exterior-loss optimization and direct scalar weld.
-- No BP, conditional fibre estimate, physical gap or kernel promotion.
------------------------------------------------------------------------

cubeWeightedSplitSlack : ∀ d x y →
  d * ((y - x) * (y - x))
    - (1ℚ - d) * d * (y * y)
    + (1ℚ - d) * (x * x)
  ≡ (d * y - x) * (d * y - x)
cubeWeightedSplitSlack = ℚRing.solve-∀

-- Division-free identity for the choice delta=2 eta²/(q+2 eta²).
cubeSquaredLeakageBudget : ∀ q eta →
  (q + Pullback.two * eta * eta) * q
    - (Pullback.two * eta * eta) * q
  ≡ q * q
cubeSquaredLeakageBudget = ℚRing.solve-∀

-- Reuse the existing nonnegative scaling lemma. Coarse variance lower
-- is wc*p<=coarse; fine joint split is r*a+c*coarse<=fine.
-- A chosen common floor w must be <=r and <=c*wc.
cubeJointSplitPullback :
  ∀ w r c wc a p coarse fine →
  0ℚ ≤ a → 0ℚ ≤ p → 0ℚ ≤ c →
  w ≤ r → w ≤ c * wc →
  wc * p ≤ coarse →
  r * a + c * coarse ≤ fine →
  w * (a + p) ≤ fine
cubeJointSplitPullback w r c wc a p coarse fine an pn cn wr ww cp joint =
  let
    ra : w * a ≤ r * a
    ra = subst (λ upper → w * a ≤ upper)
           (ℚP.*-comm a r)
           (subst (λ lower → lower ≤ a * r)
             (ℚP.*-comm a w) (scaleNonnegativeLeft a an wr))
    wp : w * p ≤ c * (wc * p)
    wp = subst (λ upper → w * p ≤ upper)
           (ℚRing.solve-∀ p c wc)
           (subst (λ lower → lower ≤ p * (c * wc))
             (ℚP.*-comm p w) (scaleNonnegativeLeft p pn ww))
    cc : w * p ≤ c * coarse
    cc = ℚP.≤-trans wp (scaleNonnegativeLeft c cn cp)
    joined : w * a + w * p ≤ r * a + c * coarse
    joined = ℚP.+-mono-≤ ra cc
  in ℚP.≤-trans
       (subst (λ lower → lower ≤ r * a + c * coarse)
         (sym (ℚRing.solve-∀ w a p)) joined)
       joint

-- End P.22 scalar bodies; exact-head Agda acceptance pending.

------------------------------------------------------------------------
-- P.23: normalized conditional-pair overlap and retained-window weld.
-- t = fixed positive square-root likelihood threshold, risk = actual
-- normalized-state weighted tail (NOT unweighted defect probability).
-- Ordinary Hellinger/data augmentation and original Wilson source proofs
-- in YMClayTerminalConditionalPairOverlap20261207.md. Scalar only.
------------------------------------------------------------------------

pairRiskVisibilityLower :
  ∀ t p r d risk →
  t * r ≤ d + Pullback.two * t * risk →
  t * (p + r) - d - Pullback.two * t * risk ≤ t * p
pairRiskVisibilityLower t p r d risk bound =
  let
    step :
      t * r + (t * p - d - Pullback.two * t * risk)
      ≤ (d + Pullback.two * t * risk)
          + (t * p - d - Pullback.two * t * risk)
    step = ℚP.+-mono-≤ bound ℚP.≤-refl
  in subst
       (λ upper → t * (p + r) - d - Pullback.two * t * risk ≤ upper)
       (ℚRing.solve-∀ t p d risk)
       (subst
         (λ lower → lower ≤ (d + Pullback.two * t * risk)
             + (t * p - d - Pullback.two * t * risk))
         (ℚRing.solve-∀ t p r d risk) step)

pairRiskRetainedWindowBudget :
  ∀ t w p r d risk M →
  0ℚ ≤ t → 0ℚ ≤ w →
  t * r ≤ d + Pullback.two * t * risk →
  w * p ≤ M * (p + r) →
  (t * w) * (p + r)
  ≤ w * d + Pullback.two * t * w * risk + t * M * (p + r)
pairRiskRetainedWindowBudget t w p r d risk M tn wn residual window =
  let
    rr : w * (t * r) ≤ w * (d + Pullback.two * t * risk)
    rr = scaleNonnegativeLeft w wn residual
    pp : t * (w * p) ≤ t * (M * (p + r))
    pp = scaleNonnegativeLeft t tn window
    joined :
      w * (t * r) + t * (w * p)
      ≤ w * (d + Pullback.two * t * risk) + t * (M * (p + r))
    joined = ℚP.+-mono-≤ rr pp
  in subst
       (λ upper → (t * w) * (p + r) ≤ upper)
       (ℚRing.solve-∀ w d t risk M p r)
       (subst
         (λ lower → lower ≤ w * (d + Pullback.two * t * risk)
             + t * (M * (p + r)))
         (ℚRing.solve-∀ t w p r) joined)

-- Written rational proofs; actual tuned overlap and window constants
-- and exact-head kernel acceptance remain open.

------------------------------------------------------------------------
-- P.24: literal separator-closure refresh comparison and positive
-- second spectral decrement. Existing joint split receiver reused.
-- Analytic conditional product / incidence proof in
-- YMClayTerminalSeparatorRefreshRelativeMoment20261207.md.
------------------------------------------------------------------------

separatorJointRefreshBound :
  ∀ fine modified fibre exterior retained →
  modified ≤ fine →
  modified ≡ fibre + exterior →
  retained ≤ exterior →
  fibre + retained ≤ fine
separatorJointRefreshBound fine modified fibre exterior retained mf split re =
  ℚP.≤-trans
    (subst (λ upper → fibre + retained ≤ upper)
      (sym split) (ℚP.+-mono-≤ ℚP.≤-refl re))
    mf

separatorWidthSlack : ∀ n h →
  (n - h + 1ℚ) - (n - Pullback.two * h) ≡ h + 1ℚ
separatorWidthSlack = ℚRing.solve-∀

separatorIncidenceProduct : ∀ u v →
  (u * v) * (u * v) * (u * v) * (u * v)
  ≡ (u * u * u * u) * (v * v * v * v)
separatorIncidenceProduct = ℚRing.solve-∀

relativeSecondDecrementTerm : ∀ w x power →
  w * power - Pullback.two * (w * power * x)
    + w * power * x * x
  ≡ w * power * (1ℚ - x) * (1ℚ - x)
relativeSecondDecrementTerm = ℚRing.solve-∀

-- No actual retained BP margin, normalized mark bound, or kernel
-- acceptance is asserted by these scalar proof bodies.

------------------------------------------------------------------------
-- P.25: Paper 0 pair_cost_residual cross-weld, exact midpoint scalar
-- bound and denominator-cleared retained-window comparison.
-- See PortfolioRelativeObservationWindowWeld20261207.md §10 and
-- YMClayTerminalGradientMidpointNestedSeparator20261207.md.
------------------------------------------------------------------------

midpointRatioSlack : ∀ l h u →
  (l + h) * (l + h) * (u * u)
    - (Pullback.two * Pullback.two) * l * h * ((l + h) * u - l * h)
  ≡ ((l + h) * u - Pullback.two * l * h)
      * ((l + h) * u - Pullback.two * l * h)
midpointRatioSlack = ℚRing.solve-∀

pairCostWindowBudget :
  ∀ t L w p r V B M →
  0ℚ ≤ t → 0ℚ ≤ L → 0ℚ ≤ w →
  t * (L * r) ≤ L * V + t * B →
  w * p ≤ M * (p + r) →
  (t * L * w) * (p + r)
  ≤ w * L * V + w * t * B + t * L * M * (p + r)
pairCostWindowBudget t L w p r V B M tn Ln wn cost window =
  let
    rr : w * (t * (L * r)) ≤ w * (L * V + t * B)
    rr = scaleNonnegativeLeft w wn cost
    pp : (t * L) * (w * p) ≤ (t * L) * (M * (p + r))
    pp = subst (λ upper → (t * L) * (w * p) ≤ upper)
           (ℚRing.solve-∀ t L M p r)
           (subst (λ lower → lower ≤ t * (L * (M * (p + r))))
             (ℚRing.solve-∀ t L w p)
             (scaleNonnegativeLeft t tn (scaleNonnegativeLeft L Ln window)))
    joined :
      w * (t * (L * r)) + (t * L) * (w * p)
      ≤ w * (L * V + t * B) + (t * L) * (M * (p + r))
    joined = ℚP.+-mono-≤ rr pp
  in subst
       (λ upper → (t * L * w) * (p + r) ≤ upper)
       (ℚRing.solve-∀ w L V t B M p r)
       (subst
         (λ lower → lower ≤ w * (L * V + t * B) + (t * L) * (M * (p + r)))
         (ℚRing.solve-∀ t L w p r) joined)

------------------------------------------------------------------------
-- P.26: physical stratum incidence and signed mixed-corner arithmetic.
-- The actual conditional factor and covariance identities are in
-- YMClayTerminalRetainedStrataSignedResponse20261207.md.
------------------------------------------------------------------------

stratumIncidencePullback :
  ∀ k cube count block →
  0ℚ ≤ count →
  k * cube ≤ count →
  count ≤ block →
  k * cube ≤ block
stratumIncidencePullback k cube count block cn first second =
  ℚP.≤-trans first second

mixedCornerAdditive :
  ∀ a b c d e f g h →
  ((a + e) + (d + h)) - ((b + f) + (c + g))
  ≡ ((a + d) - (b + c)) + ((e + h) - (f + g))
mixedCornerAdditive = ℚRing.solve-∀

-- Actual signed response and uniform retained margin are not asserted
-- by these scalar identities; exact-head kernel replay pending.


------------------------------------------------------------------------
-- P.27: reciprocal spectral ratios for disjoint source insertions.
-- Actual tensor spectral proof: YMClayTerminalConnectedAnchorResponse20261207.md.
-- The resonant case is excluded by the analytic reduced projection.
-- These rational identities do not supply an interacting spectral bound.
------------------------------------------------------------------------

disjointSecondResponseNumerator : ∀ q x y →
  (q + x) * (q - y) + (q + y) * (q - x)
  ≡ Pullback.two * (q * q - x * y)
disjointSecondResponseNumerator = ℚRing.solve-∀

disjointSecondResponseCancel : ∀ q x y →
  x * y ≡ q * q →
  (q + x) * (q - y) + (q + y) * (q - x) ≡ 0ℚ
disjointSecondResponseCancel q x y xy =
  subst
    (λ z → (q + x) * (q - y) + (q + y) * (q - x) ≡ z)
    (ℚRing.solve-∀ q)
    (subst
      (λ z → (q + x) * (q - y) + (q + y) * (q - x)
             ≡ Pullback.two * (q * q - z))
      xy (disjointSecondResponseNumerator q x y))

-- Source-written only; kernel replay pending.


------------------------------------------------------------------------
-- P.28: unequal external eigenvalue reciprocal pair.
-- Denominator-cleared rational identity only; Casimir grouping and
-- radial Kato transport are in the ordinary mathematical source.
------------------------------------------------------------------------

groupedReciprocalNumerator : ∀ a b z w →
  z * (b - w) + w * (a - z) + (a - z) * (b - w)
  ≡ a * b - z * w
groupedReciprocalNumerator = ℚRing.solve-∀

groupedReciprocalCancel : ∀ a b z w →
  z * w ≡ a * b →
  z * (b - w) + w * (a - z) + (a - z) * (b - w) ≡ 0ℚ
groupedReciprocalCancel a b z w zw =
  subst
    (λ t → z * (b - w) + w * (a - z) + (a - z) * (b - w) ≡ t)
    (ℚRing.solve-∀ a b)
    (subst
      (λ t → z * (b - w) + w * (a - z) + (a - z) * (b - w)
              ≡ a * b - t)
      zw (groupedReciprocalNumerator a b z w))

-- Kernel replay pending. No physical gap asserted.


------------------------------------------------------------------------
-- P.29 fixed-reference thermal mark weld, scalar arithmetic only.
-- The actual trace proof is in YMClayTerminalPeriodicThermalMarkWeld20261207.
------------------------------------------------------------------------

thermalBalancedSplitSlack : ∀ x y →
  x * x + y * y - Pullback.two * x * y
  ≡ (x - y) * (x - y)
thermalBalancedSplitSlack = ℚRing.solve-∀

thermalNormalizedTraceSquare : ∀ c z w R →
  (Pullback.two * c * z) * (Pullback.two * c * z)
    - (w * z) * (R * z)
  ≡ z * z * (Pullback.two * Pullback.two * (c * c) - w * R)
thermalNormalizedTraceSquare = ℚRing.solve-∀

-- Kernel replay pending; no actual trace or physical gap asserted.


------------------------------------------------------------------------
-- P.31: four-leg quadratic incidence slack, rational scalar owner.
-- Actual normalized Lie-algebra Haar source comparison is in
-- YMClayTerminalCollectiveHaarSchur20261207.md.
------------------------------------------------------------------------

collectiveFourFaceSlack : ∀ a b c d →
  (Pullback.two * Pullback.two) * (a * a + b * b + c * c + d * d)
    - (a + b + c + d) * (a + b + c + d)
  ≡ (a - b) * (a - b) + (a - c) * (a - c)
    + (a - d) * (a - d) + (b - c) * (b - c)
    + (b - d) * (b - d) + (c - d) * (c - d)
collectiveFourFaceSlack = ℚRing.solve-∀

-- Kernel replay pending. No continuous source bound asserted by this scalar identity.


------------------------------------------------------------------------
-- P.32: exact scalar excess under a stationary quadratic shift.
-- The conditional matrix floor and Chebyshev proof are ordinary
-- mathematics in YMClayTerminalLocalizedAdaptiveSchur20261207.md.
------------------------------------------------------------------------

adaptiveQuadraticExcess : ∀ a x d →
  a * (x + d) * (x + d) - a * x * x
  ≡ Pullback.two * a * x * d + a * d * d
adaptiveQuadraticExcess = ℚRing.solve-∀


------------------------------------------------------------------------
-- P.33: exact square expansion for two signed contact terms.
-- Ordinary Haar-support comparison is in the P.33 proof source.
------------------------------------------------------------------------

trueScoreContactSquare : ∀ a b →
  (a + b) * (a + b) ≡ a * a + Pullback.two * a * b + b * b
trueScoreContactSquare = ℚRing.solve-∀


------------------------------------------------------------------------
-- P.34: soft feedback numerator and positive-contraction energy slack.
-- Actual compact Wilson covariance and annealed estimates are in the
-- P.34 ordinary mathematical source; these are scalar algebra only.
------------------------------------------------------------------------

softRidgeFeedbackNumerator : ∀ a b d →
  b * b * (a + d) - b * b * a ≡ b * b * d
softRidgeFeedbackNumerator = ℚRing.solve-∀

colourContractionEnergySlack : ∀ x t →
  x * x - (x - t * x) * (x - t * x) - (t * x) * (t * x)
  ≡ Pullback.two * t * (1ℚ - t) * x * x
colourContractionEnergySlack = ℚRing.solve-∀

------------------------------------------------------------------------
-- P.38: denominator-free soft split. Original conditional probe,
-- anchored line Poincare and analytic Chebyshev argument are in
-- YMClayTerminalRegularAnchorProbe20261207.md, not asserted by this
-- scalar identity.
------------------------------------------------------------------------

anchorProbeSoftSplitSlack : ∀ x y →
  Pullback.two * (x * x + y * y) - (x + y) * (x + y)
  ≡ (x - y) * (x - y)
anchorProbeSoftSplitSlack = ℚRing.solve-∀

-- Exact-head kernel replay pending.
