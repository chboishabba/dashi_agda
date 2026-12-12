{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanHorizontalLikelihoodResponseExact where

-- Finite rational identities used by the full compact conditional likelihood
-- proof. No analytic or kernel acceptance receipt is inferred from the tests.
open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_; 0ℚ; 1ℚ)
import Data.Rational.Tactic.RingSolver as Ring
open import DASHI.Physics.YangMills.CompactLieProofLevel using (ProofLevel; conditional)

-- Subtracting a base conditional mean leaves the same response whenever
-- both laws are normalized. Here massDifference is the total signed mass.
centeredResponse :
  ∀ old new mean massDifference →
  (new - old) - mean * massDifference
  ≡ new - (old + mean * massDifference)
centeredResponse = Ring.solve-∀

-- Pointwise two-state weighted Cauchy–Schwarz residual; arbitrary rational
-- weights, with nonnegativity supplied separately by the probability law.
weightedTwoStateResidual :
  ∀ p q x y u v →
  (p * x * x + q * y * y) * (p * u * u + q * v * v)
    - (p * x * u + q * y * v) * (p * x * u + q * y * v)
  ≡ p * q * (x * v - y * u) * (x * v - y * u)
weightedTwoStateResidual = Ring.solve-∀

-- Exact covariance drift from base-centered marks. Base means are zero;
-- the shifted means need not vanish. The drift product must be retained.
covarianceResponse :
  ∀ baseCross crossDrift meanDriftF meanDriftG →
  (baseCross + crossDrift - meanDriftF * meanDriftG) - baseCross
  ≡ crossDrift - meanDriftF * meanDriftG
covarianceResponse = Ring.solve-∀

-- Conditional fourth central moment reconstructed from fourth cumulant
-- and the three pair partitions (written separately for attribution).
fourthCentralMoment :
  ∀ fourth second →
  fourth + second * second + second * second + second * second
  ≡ fourth + (1ℚ + 1ℚ + 1ℚ) * second * second
fourthCentralMoment = Ring.solve-∀

horizontalLikelihoodResponseLevel : ProofLevel
horizontalLikelihoodResponseLevel = conditional

-- Annealed normalization: the two-state weighted connected numerator is
-- exactly the signed product of differences, without a likelihood ratio.
-- Weights and normalization are supplied by the original conditional law.
annealedTwoStateConnected : ∀ p q f g x y →
  (p + q) * (p * f * x + q * g * y)
    - (p * f + q * g) * (p * x + q * y)
  ≡ p * q * (f - g) * (x - y)
annealedTwoStateConnected = Ring.solve-∀

-- Three original copies: the connected C3 phase sum is the three pair
-- differences after clearing denominators. No positivity or gap inference.
threeCopyConnectedNumerator : ∀ f g h x y z →
  (1ℚ + 1ℚ + 1ℚ) * (f * x + g * y + h * z)
    - (f + g + h) * (x + y + z)
  ≡ (f - g) * (x - y) + (f - h) * (x - z) + (g - h) * (y - z)
threeCopyConnectedNumerator = Ring.solve-∀


-- P.408 / P.97: normalized positive reference-fibre reweighting.
-- Clear the positive normalizer before applying the event estimate.
referenceTiltEventNumerator : ∀ p a b →
  p * a - p * (p * a + (1ℚ - p) * b)
  ≡ p * (1ℚ - p) * (a - b)
referenceTiltEventNumerator = Ring.solve-∀

-- Sharp TV bound after the conditional density is enclosed between x²
-- and y²: the remaining scalar inequality is precisely a square.
-- Order, square-root choice and division by positive masses are analytic.
referenceTiltSharpSquare : ∀ x y m →
  m * (y - x) * (y - x)
    - (y * y - m) * (m - x * x)
  ≡ (m - x * y) * (m - x * y)
referenceTiltSharpSquare = Ring.solve-∀


-- P.98 normalized retained tilt: subtracting the exact mean is the
-- L2 projection. With second = E[R^2], mass = E[R], this is the
-- variance plus squared mean drift decomposition of E[(R-1)^2].
-- Positivity, integration and the actual Wilson all-set bound are analytic.
normalizedTiltVarianceSplit : ∀ second mass →
  (second - mass * mass) + (mass - 1ℚ) * (mass - 1ℚ)
  ≡ second - (mass + mass) + 1ℚ
normalizedTiltVarianceSplit = Ring.solve-∀

-- Form the actual signed temporal difference before estimating the
-- covariance response. The generated mean drifts must also be differenced.
signedCovarianceResponse : ∀ cross0 cross1 meanF meanG0 meanG1 →
  (cross0 - meanF * meanG0) - (cross1 - meanF * meanG1)
  ≡ (cross0 - cross1) - meanF * (meanG0 - meanG1)
signedCovarianceResponse = Ring.solve-∀


-- P.98 cubic replica connected response. In the basis (1,zeta),
-- multiplication by zeta takes (x,y) to (-y,x-y), by zeta^2
-- to (y-x,-x). A whole connected component carrying one or two
-- marks has a nontrivial phase. Its orbit cancels before norms.
-- u,v are the coordinates of the product of remaining marks.
cubicPhaseOrbitReal : ∀ x y u v →
  (x * u - y * v)
  + ((0ℚ - y) * u - (x - y) * v)
  + ((y - x) * u - (0ℚ - x) * v)
  ≡ 0ℚ
cubicPhaseOrbitReal = Ring.solve-∀

cubicPhaseOrbitImag : ∀ x y u v →
  (x * v + y * u - y * v)
  + ((0ℚ - y) * v + (x - y) * u - (x - y) * v)
  + ((y - x) * v + (0ℚ - x) * u - (0ℚ - x) * v)
  ≡ 0ℚ
cubicPhaseOrbitImag = Ring.solve-∀


-- P.98 separator trial: denominator-cleared pair monotonicity.
-- For 0 <= v <= u and decreasing weights wu <= wv, the right side
-- is nonpositive; ordering and positive probability integration are
-- analytic, not claims supplied by this rational identity.
trialSecondMomentPair : ∀ u v wu wv →
  (u * u - v * v) * (wu - wv)
  ≡ (u - v) * (u + v) * (wu - wv)
trialSecondMomentPair = Ring.solve-∀

-- Brillinger third cumulance: conditional raw moments a,b,c,p,q,r,s,
-- with p=E[FD|S], q=E[FU|S], r=E[DU|S], s=E[FDU|S].
-- Global means A,B,C. Integrating the right side gives the full
-- five-term total cumulance; no conditional covariance term is erased.
separatorThirdCumulance : ∀ a b c p q r s A B C →
  s - A * r - B * q - C * p + A * B * c + A * C * b + B * C * a - A * B * C
  ≡ (s - a * r - b * q - c * p + (1ℚ + 1ℚ) * a * b * c)
    + (a - A) * (r - b * c)
    + (b - B) * (q - a * c)
    + (c - C) * (p - a * b)
    + (a - A) * (b - B) * (c - C)
separatorThirdCumulance = Ring.solve-∀

-- Under conditional independence of complete block costs, the cross
-- moment equals the product of their means. Exact variance addition.
separatorIndependentVariance : ∀ a b aa bb →
  aa + (1ℚ + 1ℚ) * a * b + bb - (a + b) * (a + b)
  ≡ (aa - a * a) + (bb - b * b)
separatorIndependentVariance = Ring.solve-∀


-- Conditional third moment: keep all three conditional covariance
-- terms and the full conditional cumulant before taking the exterior law.
-- This is the scalar recombination, not a proof of Gibbs locality.
conditionalThirdMomentRecombine :
  ∀ a b c ab ac bc abc →
  (abc - ab * c - ac * b - bc * a + (1ℚ + 1ℚ) * a * b * c)
    + (ab - a * b) * c
    + (ac - a * c) * b
    + (bc - b * c) * a
    + a * b * c
  ≡ abc
conditionalThirdMomentRecombine = Ring.solve-∀

-- Positive no-defect event, with normalized conditional means a,b.
-- Analytic positivity and the conditional probability disintegration
-- belong to the actual original P.98 factor.
noDefectConditionalMeanVariance :
  ∀ z a b →
  z * (a - (z * a + (1ℚ - z) * b)) * (a - (z * a + (1ℚ - z) * b))
    + (1ℚ - z) * (b - (z * a + (1ℚ - z) * b))
                 * (b - (z * a + (1ℚ - z) * b))
  ≡ z * (1ℚ - z) * (a - b) * (a - b)
noDefectConditionalMeanVariance = Ring.solve-∀


-- P.98 sep.trial.7: signed Schur response of the leading Gaussian cost.
-- In the repeated independent-pair diagnostic, the conditional cubic
-- response is (z^3 + 3 z)/sqrt(2). With actual Gaussian moments
-- E z^2 = 1, E z^4 = 3 and E z^6 = 15, the squared norm is 21.
-- This polynomial identity does NOT formalize Gaussian integration,
-- adjoint Haar orthogonality or the physical interacting response.
referenceCubicSquare : ∀ z →
  (z * z * z + (1ℚ + 1ℚ + 1ℚ) * z)
    * (z * z * z + (1ℚ + 1ℚ + 1ℚ) * z)
  ≡ z * z * z * z * z * z
    + (1ℚ + 1ℚ + 1ℚ + 1ℚ + 1ℚ + 1ℚ) * z * z * z * z
    + (1ℚ + 1ℚ + 1ℚ) * (1ℚ + 1ℚ + 1ℚ) * z * z
referenceCubicSquare = Ring.solve-∀


-- HC.3: exact scalar residual in the four-edge holonomy telescope.
-- Apply to transported vector coordinates and sum. Orthogonality,
-- path geometry and the original conditional law are analytic inputs.
holonomyFourEdgeCauchyResidual : ∀ a b c d →
  (1ℚ + 1ℚ + 1ℚ + 1ℚ) * (a * a + b * b + c * c + d * d)
    - (a + b + c + d) * (a + b + c + d)
  ≡ (a - b) * (a - b) + (a - c) * (a - c) + (a - d) * (a - d)
    + (b - c) * (b - c) + (b - d) * (b - d) + (c - d) * (c - d)
holonomyFourEdgeCauchyResidual = Ring.solve-∀

-- HC.3: compare the transported root direction with the actual site
-- direction; an orthogonal holonomy difference has operator norm <=2.
holonomyTransportSplitResidual : ∀ a b →
  (1ℚ + 1ℚ) * a * a
    + (1ℚ + 1ℚ) * (b + b) * (b + b)
    - (a + b + b) * (a + b + b)
  ≡ (a - b - b) * (a - b - b)
holonomyTransportSplitResidual = Ring.solve-∀


-- P.408 cell determinant: one internal exchange average. With
-- unmarked even coefficients A,B and endpoint-odd coefficients L,R,
-- the two orientations give the signed propagation coefficient.
-- The actual Haar integration and infinite-volume estimate are separate.
cellOddEvenExchangeSum : ∀ a b l r →
  (l + r) * (a + b) + (l - r) * (a - b)
  ≡ (1ℚ + 1ℚ) * (l * a + r * b)
cellOddEvenExchangeSum = Ring.solve-∀

-- Denominator-cleared two-copy composition: aligned and crossed
-- intermediate orientations combine before any absolute bound.
cellDeterminantCompose : ∀ p q u v →
  (p * u + q * v) - (p * v + q * u)
  ≡ (p - q) * (u - v)
cellDeterminantCompose = Ring.solve-∀


-- P.408 full27: three closed relative increments x+y+z=0 in C3.
-- The neutral cubic character has grade 2*x+y.  Its real and imaginary
-- Eisenstein coordinates are the three pair Fourier products, after
-- clearing the factor three. No division by a pointwise closure mass.
-- Actual slab integration, global normalization and physical decay
-- are separate analytic obligations.
threeArcCubicReal : ∀ a0 a1 a2 b0 b1 b2 c0 c1 c2 →
  (1ℚ + 1ℚ + 1ℚ) *
    (a0 * b0 * c0 + a1 * b1 * c1 + a2 * b2 * c2
      - (a0 * b2 * c1 + a1 * b0 * c2 + a2 * b1 * c0))
  ≡ ((a0 - a1) * (b0 - b2) - (a2 - a1) * (b1 - b2)) * (c0 + c1 + c2)
    + ((b0 - b1) * (c0 - c2) - (b2 - b1) * (c1 - c2)) * (a0 + a1 + a2)
    + ((c0 - c1) * (a0 - a2) - (c2 - c1) * (a1 - a2)) * (b0 + b1 + b2)
threeArcCubicReal = Ring.solve-∀

threeArcCubicImag : ∀ a0 a1 a2 b0 b1 b2 c0 c1 c2 →
  (1ℚ + 1ℚ + 1ℚ) *
    (a0 * b1 * c2 + a1 * b2 * c0 + a2 * b0 * c1
      - (a0 * b2 * c1 + a1 * b0 * c2 + a2 * b1 * c0))
  ≡ ((a0 - a1) * (b1 - b2) + (a2 - a1) * (b0 - b2)
       - (a2 - a1) * (b1 - b2)) * (c0 + c1 + c2)
    + ((b0 - b1) * (c1 - c2) + (b2 - b1) * (c0 - c2)
       - (b2 - b1) * (c1 - c2)) * (a0 + a1 + a2)
    + ((c0 - c1) * (a1 - a2) + (c2 - c1) * (a0 - a2)
       - (c2 - c1) * (a1 - a2)) * (b0 + b1 + b2)
threeArcCubicImag = Ring.solve-∀

-- The real part of the cyclic pair sum is the coherent Gram cross
-- term; the imaginary part is the oriented triangle area.
-- Coordinates (a,b) represent a+b*zeta.
threeArcRealGram : ∀ a b c d e f →
  (a + c + e) * (a + c + e) - (a + c + e) * (b + d + f)
    + (b + d + f) * (b + d + f)
    - (a * a - a * b + b * b)
    - (c * c - c * d + d * d)
    - (e * e - e * f + f * f)
  ≡ (1ℚ + 1ℚ) * (a * c + c * e + e * a + b * d + d * f + f * b)
      - (a * d + b * c + c * f + d * e + e * b + f * a)
threeArcRealGram = Ring.solve-∀


-- P.408 CE2: both exterior orientations enter before normalization.
-- This is the doubled epsilon^2 coefficient of their two weights.
-- The cubic square remains even when the first coefficient cancels.
pairedExteriorCubicSquare : ∀ k l f →
  (k + k + f * f) + (l + l + (0ℚ - f) * (0ℚ - f))
  ≡ (1ℚ + 1ℚ) * (k + l + f * f)
pairedExteriorCubicSquare = Ring.solve-∀

-- P.408 CE2, unnormalized signed cubic numerator, times 9.
-- Exact two-variable factorization of the actual 27-state exterior columns.
-- Analytic positivity on r=x^6, s=x^7 is a separate Bernstein calculation.
exteriorCubicNumerator : ∀ r s →
  (0ℚ - (r * r * s * s * s * s - (1ℚ + 1ℚ) * r + s * s))
    * ((1ℚ + 1ℚ) * (r * r + (1ℚ + 1ℚ + 1ℚ + 1ℚ) * r * s * s + (1ℚ + 1ℚ + 1ℚ + 1ℚ) * s))
  - (r * r - (1ℚ + 1ℚ) * r * s * s + s)
    * (r * r * s * s * s * s + (1ℚ + 1ℚ + 1ℚ + 1ℚ) * r + (1ℚ + 1ℚ + 1ℚ + 1ℚ) * s * s)
  ≡ (0ℚ - (1ℚ + 1ℚ + 1ℚ)) * s * (r * s + (1ℚ + 1ℚ))
    * (r * r * r * s * s + (1ℚ + 1ℚ) * r * r * s * s * s * s
       - (1ℚ + 1ℚ) * r * r * s - r * s * s * s
       - (1ℚ + 1ℚ) * r + (1ℚ + 1ℚ) * s * s)
exteriorCubicNumerator = Ring.solve-∀


-- P.408 paired.orbit: doubled raw even/odd product identities.
-- Inputs a,b and c,d are values on the two shared orientations.
-- No independence, measure-preservation or analytic sign inferred.
pairedOrbitEvenProduct : ∀ a b c d →
  (a + b) * (c + d) + (a - b) * (c - d)
  ≡ (1ℚ + 1ℚ) * (a * c + b * d)
pairedOrbitEvenProduct = Ring.solve-∀

pairedOrbitOddProduct : ∀ a b c d →
  (a + b) * (c - d) + (a - b) * (c + d)
  ≡ (1ℚ + 1ℚ) * (a * c - b * d)
pairedOrbitOddProduct = Ring.solve-∀

pairedOrbitCrossCubic : ∀ f g →
  (f + g) * (f + g) ≡ f * f + g * g + (1ℚ + 1ℚ) * f * g
pairedOrbitCrossCubic = Ring.solve-∀


-- P.408 two-exterior chart: signed quadratic response on two joint
-- amplitudes, denominator cleared. The numerical coefficients and their
-- actual analytic applicability are supplied by the separate calculation.
twoExteriorSignedQuadraticPolarization : ∀ a b h k →
  (a + a + b) * (h + k) * (h + k)
    + (a + a - b) * (h - k) * (h - k)
  ≡ (1ℚ + 1ℚ + 1ℚ + 1ℚ) * (a * (h * h + k * k) + b * h * k)
twoExteriorSignedQuadraticPolarization = Ring.solve-∀

-- P.408 raw-link decimation: exact total covariance on two retained
-- outer fibres, clearing the common normalizer. Here p,q are fibre
-- masses; a,b and c,d are normalized conditional means, h,i are
-- normalized conditional product moments. No Haar measure or decay
-- estimate is asserted by this rational identity.
rawLinkDecimationTwoFibreCovariance :
  ∀ p q a b c d h i →
  (p + q) * (p * h + q * i) - (p * a + q * b) * (p * c + q * d)
  ≡ (p + q) * (p * (h - a * c) + q * (i - b * d))
    + p * q * (a - b) * (c - d)
rawLinkDecimationTwoFibreCovariance = Ring.solve-∀

-- RLD annealed comparison: the radial C2 extension has a cubic
-- contact residual at its cutoff radius. Pure rational identity;
-- derivative, probability and continuum estimates are not encoded here.
annealedRadialContactResidual : ∀ r R →
  (r * r - R * R) * (r * r - R * R)
    - (R + R) * (R + R) * (r - R) * (r - R)
  ≡ (r - R) * (r - R) * (r - R) * (r + R + R + R)
annealedRadialContactResidual = Ring.solve-∀

-- Full spatial transfer perturbation. Clear the intermediate spectral
-- denominator before combining the direct and reduced-resolvent terms.
-- This is algebra only: the finite SU2 spectral-band calculation and
-- all analytic/physical endpoint estimates are distinct.
spatialBandCurvatureCleared : ∀ l m →
  (l + m) * (l - m) + (l + m) * (l + m)
  ≡ (l + l) * (l + m)
spatialBandCurvatureCleared = Ring.solve-∀

-- Vacuum subtraction cancels an arbitrary disconnected spectator
-- count, leaving the shared-neighbour response, without a volume factor.
spatialBandSpectatorCancellation : ∀ n k r a c →
  a - r + (n - k - 1ℚ) * r + k * c - n * r
  ≡ a - (r + r) + k * (c - r)
spatialBandSpectatorCancellation = Ring.solve-∀

-- Scalar denominator-cleared Dirichlet completion for the bad-region
-- trace geometry. The operator Schur identity and positive inverse
-- estimates are separate written analysis, not supplied by this ring body.
traceGeometryEnergyCompletion :
  ∀ a j l x y →
  j * (a * x * x - (l + l) * x * y + j * y * y)
  ≡ (j * a - l * l) * x * x
    + (j * y - l * x) * (j * y - l * x)
traceGeometryEnergyCompletion = Ring.solve-∀

-- Scalar weighted norm gluing residual, with no positivity claim on
-- arbitrary rational parameters (the analytic application uses norms).
traceGeometryNormGluing :
  ∀ u v x y →
  (u * u + v * v) * (x * x + y * y)
    - (u * x + v * y) * (u * x + v * y)
  ≡ (u * y - v * x) * (u * y - v * x)
traceGeometryNormGluing = Ring.solve-∀


-- TG8: exact nonnegative norm-comparison residual after clearing the
-- physical-time exceptional compression denominator. Order and square
-- roots are handled by the analytical proof, not this rational identity.
traceGeometrySmoothedNormResidual : ∀ z g u v →
  (1ℚ + z) * (g * u * u + v * v)
    - g * (u * u + (z + z) * u * v + v * v)
  ≡ z * g * (u - v) * (u - v)
    + (1ℚ + z) * (1ℚ - g) * v * v
traceGeometrySmoothedNormResidual = Ring.solve-∀


-- TG9: scalar determinant factorization behind rational amplification
-- and Schur shorting. The Hilbert-space infimum proof is separate.
-- No inverse or positivity is asserted by the rational ring identity.
traceAmplificationDeterminant : ∀ a d l t →
  (a + t * (a * d - l * l)) * (d + t * (a * d - l * l)) - l * l
  ≡ (a * d - l * l)
    * (1ℚ + t * (a + d) + t * t * (a * d - l * l))
traceAmplificationDeterminant = Ring.solve-∀


-- TG13–14: complete signed square and vector conditional mean residual,
-- coordinatewise on the original complementary-colour staple sum.
-- Actual conditional independence, Haar integration and covariance order
-- are established in the separate analytical source, not by this ring.
sharedStapleSignedSquare : ∀ a b x y →
  (a * x + b * y) * (a * x + b * y)
    - a * a * x * x - b * b * y * y
  ≡ (1ℚ + 1ℚ) * a * b * x * y
sharedStapleSignedSquare = Ring.solve-∀

sharedStapleConditionalMeanSplit : ∀ m x y →
  (m + x + y) * (m + x + y) - m * m
  ≡ x * x + y * y + (1ℚ + 1ℚ) * (m * x + m * y + x * y)
sharedStapleConditionalMeanSplit = Ring.solve-∀
