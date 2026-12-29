module DASHI.Physics.Optics.GeometricalOpticsRefractionLensPrismExact where

open import DASHI.Core.Prelude hiding (zero; _≤_)

------------------------------------------------------------------------
-- PROVENANCE / SCOPE
--
-- Standard geometrical optics:
--   Snell: n1 sin(theta1) = n2 sin(theta2)
--   critical-angle / total-internal-reflection condition
--   wavelength-dependent refractive index n(lambda) for dispersion
--   thin-lens equation 1/f = 1/do + 1/di
--   optical power P = 1/f
--   magnification m = -di/do = hi/ho
--   lens-maker equation in air
--     1/f = (n - 1) (1/R1 - 1/R2)
--
-- This module is algebra-parameterised.  It certifies supplied geometrical-
-- optics solutions; it is not a Maxwell-wave, diffraction, aberration, or
-- thick-lens solver.
------------------------------------------------------------------------

record GeometricalOpticsAlgebra (Scalar : Set) : Set₁ where
  constructor geometrical-optics-algebra
  field
    zero one : Scalar
    add multiply divide subtract : Scalar → Scalar → Scalar
    negate : Scalar → Scalar
    sin : Scalar → Scalar
    reciprocal : Scalar → Scalar
    _≤_ : Scalar → Scalar → Set

open GeometricalOpticsAlgebra public

record SnellRefractionReceipt
    {Scalar : Set}
    (algebra : GeometricalOpticsAlgebra Scalar) : Set where
  constructor snell-refraction-receipt
  field
    incidentIndex : Scalar
    refractedIndex : Scalar
    incidentAngle : Scalar
    refractedAngle : Scalar
    snellLaw :
      multiply algebra incidentIndex (sin algebra incidentAngle)
      ≡ multiply algebra refractedIndex (sin algebra refractedAngle)

open SnellRefractionReceipt public

record CriticalAngleReceipt
    {Scalar : Set}
    (algebra : GeometricalOpticsAlgebra Scalar) : Set where
  constructor critical-angle-receipt
  field
    highIndex : Scalar
    lowIndex : Scalar
    criticalAngle : Scalar
    indexOrdering : _≤_ algebra lowIndex highIndex
    criticalBoundaryLaw :
      multiply algebra highIndex (sin algebra criticalAngle)
      ≡ lowIndex

open CriticalAngleReceipt public

record TotalInternalReflectionReceipt
    {Scalar : Set}
    (algebra : GeometricalOpticsAlgebra Scalar)
    (critical : CriticalAngleReceipt algebra) : Set where
  constructor total-internal-reflection-receipt
  field
    incidentAngle : Scalar
    atOrAboveCritical :
      _≤_ algebra (criticalAngle critical) incidentAngle

open TotalInternalReflectionReceipt public

------------------------------------------------------------------------
-- Prism dispersion retains n(lambda) explicitly.
------------------------------------------------------------------------

record PrismDispersionReceipt
    {Scalar Wavelength : Set}
    (algebra : GeometricalOpticsAlgebra Scalar) : Set₁ where
  constructor prism-dispersion-receipt
  field
    prismApexAngle : Scalar
    refractiveIndex : Wavelength → Scalar
    firstWavelength : Wavelength
    secondWavelength : Wavelength
    firstIndex : Scalar
    secondIndex : Scalar
    firstIndexLaw : firstIndex ≡ refractiveIndex firstWavelength
    secondIndexLaw : secondIndex ≡ refractiveIndex secondWavelength

open PrismDispersionReceipt public

------------------------------------------------------------------------
-- Thin-lens image formation, power, magnification and lens-maker receipts.
------------------------------------------------------------------------

record ThinLensReceipt
    {Scalar : Set}
    (algebra : GeometricalOpticsAlgebra Scalar) : Set where
  constructor thin-lens-receipt
  field
    focalLength : Scalar
    objectDistance : Scalar
    imageDistance : Scalar
    thinLensLaw :
      reciprocal algebra focalLength
      ≡ add algebra
          (reciprocal algebra objectDistance)
          (reciprocal algebra imageDistance)

open ThinLensReceipt public

record LensPowerReceipt
    {Scalar : Set}
    (algebra : GeometricalOpticsAlgebra Scalar)
    (lens : ThinLensReceipt algebra) : Set where
  constructor lens-power-receipt
  field
    opticalPower : Scalar
    powerLaw : opticalPower ≡ reciprocal algebra (focalLength lens)

open LensPowerReceipt public

record ThinLensMagnificationReceipt
    {Scalar : Set}
    (algebra : GeometricalOpticsAlgebra Scalar)
    (lens : ThinLensReceipt algebra) : Set where
  constructor thin-lens-magnification-receipt
  field
    objectHeight : Scalar
    imageHeight : Scalar
    magnification : Scalar
    distanceMagnificationLaw :
      magnification
      ≡ divide algebra
          (negate algebra (imageDistance lens))
          (objectDistance lens)
    heightMagnificationLaw :
      magnification ≡ divide algebra imageHeight objectHeight

open ThinLensMagnificationReceipt public

record LensMakerReceipt
    {Scalar : Set}
    (algebra : GeometricalOpticsAlgebra Scalar) : Set where
  constructor lens-maker-receipt
  field
    refractiveIndex : Scalar
    firstRadius : Scalar
    secondRadius : Scalar
    focalLength : Scalar
    lensMakerLaw :
      reciprocal algebra focalLength
      ≡ multiply algebra
          (subtract algebra refractiveIndex (one algebra))
          (subtract algebra
            (reciprocal algebra firstRadius)
            (reciprocal algebra secondRadius))

open LensMakerReceipt public

------------------------------------------------------------------------
-- Non-promotion boundaries.
------------------------------------------------------------------------

data SnellReceiptIsFullWaveOptics : Set where
snellReceiptIsNotFullWaveOptics : SnellReceiptIsFullWaveOptics → ⊥
snellReceiptIsNotFullWaveOptics ()

data ThinLensReceiptDeterminesAberrations : Set where
thinLensReceiptDoesNotDetermineAberrations : ThinLensReceiptDeterminesAberrations → ⊥
thinLensReceiptDoesNotDetermineAberrations ()

data PrismDispersionDeterminesMaterialDispersionCurve : Set where
prismDispersionDoesNotDetermineMaterialDispersionCurve :
  PrismDispersionDeterminesMaterialDispersionCurve → ⊥
prismDispersionDoesNotDetermineMaterialDispersionCurve ()

data ImageMagnificationChangesIntrinsicSampleAppearance : Set where
imageMagnificationDoesNotChangeIntrinsicSampleAppearance :
  ImageMagnificationChangesIntrinsicSampleAppearance → ⊥
imageMagnificationDoesNotChangeIntrinsicSampleAppearance ()


-- Classical planar Snell law, vertical incidence, n_i/n_t=a/b.
-- The native water facet uses X=dh(R-a*dx), Z=dx*R+a*dh²,
-- where R²=b²dx²+(b²-a²)dh² and direction is (X,-Z).
-- These exact rational polynomial identities are the numerator seam,
-- not a proof of the real sqrt interval implementation or global ray path.
module VerticalIncidentFacet where
  open import Data.Rational.Base using (ℚ) renaming (0ℚ to 0q; _+_ to _+q_; _-_ to _-q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  tangential : ∀ (d h a r : ℚ) →
    d *q (h *q (r -q a *q d)) -q h *q (d *q r +q a *q h *q h)
      ≡ (d *q d +q h *q h) *q (0q -q a *q h)
  tangential d h a r = solve-∀

  normal : ∀ (d h a r : ℚ) →
    h *q (h *q (r -q a *q d)) +q d *q (d *q r +q a *q h *q h)
      ≡ (d *q d +q h *q h) *q r
  normal d h a r = solve-∀

  -- Cross-multiplied difference of the outgoing slope at two root
  -- brackets. Sign follows from d,a>0, h sign and root ordering.
  rootMonotoneNumerator : ∀ (d h a r s : ℚ) →
    h *q (s -q a *q d) *q (d *q r +q a *q h *q h)
      -q h *q (r -q a *q d) *q (d *q s +q a *q h *q h)
      ≡ a *q h *q (d *q d +q h *q h) *q (s -q r)
  rootMonotoneNumerator d h a r s = solve-∀

  -- Linear interpolation transports both endpoint errors with the same
  -- weights. Positivity and normalization of t in [0,1] are separate.
  affineEndpointDefect : ∀ (a b da db t one : ℚ) →
    ((one -q t) *q (a +q da) +q t *q (b +q db))
      -q ((one -q t) *q a +q t *q b)
      ≡ (one -q t) *q da +q t *q db
  affineEndpointDefect a b da db t one = solve-∀


-- Two-transverse-coordinate planar refraction continuation.
-- For gradient g, the fixed-facet Jacobian is I + c g g^T,
-- c>=0 for vertical incidence into higher index. Its determinant
-- cannot vanish inside the facet; neighboring facets can overlap.
-- Smooth-surface criticality involves derivatives of the normals.
module PlanarFacetJacobian where
  open import Data.Rational.Base using (ℚ) renaming (1ℚ to 1q; _+_ to _+q_; _-_ to _-q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  determinant : ∀ (x y c : ℚ) →
    (1q +q c *q x *q x) *q (1q +q c *q y *q y)
      -q (c *q x *q y) *q (c *q x *q y)
    ≡ 1q +q c *q (x *q x +q y *q y)
  determinant x y c = solve-∀

  rootRatioNumerator : ∀ (d x y a r s : ℚ) →
    x *q (s -q a *q d) *q (d *q r +q a *q (x *q x +q y *q y))
      -q x *q (r -q a *q d) *q (d *q s +q a *q (x *q x +q y *q y))
    ≡ a *q x *q (d *q d +q x *q x +q y *q y) *q (s -q r)
  rootRatioNumerator d x y a r s = solve-∀

  -- Barycentric interpolation carries the same source-coordinate
  -- error through all three vertices, even at degenerate projection.
  -- Nonnegative weights summing to one imply the common max bound.
  barycentricDefect : ∀ (u v w a b c da db dc : ℚ) →
    (u *q (a +q da) +q v *q (b +q db) +q w *q (c +q dc))
      -q (u *q a +q v *q b +q w *q c)
    ≡ u *q da +q v *q db +q w *q dc
  barycentricDefect u v w a b c da db dc = solve-∀


-- Smooth-to-facet optical residual: ray map x+(D+h)s(grad h).
-- The analytic nonexpansiveness of s, C² interpolation estimates,
-- and Fresnel power bound are separate real-analysis obligations.
-- This exact rational identity isolates the two residual channels
-- to which those bounds must be applied, without inverse Jacobians.
module SmoothProjectionResidual where
  open import Data.Rational.Base using (ℚ) renaming
    (_+_ to _+q_; _-_ to _-q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  projectionDifference : ∀ (D h h′ s s′ : ℚ) →
    (D +q h′) *q s′ -q (D +q h) *q s
    ≡ (h′ -q h) *q s +q (D +q h′) *q (s′ -q s)
  projectionDifference D h h′ s s′ = solve-∀


-- Classical ideal thin-lens construction; see Pharr, Jakob and
-- Humphreys, Physically Based Rendering, 4th ed., 5.2.3.
-- Cross-multiplied straight-line interpolation in one transverse
-- coordinate. F is the positive focus distance, Z the receiver
-- distance, u the pinhole slope and a the pupil displacement.
-- The rational identity does not assert a continuous pupil law,
-- visibility, radiometry, or a physical thick-lens approximation.
module CameraFootprintAlgebra where
  open import Data.Rational.Base using (ℚ) renaming
    (_+_ to _+q_; _-_ to _-q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  thinLensNumerator : ∀ (o a F Z u : ℚ) →
    F *q (o +q a) +q Z *q ((o +q F *q u) -q (o +q a))
    ≡ F *q (o +q Z *q u) +q a *q (F -q Z)
  thinLensNumerator o a F Z u = solve-∀

  focusCollapse : ∀ (o a F u : ℚ) →
    F *q (o +q a) +q F *q ((o +q F *q u) -q (o +q a))
    ≡ F *q (o +q F *q u)
  focusCollapse o a F u = solve-∀

  -- Group identical footprint demands without altering their weight.
  sharedFootprint : ∀ (w v x : ℚ) →
    w *q x +q v *q x ≡ (w +q v) *q x
  sharedFootprint w v x = solve-∀

  -- Exact principal-point transport keeps the entire footprint
  -- affine coordinate, not just its centre.
  principalShift : ∀ (o p x c d t : ℚ) →
    o +q p *q ((x +q d) -q (c +q d)) +q t
    ≡ o +q p *q (x -q c) +q t
  principalShift o p x c d t = solve-∀

  -- Achromatic positive energy factor can be moved through the
  -- spectral/pupil sum before the nonlinear display transform.
  spectralFactor : ∀ (x y w v a : ℚ) →
    a *q (w *q x +q v *q y) ≡ w *q (a *q x) +q v *q (a *q y)
  spectralFactor x y w v a = solve-∀

  -- Optical delta in a retained pupil average: keep both contributions
  -- and their original weights; colour quantization is not linear.
  pupilRevision : ∀ (x y x′ y′ w v : ℚ) →
    (w *q x +q v *q y) +q (w *q (x′ -q x) +q v *q (y′ -q y))
    ≡ w *q x′ +q v *q y′
  pupilRevision x y x′ y′ w v = solve-∀
