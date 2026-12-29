{-# OPTIONS --safe #-}
module DASHI.Physics.Foundations.CMP119ClassicalCurvatureTenMetricVariationExact where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _/_)
import Data.Rational.Tactic.RingSolver as ℚRing

import DASHI.Physics.Foundations.KernelGeometryEmergenceObligations as K
import DASHI.Physics.Foundations.CMP119ClassicalWilsonDiagonalMetricVariationExact as Diag
import DASHI.Physics.Foundations.CMP119ClassicalWilsonTenMetricVariationExact as Ten
import DASHI.Physics.YangMills.BalabanP33RationalQuaternionFlatCurlScalarExact as Curl

------------------------------------------------------------------------
-- FULL CLASSICAL d=4 METRIC VARIATION FROM SIX CURVATURE COMPONENTS
--
-- Write the six independent su(2)-valued curvature components as
--
--   F01 F02 F03 F12 F13 F23.
--
-- Normalize orientation energies as E_ab = 1/2 <F_ab,F_ab>.  The diagonal
-- metric variations then coincide with the existing six-energy compiler.
--
-- For an independent symmetric off-diagonal perturbation h_ab,
--
--   DS_ab = - sum_rho <F_a rho, F_b rho>.
--
-- Antisymmetry F_ba = -F_ab fixes all signs below.
------------------------------------------------------------------------

half : ℚ
half = + 1 / 2

record CurvatureSix : Set where
  constructor curvature-six
  field
    f01 f02 f03 f12 f13 f23 : Curl.RationalVector3

open CurvatureSix public

energy : Curl.RationalVector3 → ℚ
energy value = half * Curl.vectorDot value value

orientationEnergies :
  CurvatureSix → Diag.SixPlaquetteOrientationEnergies
orientationEnergies curvature = record
  { e01 = energy (f01 curvature)
  ; e02 = energy (f02 curvature)
  ; e03 = energy (f03 curvature)
  ; e12 = energy (f12 curvature)
  ; e13 = energy (f13 curvature)
  ; e23 = energy (f23 curvature)
  }

k01 k02 k03 k12 k13 k23 : CurvatureSix → ℚ
k01 curvature =
  Curl.vectorDot (f02 curvature) (f12 curvature)
  + Curl.vectorDot (f03 curvature) (f13 curvature)

k02 curvature =
  - Curl.vectorDot (f01 curvature) (f12 curvature)
  + Curl.vectorDot (f03 curvature) (f23 curvature)

k03 curvature =
  - Curl.vectorDot (f01 curvature) (f13 curvature)
  - Curl.vectorDot (f02 curvature) (f23 curvature)

k12 curvature =
  Curl.vectorDot (f01 curvature) (f02 curvature)
  + Curl.vectorDot (f13 curvature) (f23 curvature)

k13 curvature =
  Curl.vectorDot (f01 curvature) (f03 curvature)
  - Curl.vectorDot (f12 curvature) (f23 curvature)

k23 curvature =
  Curl.vectorDot (f02 curvature) (f03 curvature)
  + Curl.vectorDot (f12 curvature) (f13 curvature)

mixedDS01 mixedDS02 mixedDS03 mixedDS12 mixedDS13 mixedDS23 :
  CurvatureSix → ℚ
mixedDS01 curvature = - k01 curvature
mixedDS02 curvature = - k02 curvature
mixedDS03 curvature = - k03 curvature
mixedDS12 curvature = - k12 curvature
mixedDS13 curvature = - k13 curvature
mixedDS23 curvature = - k23 curvature

actionVariation :
  CurvatureSix → K.SymmetricTensorComponent4 → ℚ
actionVariation curvature K.component00 =
  Diag.dS00 (orientationEnergies curvature)
actionVariation curvature K.component01 = mixedDS01 curvature
actionVariation curvature K.component02 = mixedDS02 curvature
actionVariation curvature K.component03 = mixedDS03 curvature
actionVariation curvature K.component11 =
  Diag.dS11 (orientationEnergies curvature)
actionVariation curvature K.component12 = mixedDS12 curvature
actionVariation curvature K.component13 = mixedDS13 curvature
actionVariation curvature K.component22 =
  Diag.dS22 (orientationEnergies curvature)
actionVariation curvature K.component23 = mixedDS23 curvature
actionVariation curvature K.component33 =
  Diag.dS33 (orientationEnergies curvature)

diagonalTraceZero :
  ∀ curvature →
  actionVariation curvature K.component00
  + actionVariation curvature K.component11
  + actionVariation curvature K.component22
  + actionVariation curvature K.component33
  ≡ 0ℚ
diagonalTraceZero curvature =
  Diag.classicalDiagonalMetricTraceIsZero (orientationEnergies curvature)

record FiniteCurvatureSixFamily (Configuration : Set) : Set₁ where
  field
    curvatureAt : Configuration → CurvatureSix

open FiniteCurvatureSixFamily public

asClassicalWilsonTenMetricVariation :
  ∀ {Configuration} →
  FiniteCurvatureSixFamily Configuration →
  Ten.ClassicalWilsonTenMetricVariation Configuration
asClassicalWilsonTenMetricVariation family = record
  { diagonalEnergies = record
      { orientationEnergies =
          λ configuration →
            orientationEnergies (curvatureAt family configuration)
      }
  ; mixed01 =
      λ configuration → mixedDS01 (curvatureAt family configuration)
  ; mixed02 =
      λ configuration → mixedDS02 (curvatureAt family configuration)
  ; mixed03 =
      λ configuration → mixedDS03 (curvatureAt family configuration)
  ; mixed12 =
      λ configuration → mixedDS12 (curvatureAt family configuration)
  ; mixed13 =
      λ configuration → mixedDS13 (curvatureAt family configuration)
  ; mixed23 =
      λ configuration → mixedDS23 (curvatureAt family configuration)
  }

tenActionVariationIsCurvatureFormula :
  ∀ {Configuration}
    (family : FiniteCurvatureSixFamily Configuration)
    configuration component →
  Ten.actionVariationAt
    (asClassicalWilsonTenMetricVariation family)
    component configuration
  ≡ actionVariation (curvatureAt family configuration) component
tenActionVariationIsCurvatureFormula family configuration K.component00 = refl
tenActionVariationIsCurvatureFormula family configuration K.component01 = refl
tenActionVariationIsCurvatureFormula family configuration K.component02 = refl
tenActionVariationIsCurvatureFormula family configuration K.component03 = refl
tenActionVariationIsCurvatureFormula family configuration K.component11 = refl
tenActionVariationIsCurvatureFormula family configuration K.component12 = refl
tenActionVariationIsCurvatureFormula family configuration K.component13 = refl
tenActionVariationIsCurvatureFormula family configuration K.component22 = refl
tenActionVariationIsCurvatureFormula family configuration K.component23 = refl
tenActionVariationIsCurvatureFormula family configuration K.component33 = refl


------------------------------------------------------------------------
-- Actual finite rational SU(2) plaquette source.
-- Four loops are all based at the SAME root, in the signed order
-- (+,+), (+,-), (-,+), (-,-). The caller uses the original oriented
-- bond decoder. Off-diagonal metric marks now use actual loop
-- polarization, but the diagonal uses the original Wilson deficits,
-- not the norm square of the averaged clover (which changes the action).
------------------------------------------------------------------------

record RootedPlanePlaquettes : Set where
  constructor rooted-plane
  field
    pp pm mp mm : Curl.RationalQuaternion

open RootedPlanePlaquettes public

quarter : ℚ
quarter = + 1 / 4

signedCloverComponent : (Curl.RationalQuaternion → ℚ) →
  RootedPlanePlaquettes → ℚ
signedCloverComponent coordinate p =
  quarter * (coordinate (pp p) - coordinate (pm p)
    - coordinate (mp p) + coordinate (mm p))

cloverVector : RootedPlanePlaquettes → Curl.RationalVector3
cloverVector p =
  Curl.vec3 (signedCloverComponent Curl.q1 p)
    (signedCloverComponent Curl.q2 p) (signedCloverComponent Curl.q3 p)

wilsonPlaneEnergy : RootedPlanePlaquettes → ℚ
wilsonPlaneEnergy p =
  quarter * ((1ℚ - Curl.q0 (pp p)) + (1ℚ - Curl.q0 (pm p))
    + (1ℚ - Curl.q0 (mp p)) + (1ℚ - Curl.q0 (mm p)))

data Plane : Set where
  p01 p02 p03 p12 p13 p23 : Plane

cloverCurvature : (Plane → RootedPlanePlaquettes) → CurvatureSix
cloverCurvature planes = curvature-six
  (cloverVector (planes p01)) (cloverVector (planes p02))
  (cloverVector (planes p03)) (cloverVector (planes p12))
  (cloverVector (planes p13)) (cloverVector (planes p23))

originalPlaquetteEnergies :
  (Plane → RootedPlanePlaquettes) → Diag.SixPlaquetteOrientationEnergies
originalPlaquetteEnergies planes = record
  { Diag.e01 = wilsonPlaneEnergy (planes p01)
  ; Diag.e02 = wilsonPlaneEnergy (planes p02)
  ; Diag.e03 = wilsonPlaneEnergy (planes p03)
  ; Diag.e12 = wilsonPlaneEnergy (planes p12)
  ; Diag.e13 = wilsonPlaneEnergy (planes p13)
  ; Diag.e23 = wilsonPlaneEnergy (planes p23)
  }

-- Independent symmetric perturbation h_ab=h_ba=1. The factor
-- two from metric symmetry cancels the half in the Gram entries.
originalPlaquetteTenVariation :
  ∀ {Configuration} →
  (Configuration → Plane → RootedPlanePlaquettes) →
  Ten.ClassicalWilsonTenMetricVariation Configuration
originalPlaquetteTenVariation rooted = record
  { Ten.diagonalEnergies = record
      { Diag.orientationEnergies = λ u → originalPlaquetteEnergies (rooted u) }
  ; Ten.mixed01 = λ u → mixedDS01 (cloverCurvature (rooted u))
  ; Ten.mixed02 = λ u → mixedDS02 (cloverCurvature (rooted u))
  ; Ten.mixed03 = λ u → mixedDS03 (cloverCurvature (rooted u))
  ; Ten.mixed12 = λ u → mixedDS12 (cloverCurvature (rooted u))
  ; Ten.mixed13 = λ u → mixedDS13 (cloverCurvature (rooted u))
  ; Ten.mixed23 = λ u → mixedDS23 (cloverCurvature (rooted u))
  }

originalPlaquetteMetricTraceZero :
  ∀ {Configuration} (rooted : Configuration → Plane → RootedPlanePlaquettes) u →
  Ten.actionVariationAt (originalPlaquetteTenVariation rooted) K.component00 u
  + Ten.actionVariationAt (originalPlaquetteTenVariation rooted) K.component11 u
  + Ten.actionVariationAt (originalPlaquetteTenVariation rooted) K.component22 u
  + Ten.actionVariationAt (originalPlaquetteTenVariation rooted) K.component33 u
  ≡ 0ℚ
originalPlaquetteMetricTraceZero rooted =
  Ten.diagonalActionVariationTraceZero (originalPlaquetteTenVariation rooted)

-- This is the finite rational source constructor, not the quantum
-- trace Ward identity, a renormalized stress tensor, or a proof of
-- continuum convergence. The original rooted loop decoder, actual
-- representation-valued real scalar extension and physical marks
-- are distinct source welds.
