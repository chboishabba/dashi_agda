module DASHI.Physics.Textile.JacquardSpatialControlExact where

open import DASHI.Core.Prelude
open import Data.List using (length)
open import Data.Fin using (Fin)
import DASHI.Computation.JacquardOperationalSemanticsExact as J
import DASHI.Physics.Textile.JacquardPhysicalFibreBridgeExact as JP
import DASHI.Physics.Textile.TextileMechanicalFibreExact as M
import DASHI.Physics.Textile.TextileMechanicalDimensionExact as TD
import DASHI.Physics.Units.MechanicalDimensionExact as D

-- JMD / DASHI: independent machine and relaxed geometry controls.
-- Existing Jacquard execution fixes crossing order, not yarn spacing,
-- feed tension, relaxed tension, or effective mechanical response.
-- Prior art: Kassaw et al., Effect of Weft Yarn Type and Weaving
-- Parameters on Surface Roughness and Drapeability of Woven Fabric,
-- DOI 10.1080/15440478.2024.2334410 (2024).
-- No empirical coefficient or arbitrary local machine control inferred.

Length : Set → Set
Length S = D.Quantity S D.lengthDimension

ThreadDensity : Set → Set
ThreadDensity S = D.Quantity S D.inverseLengthDimension

Tension : Set → Set
Tension S = D.Quantity S TD.tensionDimension

record SpatialControl {S : Set} {n : Nat}
  (p : J.JacquardProgram n) : Set₁ where
  field
    physical : JP.PhysicalJacquardRealisation S n p
    weftMaterial : Fin (length p) → M.YarnConstitutiveState S
    -- Cell widths and pick advances are NOT inferred from the lift word.
    -- Their effective physical coordinates must be calibrated by the producer.
    loomWarpPitch : Fin n → Length S
    loomPickAdvance : Fin (length p) → Length S
    warpFeedTension : Fin (length p) → Fin n → Tension S
    weftFeedTension : Fin (length p) → Tension S
    relaxedWarpPitch : Fin (length p) → Fin n → Length S
    relaxedWeftPitch : Fin (length p) → Fin n → Length S
    relaxedWarpTension : Fin (length p) → Fin n → Tension S
    relaxedWeftTension : Fin (length p) → Fin n → Tension S

open SpatialControl public

record PitchDensityLaw {S : Set}
  (multiply : S → S → S) (one : S)
  (pitch : Length S) : Set where
  field
    density : ThreadDensity S
    reciprocal : multiply (D.magnitude density) (D.magnitude pitch) ≡ one

open PitchDensityLaw public

densityTimesPitchDimensionless :
  D.inverseLengthDimension D.⊗ᴰ D.lengthDimension ≡ D.dimensionless
densityTimesPitchDimensionless = D.inverseLengthTimesLength

record RelaxedDensity {S : Set} {n : Nat}
  {p : J.JacquardProgram n} (control : SpatialControl {S} p)
  (multiply : S → S → S) (one : S) : Set where
  field
    endsPerWidth : (i : Fin (length p)) (j : Fin n) →
      PitchDensityLaw multiply one (relaxedWarpPitch control i j)
    picksPerLength : (i : Fin (length p)) (j : Fin n) →
      PitchDensityLaw multiply one (relaxedWeftPitch control i j)

-- Compile/read back the actual topology of the SAME physical control.
compiledSpatialRows : ∀ {S n} {p : J.JacquardProgram n}
  (a : SpatialControl {S} p) →
  J.executeSchedule (J.compile p) ≡ JP.wovenRows (physical a)
compiledSpatialRows {p = p} a =
  trans (J.compilePreservesExecution p)
    (sym (JP.wovenRowsAreProgramExecution (physical a)))

-- Simple exact control: identical lift program does not determine pitch.
-- Natural numbers stand for lengths in a common discrete unit.
data PitchCase : Set where
  narrow wide : PitchCase

liftProgram : PitchCase → J.JacquardProgram 1
liftProgram _ = J.liftMask (λ _ → true) ∷ []

pitchUnits : PitchCase → Nat
pitchUnits narrow = 1
pitchUnits wide = 2

sameProgram : liftProgram narrow ≡ liftProgram wide
sameProgram = refl

differentPitch : pitchUnits narrow ≡ pitchUnits wide → ⊥
differentPitch ()

programCannotDeterminePitch :
  ((x y : PitchCase) → liftProgram x ≡ liftProgram y →
    pitchUnits x ≡ pitchUnits y) → ⊥
programCannotDeterminePitch f = differentPitch (f narrow wide sameProgram)

-- This witness is information-theoretic, not a claim that any particular
-- loom can execute both configurations. Machine feasibility, positivity,
-- full yarn geometry, constitutive response and specimen validation remain
-- actual producer obligations. Knit and printed lattices are separate
-- process realizations and must not be identified with lift masks.
