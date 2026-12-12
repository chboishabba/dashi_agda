{-# OPTIONS --safe #-}
module DASHI.Physics.Motors.SmithFilsingerPlanetaryInternalFaceWorkExact where

-- Signed rational work: cancel the SAME two directed internal wave
-- tranches. Never replace outer forcing by fixed internal incidence.
-- Finite identity only; field equations and measurement separate.

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring

internalWaveCancellation :
  (outerIn outerOut down up sheet lower : ℚ) →
  ((outerIn + up) - (outerOut + down)) +
  ((down - up) - (sheet + lower))
  ≡ (outerIn - outerOut) - (sheet + lower)
internalWaveCancellation a b c d e f = Ring.solve-∀ a b c d e f

-- Exact rational signed residual, before any integer-work quantization.
-- Positive residual means input minus accounted outputs/storage.
-- No exact equality of rational and integer work is assumed.
boundaryResidual : (ni ci no co initial final load loss : ℚ) → ℚ
boundaryResidual ni ci no co i z l h =
  ((ni + ci) + i) - (l + (h + (no + (co + z))))

terminalPartitionResidual :
  (ni ci no co initial final load loss : ℚ) →
  ((load + co) - ci) - (ni - (no + loss))
    ≡ (initial - final) - boundaryResidual ni ci no co initial final load loss
terminalPartitionResidual ni ci no co i z l h =
  Ring.solve-∀ ni ci no co i z l h

-- If estimated net and partition have independent signed errors,
-- their difference includes BOTH; equality of rounded outputs is
-- not a certificate. Actual error interval and units are external.
signedReadoutError :
  (net partition netError partitionError : ℚ) →
  (net + netError) - (partition + partitionError)
    ≡ (net - partition) + (netError - partitionError)
signedReadoutError n p e f = Ring.solve-∀ n p e f

-- Moving neutral frame scalar triple product (one cyclic component).
-- The other components follow by cyclic permutation. In the stated
-- nonrelativistic chart J.E = J.(E+u cross B) + u.(J cross B).
-- Constitutive conversion of relative work to heat is separate.
neutralFrameWorkComponent :
  (j e u b v c : ℚ) →
  j * e ≡ j * (e + (u * b - v * c)) + (v * (j * c) - u * (j * b))
neutralFrameWorkComponent j e u b v c = Ring.solve-∀ j e u b v c

-- Arbitrary (not necessarily orthogonal) large/residual split.
-- Both cross terms remain until a same-measure proof cancels them.
mixedScaleWork :
  (e f b c : ℚ) →
  (e + f) * (b + c) ≡ (e * b + e * c) + (f * b + f * c)
mixedScaleWork e f b c = Ring.solve-∀ e f b c
