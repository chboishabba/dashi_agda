module DASHI.Foundations.BishopPiNivenOriginalPhaseExact where

-- Recover the ACTUAL phase bodies rather than reopen old assumptions.
-- This module has no phase parameter. Native kernel acceptance pending.
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Real as R
import RealProperties as RP
import DASHI.Foundations.BishopConcreteElementaryCutsetExact as Concrete
import DASHI.Foundations.BishopMachinArctanConstructionExact as Machin
import DASHI.Analysis.BishopOriginalMachinCayleyEndpointExact as Endpoint
import DASHI.Analysis.BishopMachinCayleyNativeProductFirstZeroExact as Native
import DASHI.Analysis.BishopMachinPiGlobalSineSignFromTwoBallExact as Global
import DASHI.Analysis.BishopMachinFirstPositiveSineZeroFromNativePhaseExact as First
import DASHI.Analysis.BishopImaginaryProductPythagoreanReuseExact as Product
import DASHI.Analysis.BishopSinePositiveTwoBallFromCubicExact as Cubic
import DASHI.Physics.YangMills.BalabanBishopSineTwoBallCubicLowerExact as Two
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
import DASHI.Moonshine.CM163BishopHecke41OriginalGlobalAcceptanceExact as Original
import DASHI.Foundations.BishopChudnovskyNativeRealExact as Chud

inputs : Round11.BishopCutset
inputs = Concrete.concreteCutset

firstZero : First.SourceMachinFirstPositiveSineZero inputs
firstZero = Endpoint.originalFirstZero inputs

sinB cosB : R.ℝ → R.ℝ
sinB = Product.sinB inputs
cosB = Product.cosB inputs

endpoints : (R._≃_ (sinB Machin.bishopMachinPi) R.0ℝ) ×
  (R._≃_ (cosB Machin.bishopMachinPi) (R.-_ R.1ℝ))
endpoints = Product.round11MachinTrigEndpointFromImaginaryProduct inputs
  (Native.originalNativeImaginaryExpProduct inputs) (Endpoint.originalQuarterEquality inputs)

sinePositive : First.NativeSinePositiveBeforeMachinPi inputs
sinePositive = Global.round11SinePositiveBeforeMachinPi inputs
  (Native.originalNativeImaginaryExpProduct inputs) (Endpoint.originalQuarterEquality inputs)

modulus : ∀ x → (R._≤_ (R.∣ cosB x ∣) R.1ℝ) × (R._≤_ (R.∣ sinB x ∣) R.1ℝ)
modulus = Product.round11ModulusFromImaginaryProduct inputs
  (Native.originalNativeImaginaryExpProduct inputs)

-- Quantitative lower bound for the Niven central mesh, stronger than
-- merely the first-zero statement. Actual source cubic proof reused.
sineLower : ∀ x → R.NonNegative x → R._≤_ (R.∣_∣ x) Two.bishopTwo →
  R._≤_ (R._*_ x Two.bishopOneThird) (sinB x)
sineLower x xNN inside = RP.≤-trans
  (RP.*-mono-≤ xNN
    (RP.0≤x⇒nonNegx (RP.<⇒≤ Cubic.positiveOneThird))
    RP.≤-refl (Cubic.oneThirdBelowSineFactor x xNN inside))
  (RP.≤-respˡ-≃ (RP.≃-symm (Cubic.cubicSineLowerFactors x))
    (Two.sineCubicLowerTwoBall (record
      { Two.ConcreteTwoBallSineInputs.termIdentification = Round11.concreteTermIdentification inputs
      ; Two.ConcreteTwoBallSineInputs.valueNonnegative = xNN
      ; Two.ConcreteTwoBallSineInputs.insideTwo = inside
      })))

sameOriginalReal : R._≃_ Chud.chudnovskyReal Machin.bishopMachinPi
sameOriginalReal = Original.sameReal
