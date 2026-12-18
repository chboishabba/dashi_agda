module DASHI.Reasoning.TrialecticReflectionSynthesisTransportExact where

-- Selected rechart of the native three retained trits of the AB
-- complement to the original encounter cube; the two directed trits
-- are independent retained residuals. No identification with fitted
-- HEPData coordinates or logical truth signs is implied.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_)
import DASHI.Algebra.Trit as T
import DASHI.Foundations.SSPTritCarrier as SSP
import DASHI.Codec.TriadicPAdicCodec as K
import DASHI.Reasoning.Trialectic369DyadicLocalComplementFactorizationExact as L
import DASHI.Reasoning.TrialecticKernel5ReflectionCodecExact as R
import DASHI.Reasoning.DialecticXYInteractionZTransportExact as XY
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as Cube
open K using ([]ᵥ; _∷ᵥ_)

encounter : K.Kernel 3 → XY.DialecticEncounter27
encounter (a ∷ᵥ b ∷ᵥ c ∷ᵥ []ᵥ) =
  XY.fromCanonicalCube (Cube.ternary27Point (SSP.fromTrit a) (SSP.fromTrit b) (SSP.fromTrit c))

retained : XY.DialecticEncounter27 → K.Kernel 3
retained e with XY.toCanonicalCube e
... | Cube.ternary27Point a b c = SSP.toTrit a ∷ᵥ SSP.toTrit b ∷ᵥ SSP.toTrit c ∷ᵥ []ᵥ

retainedRound : (v : K.Kernel 3) → retained (encounter v) ≡ v
retainedRound (a ∷ᵥ b ∷ᵥ c ∷ᵥ []ᵥ)
  rewrite XY.positionCubeRoundTrip (Cube.ternary27Point (SSP.fromTrit a) (SSP.fromTrit b) (SSP.fromTrit c))
        | SSP.toTrit-fromTrit a | SSP.toTrit-fromTrit b | SSP.toTrit-fromTrit c = refl

-- Explicit finite transport uses original declared synthesis rule.
applyRule : XY.DialecticInteractionRule → R.ReflectionChart → R.ReflectionChart
applyRule rule (R.chart p residual) =
  R.chart (retained (XY.transportXY rule
    (XY.xDialecticPosition (encounter p)) (XY.yDialecticPosition (encounter p)))) residual

ruleKeepsDirected : (rule : XY.DialecticInteractionRule) (c : R.ReflectionChart) →
  R.ReflectionChart.residual (applyRule rule c) ≡ R.ReflectionChart.residual c
ruleKeepsDirected rule (R.chart p r) = refl

stepKernel : XY.DialecticInteractionRule → L.Kernel5 → L.Kernel5
stepKernel rule k = R.decode (applyRule rule (R.encode k))

ruleCommutes : (rule : XY.DialecticInteractionRule) (k : L.Kernel5) →
  R.encode (stepKernel rule k) ≡ applyRule rule (R.encode k)
ruleCommutes rule k = R.encodeDecode (applyRule rule (R.encode k))

-- Exact reversible receipt of the old retained coordinate, even when
-- synthesis overwrites the old Z; no implicit information destruction.
stepWithTrace : XY.DialecticInteractionRule → L.Kernel5 → L.Kernel5 × K.Kernel 3
stepWithTrace rule k = stepKernel rule k , R.ReflectionChart.retained (R.encode k)

reopen : L.Kernel5 × K.Kernel 3 → L.Kernel5
reopen (k , old) = R.decode (R.chart old (R.ReflectionChart.residual (R.encode k)))

reopenExact : (rule : XY.DialecticInteractionRule) (k : L.Kernel5) →
  reopen (stepWithTrace rule k) ≡ k
reopenExact rule k with R.encode k | R.decodeEncode k
... | R.chart p r | oldRound
  rewrite R.encodeDecode (applyRule rule (R.chart p r)) = oldRound
