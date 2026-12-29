module DASHI.Mathematics.CrossPollination.EisensteinRamifiedNineWeilWeldExact where

-- Reuse the original characteristic-three Jordan and finite Weil owners.
-- Classical lattice/Weil geometry; DASHI finite coordinate comparison only.
-- Not an identification with actual geometric elliptic torsion.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_,_)
import DASHI.Mathematics.Topology.AlexanderHornedC3ModularJordanF3Exact as J
import DASHI.Moonshine.OggSSPEllipticNineWeilHeisenbergFiniteActionExact as W

toF : J.F3 → W.F3
toF J.f0 = W.z
toF J.f1 = W.p
toF J.f2 = W.m

fromF : W.F3 → J.F3
fromF W.z = J.f0
fromF W.p = J.f1
fromF W.m = J.f2

raw : J.V2 → W.V
raw (J.v2 x y) = toF x , toF y

-- det +1: (x,y) -> (x,x+y).
symplecticChart : J.V2 → W.V
symplecticChart (J.v2 x y) = toF x , toF (J._+3_ x y)

inverseChart : W.V → J.V2
inverseChart (a , b) = J.v2 (fromF a) (J._-3_ (fromF b) (fromF a))

chartRoundtrip : (v : J.V2) → inverseChart (symplecticChart v) ≡ v
chartRoundtrip (J.v2 J.f0 J.f0) = refl
chartRoundtrip (J.v2 J.f0 J.f1) = refl
chartRoundtrip (J.v2 J.f0 J.f2) = refl
chartRoundtrip (J.v2 J.f1 J.f0) = refl
chartRoundtrip (J.v2 J.f1 J.f1) = refl
chartRoundtrip (J.v2 J.f1 J.f2) = refl
chartRoundtrip (J.v2 J.f2 J.f0) = refl
chartRoundtrip (J.v2 J.f2 J.f1) = refl
chartRoundtrip (J.v2 J.f2 J.f2) = refl

chartRoundtripReverse : (v : W.V) → symplecticChart (inverseChart v) ≡ v
chartRoundtripReverse (W.z , W.z) = refl
chartRoundtripReverse (W.z , W.p) = refl
chartRoundtripReverse (W.z , W.m) = refl
chartRoundtripReverse (W.p , W.z) = refl
chartRoundtripReverse (W.p , W.p) = refl
chartRoundtripReverse (W.p , W.m) = refl
chartRoundtripReverse (W.m , W.z) = refl
chartRoundtripReverse (W.m , W.p) = refl
chartRoundtripReverse (W.m , W.m) = refl

rotationIsInverseShear : (v : J.V2) → symplecticChart (J.A v) ≡ W.shearInverse (symplecticChart v)
rotationIsInverseShear (J.v2 J.f0 J.f0) = refl
rotationIsInverseShear (J.v2 J.f0 J.f1) = refl
rotationIsInverseShear (J.v2 J.f0 J.f2) = refl
rotationIsInverseShear (J.v2 J.f1 J.f0) = refl
rotationIsInverseShear (J.v2 J.f1 J.f1) = refl
rotationIsInverseShear (J.v2 J.f1 J.f2) = refl
rotationIsInverseShear (J.v2 J.f2 J.f0) = refl
rotationIsInverseShear (J.v2 J.f2 J.f1) = refl
rotationIsInverseShear (J.v2 J.f2 J.f2) = refl

chartPreservesPairing : (v w : J.V2) → W.omega (symplecticChart v) (symplecticChart w) ≡ W.omega (raw v) (raw w)
chartPreservesPairing (J.v2 J.f0 J.f0) (J.v2 J.f0 J.f0) = refl
chartPreservesPairing (J.v2 J.f0 J.f0) (J.v2 J.f0 J.f1) = refl
chartPreservesPairing (J.v2 J.f0 J.f0) (J.v2 J.f0 J.f2) = refl
chartPreservesPairing (J.v2 J.f0 J.f0) (J.v2 J.f1 J.f0) = refl
chartPreservesPairing (J.v2 J.f0 J.f0) (J.v2 J.f1 J.f1) = refl
chartPreservesPairing (J.v2 J.f0 J.f0) (J.v2 J.f1 J.f2) = refl
chartPreservesPairing (J.v2 J.f0 J.f0) (J.v2 J.f2 J.f0) = refl
chartPreservesPairing (J.v2 J.f0 J.f0) (J.v2 J.f2 J.f1) = refl
chartPreservesPairing (J.v2 J.f0 J.f0) (J.v2 J.f2 J.f2) = refl
chartPreservesPairing (J.v2 J.f0 J.f1) (J.v2 J.f0 J.f0) = refl
chartPreservesPairing (J.v2 J.f0 J.f1) (J.v2 J.f0 J.f1) = refl
chartPreservesPairing (J.v2 J.f0 J.f1) (J.v2 J.f0 J.f2) = refl
chartPreservesPairing (J.v2 J.f0 J.f1) (J.v2 J.f1 J.f0) = refl
chartPreservesPairing (J.v2 J.f0 J.f1) (J.v2 J.f1 J.f1) = refl
chartPreservesPairing (J.v2 J.f0 J.f1) (J.v2 J.f1 J.f2) = refl
chartPreservesPairing (J.v2 J.f0 J.f1) (J.v2 J.f2 J.f0) = refl
chartPreservesPairing (J.v2 J.f0 J.f1) (J.v2 J.f2 J.f1) = refl
chartPreservesPairing (J.v2 J.f0 J.f1) (J.v2 J.f2 J.f2) = refl
chartPreservesPairing (J.v2 J.f0 J.f2) (J.v2 J.f0 J.f0) = refl
chartPreservesPairing (J.v2 J.f0 J.f2) (J.v2 J.f0 J.f1) = refl
chartPreservesPairing (J.v2 J.f0 J.f2) (J.v2 J.f0 J.f2) = refl
chartPreservesPairing (J.v2 J.f0 J.f2) (J.v2 J.f1 J.f0) = refl
chartPreservesPairing (J.v2 J.f0 J.f2) (J.v2 J.f1 J.f1) = refl
chartPreservesPairing (J.v2 J.f0 J.f2) (J.v2 J.f1 J.f2) = refl
chartPreservesPairing (J.v2 J.f0 J.f2) (J.v2 J.f2 J.f0) = refl
chartPreservesPairing (J.v2 J.f0 J.f2) (J.v2 J.f2 J.f1) = refl
chartPreservesPairing (J.v2 J.f0 J.f2) (J.v2 J.f2 J.f2) = refl
chartPreservesPairing (J.v2 J.f1 J.f0) (J.v2 J.f0 J.f0) = refl
chartPreservesPairing (J.v2 J.f1 J.f0) (J.v2 J.f0 J.f1) = refl
chartPreservesPairing (J.v2 J.f1 J.f0) (J.v2 J.f0 J.f2) = refl
chartPreservesPairing (J.v2 J.f1 J.f0) (J.v2 J.f1 J.f0) = refl
chartPreservesPairing (J.v2 J.f1 J.f0) (J.v2 J.f1 J.f1) = refl
chartPreservesPairing (J.v2 J.f1 J.f0) (J.v2 J.f1 J.f2) = refl
chartPreservesPairing (J.v2 J.f1 J.f0) (J.v2 J.f2 J.f0) = refl
chartPreservesPairing (J.v2 J.f1 J.f0) (J.v2 J.f2 J.f1) = refl
chartPreservesPairing (J.v2 J.f1 J.f0) (J.v2 J.f2 J.f2) = refl
chartPreservesPairing (J.v2 J.f1 J.f1) (J.v2 J.f0 J.f0) = refl
chartPreservesPairing (J.v2 J.f1 J.f1) (J.v2 J.f0 J.f1) = refl
chartPreservesPairing (J.v2 J.f1 J.f1) (J.v2 J.f0 J.f2) = refl
chartPreservesPairing (J.v2 J.f1 J.f1) (J.v2 J.f1 J.f0) = refl
chartPreservesPairing (J.v2 J.f1 J.f1) (J.v2 J.f1 J.f1) = refl
chartPreservesPairing (J.v2 J.f1 J.f1) (J.v2 J.f1 J.f2) = refl
chartPreservesPairing (J.v2 J.f1 J.f1) (J.v2 J.f2 J.f0) = refl
chartPreservesPairing (J.v2 J.f1 J.f1) (J.v2 J.f2 J.f1) = refl
chartPreservesPairing (J.v2 J.f1 J.f1) (J.v2 J.f2 J.f2) = refl
chartPreservesPairing (J.v2 J.f1 J.f2) (J.v2 J.f0 J.f0) = refl
chartPreservesPairing (J.v2 J.f1 J.f2) (J.v2 J.f0 J.f1) = refl
chartPreservesPairing (J.v2 J.f1 J.f2) (J.v2 J.f0 J.f2) = refl
chartPreservesPairing (J.v2 J.f1 J.f2) (J.v2 J.f1 J.f0) = refl
chartPreservesPairing (J.v2 J.f1 J.f2) (J.v2 J.f1 J.f1) = refl
chartPreservesPairing (J.v2 J.f1 J.f2) (J.v2 J.f1 J.f2) = refl
chartPreservesPairing (J.v2 J.f1 J.f2) (J.v2 J.f2 J.f0) = refl
chartPreservesPairing (J.v2 J.f1 J.f2) (J.v2 J.f2 J.f1) = refl
chartPreservesPairing (J.v2 J.f1 J.f2) (J.v2 J.f2 J.f2) = refl
chartPreservesPairing (J.v2 J.f2 J.f0) (J.v2 J.f0 J.f0) = refl
chartPreservesPairing (J.v2 J.f2 J.f0) (J.v2 J.f0 J.f1) = refl
chartPreservesPairing (J.v2 J.f2 J.f0) (J.v2 J.f0 J.f2) = refl
chartPreservesPairing (J.v2 J.f2 J.f0) (J.v2 J.f1 J.f0) = refl
chartPreservesPairing (J.v2 J.f2 J.f0) (J.v2 J.f1 J.f1) = refl
chartPreservesPairing (J.v2 J.f2 J.f0) (J.v2 J.f1 J.f2) = refl
chartPreservesPairing (J.v2 J.f2 J.f0) (J.v2 J.f2 J.f0) = refl
chartPreservesPairing (J.v2 J.f2 J.f0) (J.v2 J.f2 J.f1) = refl
chartPreservesPairing (J.v2 J.f2 J.f0) (J.v2 J.f2 J.f2) = refl
chartPreservesPairing (J.v2 J.f2 J.f1) (J.v2 J.f0 J.f0) = refl
chartPreservesPairing (J.v2 J.f2 J.f1) (J.v2 J.f0 J.f1) = refl
chartPreservesPairing (J.v2 J.f2 J.f1) (J.v2 J.f0 J.f2) = refl
chartPreservesPairing (J.v2 J.f2 J.f1) (J.v2 J.f1 J.f0) = refl
chartPreservesPairing (J.v2 J.f2 J.f1) (J.v2 J.f1 J.f1) = refl
chartPreservesPairing (J.v2 J.f2 J.f1) (J.v2 J.f1 J.f2) = refl
chartPreservesPairing (J.v2 J.f2 J.f1) (J.v2 J.f2 J.f0) = refl
chartPreservesPairing (J.v2 J.f2 J.f1) (J.v2 J.f2 J.f1) = refl
chartPreservesPairing (J.v2 J.f2 J.f1) (J.v2 J.f2 J.f2) = refl
chartPreservesPairing (J.v2 J.f2 J.f2) (J.v2 J.f0 J.f0) = refl
chartPreservesPairing (J.v2 J.f2 J.f2) (J.v2 J.f0 J.f1) = refl
chartPreservesPairing (J.v2 J.f2 J.f2) (J.v2 J.f0 J.f2) = refl
chartPreservesPairing (J.v2 J.f2 J.f2) (J.v2 J.f1 J.f0) = refl
chartPreservesPairing (J.v2 J.f2 J.f2) (J.v2 J.f1 J.f1) = refl
chartPreservesPairing (J.v2 J.f2 J.f2) (J.v2 J.f1 J.f2) = refl
chartPreservesPairing (J.v2 J.f2 J.f2) (J.v2 J.f2 J.f0) = refl
chartPreservesPairing (J.v2 J.f2 J.f2) (J.v2 J.f2 J.f1) = refl
chartPreservesPairing (J.v2 J.f2 J.f2) (J.v2 J.f2 J.f2) = refl

-- Positive shear requires reversing the second chart coordinate.
positiveShearChart : J.V2 → W.V
positiveShearChart v = W.reflect (symplecticChart v)

rotationIsPositiveShear : (v : J.V2) → positiveShearChart (J.A v) ≡ W.shear (positiveShearChart v)
rotationIsPositiveShear (J.v2 J.f0 J.f0) = refl
rotationIsPositiveShear (J.v2 J.f0 J.f1) = refl
rotationIsPositiveShear (J.v2 J.f0 J.f2) = refl
rotationIsPositiveShear (J.v2 J.f1 J.f0) = refl
rotationIsPositiveShear (J.v2 J.f1 J.f1) = refl
rotationIsPositiveShear (J.v2 J.f1 J.f2) = refl
rotationIsPositiveShear (J.v2 J.f2 J.f0) = refl
rotationIsPositiveShear (J.v2 J.f2 J.f1) = refl
rotationIsPositiveShear (J.v2 J.f2 J.f2) = refl

positiveChartReversesPairing : (v w : J.V2) → W.omega (positiveShearChart v) (positiveShearChart w) ≡ W.neg (W.omega (raw v) (raw w))
positiveChartReversesPairing (J.v2 J.f0 J.f0) (J.v2 J.f0 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f0) (J.v2 J.f0 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f0) (J.v2 J.f0 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f0) (J.v2 J.f1 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f0) (J.v2 J.f1 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f0) (J.v2 J.f1 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f0) (J.v2 J.f2 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f0) (J.v2 J.f2 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f0) (J.v2 J.f2 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f1) (J.v2 J.f0 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f1) (J.v2 J.f0 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f1) (J.v2 J.f0 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f1) (J.v2 J.f1 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f1) (J.v2 J.f1 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f1) (J.v2 J.f1 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f1) (J.v2 J.f2 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f1) (J.v2 J.f2 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f1) (J.v2 J.f2 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f2) (J.v2 J.f0 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f2) (J.v2 J.f0 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f2) (J.v2 J.f0 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f2) (J.v2 J.f1 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f2) (J.v2 J.f1 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f2) (J.v2 J.f1 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f2) (J.v2 J.f2 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f2) (J.v2 J.f2 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f0 J.f2) (J.v2 J.f2 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f0) (J.v2 J.f0 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f0) (J.v2 J.f0 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f0) (J.v2 J.f0 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f0) (J.v2 J.f1 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f0) (J.v2 J.f1 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f0) (J.v2 J.f1 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f0) (J.v2 J.f2 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f0) (J.v2 J.f2 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f0) (J.v2 J.f2 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f1) (J.v2 J.f0 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f1) (J.v2 J.f0 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f1) (J.v2 J.f0 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f1) (J.v2 J.f1 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f1) (J.v2 J.f1 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f1) (J.v2 J.f1 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f1) (J.v2 J.f2 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f1) (J.v2 J.f2 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f1) (J.v2 J.f2 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f2) (J.v2 J.f0 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f2) (J.v2 J.f0 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f2) (J.v2 J.f0 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f2) (J.v2 J.f1 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f2) (J.v2 J.f1 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f2) (J.v2 J.f1 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f2) (J.v2 J.f2 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f2) (J.v2 J.f2 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f1 J.f2) (J.v2 J.f2 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f0) (J.v2 J.f0 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f0) (J.v2 J.f0 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f0) (J.v2 J.f0 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f0) (J.v2 J.f1 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f0) (J.v2 J.f1 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f0) (J.v2 J.f1 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f0) (J.v2 J.f2 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f0) (J.v2 J.f2 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f0) (J.v2 J.f2 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f1) (J.v2 J.f0 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f1) (J.v2 J.f0 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f1) (J.v2 J.f0 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f1) (J.v2 J.f1 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f1) (J.v2 J.f1 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f1) (J.v2 J.f1 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f1) (J.v2 J.f2 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f1) (J.v2 J.f2 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f1) (J.v2 J.f2 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f2) (J.v2 J.f0 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f2) (J.v2 J.f0 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f2) (J.v2 J.f0 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f2) (J.v2 J.f1 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f2) (J.v2 J.f1 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f2) (J.v2 J.f1 J.f2) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f2) (J.v2 J.f2 J.f0) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f2) (J.v2 J.f2 J.f1) = refl
positiveChartReversesPairing (J.v2 J.f2 J.f2) (J.v2 J.f2 J.f2) = refl
