module DASHI.Interop.NonaryJProjective13ChartExact where

-- Reuse the actual decimal completion and native projective axis carrier.
-- Classical PG(2,3) affine chart + line at infinity.
-- Chosen first-coordinate affine chart x=1; chosen mark [0:1:0].
-- The finite Fricke complement is NOT the spatial antipode. In particular
-- ordinary d4 is the old plane centre, while existing complement pairs d0/j9.
-- No action equivalence is claimed merely from the selected set chart.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; _+_)
import DASHI.Biology.NonaryCompletionPhaseQuotientExact as J
import DASHI.Unified.HyperfabricPunctured27Projective13OrientationExact as PG
import DASHI.Foundations.JPlusOneMarkedUnitExtension as Mark
import DASHI.Foundations.SSPTritCarrier as T

data JPlusThree : Set where
  existing : J.DecimalCompletionState → JPlusThree
  infinityMinus infinityPlus infinityZ : JPlusThree

toAxis : JPlusThree → PG.Axis13
toAxis (existing J.d0) = PG.cornerPMM
toAxis (existing J.d1) = PG.faceXYpm
toAxis (existing J.d2) = PG.cornerPMP
toAxis (existing J.d3) = PG.faceXZpm
toAxis (existing J.d4) = PG.axisX
toAxis (existing J.d5) = PG.faceXZpp
toAxis (existing J.d6) = PG.cornerPPM
toAxis (existing J.d7) = PG.faceXYpp
toAxis (existing J.d8) = PG.cornerPPP
toAxis (existing J.j9) = PG.axisY
toAxis infinityMinus = PG.faceYZpm
toAxis infinityPlus = PG.faceYZpp
toAxis infinityZ = PG.axisZ

fromAxis : PG.Axis13 → JPlusThree
fromAxis PG.cornerPMM = existing J.d0
fromAxis PG.faceXYpm = existing J.d1
fromAxis PG.cornerPMP = existing J.d2
fromAxis PG.faceXZpm = existing J.d3
fromAxis PG.axisX = existing J.d4
fromAxis PG.faceXZpp = existing J.d5
fromAxis PG.cornerPPM = existing J.d6
fromAxis PG.faceXYpp = existing J.d7
fromAxis PG.cornerPPP = existing J.d8
fromAxis PG.axisY = existing J.j9
fromAxis PG.faceYZpm = infinityMinus
fromAxis PG.faceYZpp = infinityPlus
fromAxis PG.axisZ = infinityZ

fromTo : (x : JPlusThree) → fromAxis (toAxis x) ≡ x
fromTo (existing J.d0) = refl
fromTo (existing J.d1) = refl
fromTo (existing J.d2) = refl
fromTo (existing J.d3) = refl
fromTo (existing J.d4) = refl
fromTo (existing J.d5) = refl
fromTo (existing J.d6) = refl
fromTo (existing J.d7) = refl
fromTo (existing J.d8) = refl
fromTo (existing J.j9) = refl
fromTo infinityMinus = refl
fromTo infinityPlus = refl
fromTo infinityZ = refl

toFrom : (x : PG.Axis13) → toAxis (fromAxis x) ≡ x
toFrom PG.cornerPMM = refl
toFrom PG.faceXYpm = refl
toFrom PG.cornerPMP = refl
toFrom PG.faceXZpm = refl
toFrom PG.axisX = refl
toFrom PG.faceXZpp = refl
toFrom PG.cornerPPM = refl
toFrom PG.faceXYpp = refl
toFrom PG.cornerPPP = refl
toFrom PG.axisY = refl
toFrom PG.faceYZpm = refl
toFrom PG.faceYZpp = refl
toFrom PG.axisZ = refl

-- The native nine ordinary channels form the x=1 affine chart in their
-- original lexicographic order. The tenth channel is a selected point at infinity.
markedAtInfinity : toAxis (existing J.j9) ≡ PG.axisY
markedAtInfinity = refl

ordinaryCentreAtAffineOrigin : toAxis (existing J.d4) ≡ PG.axisX
ordinaryCentreAtAffineOrigin = refl

JPlusThreeCount : Mark.J-stage-carrier + 3 ≡ 13
JPlusThreeCount = refl

-- Reuse the existing +1 schema separately: a cardinal unit is not a trit
-- or a tryte value space. One further mark yields eleven, not thirteen.
JPlusOneCount : Mark.J-stage-carrier + 1 ≡ Mark.J-stage-extended
JPlusOneCount = Mark.stageCarrierPlusOneExact
