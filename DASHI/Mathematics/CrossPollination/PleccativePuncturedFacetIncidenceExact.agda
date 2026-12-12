module DASHI.Mathematics.CrossPollination.PleccativePuncturedFacetIncidenceExact where

-- Original punctured nine, original face direction/orientation codec,
-- original literal cube corners and original GF27 raw phase action.
-- Distinguish a selected four-dimensional facet atlas from the six
-- actual outer faces of the original three-dimensional cube.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (cong; trans)
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as C
import DASHI.Foundations.Base369Ternary27CornerEightExact as K
import DASHI.Foundations.Base369FaceSheetPunctureIncidenceIdentityExact as A
import DASHI.Foundations.SSPTritCarrier as S
import DASHI.Moonshine.OggSSPP2BalancedTernaryPuncturedPlaneExact as P
import DASHI.Moonshine.Griess1990Moufang81IbrahimProjective13Exact as F
import DASHI.Mathematics.CrossPollination.PleccativeGF27FrobeniusWeldExact as G
import DASHI.Reasoning.LeechPuncturedNineSiteActionsExact as R

toFace : P.PuncturedNineSheet → A.PuncturedFace8
toFace P.positiveFirstAxis = A.posZero
toFace P.negativeFirstAxis = A.negZero
toFace P.positiveSecondAxis = A.zeroPos
toFace P.negativeSecondAxis = A.zeroNeg
toFace P.positiveEqualDiagonal = A.posPos
toFace P.negativeEqualDiagonal = A.negNeg
toFace P.positiveOppositeDiagonal = A.posNeg
toFace P.negativeOppositeDiagonal = A.negPos

fromFace : A.PuncturedFace8 → P.PuncturedNineSheet
fromFace A.posZero = P.positiveFirstAxis
fromFace A.negZero = P.negativeFirstAxis
fromFace A.zeroPos = P.positiveSecondAxis
fromFace A.zeroNeg = P.negativeSecondAxis
fromFace A.posPos = P.positiveEqualDiagonal
fromFace A.negNeg = P.negativeEqualDiagonal
fromFace A.posNeg = P.positiveOppositeDiagonal
fromFace A.negPos = P.negativeOppositeDiagonal

faceLeft : ∀ p → fromFace (toFace p) ≡ p
faceLeft P.positiveFirstAxis = refl
faceLeft P.negativeFirstAxis = refl
faceLeft P.positiveSecondAxis = refl
faceLeft P.negativeSecondAxis = refl
faceLeft P.positiveEqualDiagonal = refl
faceLeft P.negativeEqualDiagonal = refl
faceLeft P.positiveOppositeDiagonal = refl
faceLeft P.negativeOppositeDiagonal = refl

faceRight : ∀ p → toFace (fromFace p) ≡ p
faceRight A.posZero = refl
faceRight A.negZero = refl
faceRight A.zeroPos = refl
faceRight A.zeroNeg = refl
faceRight A.posPos = refl
faceRight A.negNeg = refl
faceRight A.posNeg = refl
faceRight A.negPos = refl

Facet : Set
Facet = A.FaceDirection4 × A.FaceEndpointOrientation2

facet : P.PuncturedNineSheet → Facet
facet p = A.punctureToDirectionOrientation (toFace p)

-- Full state is the disjoint common-mode axis and the 24-state puncture.
data FullChart : Set where
  common : S.SSPTrit → FullChart
  active : P.PuncturedNineSheet → S.SSPTrit → FullChart

reopen : FullChart → C.Ternary27Point
reopen (common t) = C.ternary27Point t t t
reopen (active P.positiveFirstAxis t) = C.ternary27Point (F.add3 S.sspPosOne t) (F.add3 S.sspZero t) t
reopen (active P.negativeFirstAxis t) = C.ternary27Point (F.add3 S.sspNegOne t) (F.add3 S.sspZero t) t
reopen (active P.positiveSecondAxis t) = C.ternary27Point (F.add3 S.sspZero t) (F.add3 S.sspPosOne t) t
reopen (active P.negativeSecondAxis t) = C.ternary27Point (F.add3 S.sspZero t) (F.add3 S.sspNegOne t) t
reopen (active P.positiveEqualDiagonal t) = C.ternary27Point (F.add3 S.sspPosOne t) (F.add3 S.sspPosOne t) t
reopen (active P.negativeEqualDiagonal t) = C.ternary27Point (F.add3 S.sspNegOne t) (F.add3 S.sspNegOne t) t
reopen (active P.positiveOppositeDiagonal t) = C.ternary27Point (F.add3 S.sspPosOne t) (F.add3 S.sspNegOne t) t
reopen (active P.negativeOppositeDiagonal t) = C.ternary27Point (F.add3 S.sspNegOne t) (F.add3 S.sspPosOne t) t

project : C.Ternary27Point → FullChart
project (C.ternary27Point S.sspZero S.sspZero S.sspZero) = common S.sspZero
project (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = active P.positiveFirstAxis S.sspZero
project (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = active P.negativeFirstAxis S.sspZero
project (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = active P.positiveSecondAxis S.sspZero
project (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = active P.positiveEqualDiagonal S.sspZero
project (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = active P.negativeOppositeDiagonal S.sspZero
project (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = active P.negativeSecondAxis S.sspZero
project (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = active P.positiveOppositeDiagonal S.sspZero
project (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = active P.negativeEqualDiagonal S.sspZero
project (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = active P.negativeEqualDiagonal S.sspPosOne
project (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = active P.negativeSecondAxis S.sspPosOne
project (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = active P.positiveOppositeDiagonal S.sspPosOne
project (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = active P.negativeFirstAxis S.sspPosOne
project (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = common S.sspPosOne
project (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = active P.positiveFirstAxis S.sspPosOne
project (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = active P.negativeOppositeDiagonal S.sspPosOne
project (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = active P.positiveSecondAxis S.sspPosOne
project (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = active P.positiveEqualDiagonal S.sspPosOne
project (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = active P.positiveEqualDiagonal S.sspNegOne
project (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = active P.negativeOppositeDiagonal S.sspNegOne
project (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = active P.positiveSecondAxis S.sspNegOne
project (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = active P.positiveOppositeDiagonal S.sspNegOne
project (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = active P.negativeEqualDiagonal S.sspNegOne
project (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = active P.negativeSecondAxis S.sspNegOne
project (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = active P.positiveFirstAxis S.sspNegOne
project (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = active P.negativeFirstAxis S.sspNegOne
project (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = common S.sspNegOne

projectReopens : ∀ x → reopen (project x) ≡ x
projectReopens (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
projectReopens (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
projectReopens (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
projectReopens (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
projectReopens (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
projectReopens (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
projectReopens (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
projectReopens (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
projectReopens (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
projectReopens (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
projectReopens (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
projectReopens (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
projectReopens (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
projectReopens (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
projectReopens (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
projectReopens (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
projectReopens (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
projectReopens (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
projectReopens (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
projectReopens (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
projectReopens (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
projectReopens (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
projectReopens (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
projectReopens (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
projectReopens (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
projectReopens (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
projectReopens (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

reopenProjects : ∀ x → project (reopen x) ≡ x
reopenProjects (common S.sspZero) = refl
reopenProjects (common S.sspPosOne) = refl
reopenProjects (common S.sspNegOne) = refl
reopenProjects (active P.positiveFirstAxis S.sspZero) = refl
reopenProjects (active P.positiveFirstAxis S.sspPosOne) = refl
reopenProjects (active P.positiveFirstAxis S.sspNegOne) = refl
reopenProjects (active P.negativeFirstAxis S.sspZero) = refl
reopenProjects (active P.negativeFirstAxis S.sspPosOne) = refl
reopenProjects (active P.negativeFirstAxis S.sspNegOne) = refl
reopenProjects (active P.positiveSecondAxis S.sspZero) = refl
reopenProjects (active P.positiveSecondAxis S.sspPosOne) = refl
reopenProjects (active P.positiveSecondAxis S.sspNegOne) = refl
reopenProjects (active P.negativeSecondAxis S.sspZero) = refl
reopenProjects (active P.negativeSecondAxis S.sspPosOne) = refl
reopenProjects (active P.negativeSecondAxis S.sspNegOne) = refl
reopenProjects (active P.positiveEqualDiagonal S.sspZero) = refl
reopenProjects (active P.positiveEqualDiagonal S.sspPosOne) = refl
reopenProjects (active P.positiveEqualDiagonal S.sspNegOne) = refl
reopenProjects (active P.negativeEqualDiagonal S.sspZero) = refl
reopenProjects (active P.negativeEqualDiagonal S.sspPosOne) = refl
reopenProjects (active P.negativeEqualDiagonal S.sspNegOne) = refl
reopenProjects (active P.positiveOppositeDiagonal S.sspZero) = refl
reopenProjects (active P.positiveOppositeDiagonal S.sspPosOne) = refl
reopenProjects (active P.positiveOppositeDiagonal S.sspNegOne) = refl
reopenProjects (active P.negativeOppositeDiagonal S.sspZero) = refl
reopenProjects (active P.negativeOppositeDiagonal S.sspPosOne) = refl
reopenProjects (active P.negativeOppositeDiagonal S.sspNegOne) = refl

rotate : FullChart → FullChart
rotate (common t) = common t
rotate (active P.positiveFirstAxis t) = active (R.rotate3 P.positiveFirstAxis) (F.add3 t S.sspZero)
rotate (active P.negativeFirstAxis t) = active (R.rotate3 P.negativeFirstAxis) (F.add3 t S.sspZero)
rotate (active P.positiveSecondAxis t) = active (R.rotate3 P.positiveSecondAxis) (F.add3 t S.sspPosOne)
rotate (active P.negativeSecondAxis t) = active (R.rotate3 P.negativeSecondAxis) (F.add3 t S.sspNegOne)
rotate (active P.positiveEqualDiagonal t) = active (R.rotate3 P.positiveEqualDiagonal) (F.add3 t S.sspPosOne)
rotate (active P.negativeEqualDiagonal t) = active (R.rotate3 P.negativeEqualDiagonal) (F.add3 t S.sspNegOne)
rotate (active P.positiveOppositeDiagonal t) = active (R.rotate3 P.positiveOppositeDiagonal) (F.add3 t S.sspNegOne)
rotate (active P.negativeOppositeDiagonal t) = active (R.rotate3 P.negativeOppositeDiagonal) (F.add3 t S.sspPosOne)

rotationSquare : ∀ x → reopen (rotate x) ≡ G.rotateRaw (reopen x)
rotationSquare (common S.sspZero) = refl
rotationSquare (common S.sspPosOne) = refl
rotationSquare (common S.sspNegOne) = refl
rotationSquare (active P.positiveFirstAxis S.sspZero) = refl
rotationSquare (active P.positiveFirstAxis S.sspPosOne) = refl
rotationSquare (active P.positiveFirstAxis S.sspNegOne) = refl
rotationSquare (active P.negativeFirstAxis S.sspZero) = refl
rotationSquare (active P.negativeFirstAxis S.sspPosOne) = refl
rotationSquare (active P.negativeFirstAxis S.sspNegOne) = refl
rotationSquare (active P.positiveSecondAxis S.sspZero) = refl
rotationSquare (active P.positiveSecondAxis S.sspPosOne) = refl
rotationSquare (active P.positiveSecondAxis S.sspNegOne) = refl
rotationSquare (active P.negativeSecondAxis S.sspZero) = refl
rotationSquare (active P.negativeSecondAxis S.sspPosOne) = refl
rotationSquare (active P.negativeSecondAxis S.sspNegOne) = refl
rotationSquare (active P.positiveEqualDiagonal S.sspZero) = refl
rotationSquare (active P.positiveEqualDiagonal S.sspPosOne) = refl
rotationSquare (active P.positiveEqualDiagonal S.sspNegOne) = refl
rotationSquare (active P.negativeEqualDiagonal S.sspZero) = refl
rotationSquare (active P.negativeEqualDiagonal S.sspPosOne) = refl
rotationSquare (active P.negativeEqualDiagonal S.sspNegOne) = refl
rotationSquare (active P.positiveOppositeDiagonal S.sspZero) = refl
rotationSquare (active P.positiveOppositeDiagonal S.sspPosOne) = refl
rotationSquare (active P.positiveOppositeDiagonal S.sspNegOne) = refl
rotationSquare (active P.negativeOppositeDiagonal S.sspZero) = refl
rotationSquare (active P.negativeOppositeDiagonal S.sspPosOne) = refl
rotationSquare (active P.negativeOppositeDiagonal S.sspNegOne) = refl

-- Nonzero common-mode carry on the two fixed relative addresses.
fixedAddressCarry : rotate (active P.positiveOppositeDiagonal S.sspZero) ≡
  active P.positiveOppositeDiagonal S.sspNegOne
fixedAddressCarry = refl

-- Literal corner incidence = original Corner3 with marked Axis3.
-- A selected equivariant chart; not a spatial adjacency isometry.
Incidence : Set
Incidence = K.Corner3 × C.Axis3

toIncidence : P.PuncturedNineSheet × S.SSPTrit → Incidence
toIncidence (P.positiveFirstAxis , S.sspZero) = (K.corner3 K.positiveOuter K.negativeOuter K.negativeOuter , C.xAxis)
toIncidence (P.positiveFirstAxis , S.sspPosOne) = (K.corner3 K.positiveOuter K.negativeOuter K.negativeOuter , C.yAxis)
toIncidence (P.positiveFirstAxis , S.sspNegOne) = (K.corner3 K.positiveOuter K.negativeOuter K.negativeOuter , C.zAxis)
toIncidence (P.negativeFirstAxis , S.sspZero) = (K.corner3 K.negativeOuter K.positiveOuter K.positiveOuter , C.xAxis)
toIncidence (P.negativeFirstAxis , S.sspPosOne) = (K.corner3 K.negativeOuter K.positiveOuter K.positiveOuter , C.zAxis)
toIncidence (P.negativeFirstAxis , S.sspNegOne) = (K.corner3 K.negativeOuter K.positiveOuter K.positiveOuter , C.yAxis)
toIncidence (P.positiveSecondAxis , S.sspZero) = (K.corner3 K.negativeOuter K.positiveOuter K.negativeOuter , C.yAxis)
toIncidence (P.positiveSecondAxis , S.sspPosOne) = (K.corner3 K.negativeOuter K.positiveOuter K.negativeOuter , C.zAxis)
toIncidence (P.positiveSecondAxis , S.sspNegOne) = (K.corner3 K.negativeOuter K.positiveOuter K.negativeOuter , C.xAxis)
toIncidence (P.negativeSecondAxis , S.sspZero) = (K.corner3 K.positiveOuter K.negativeOuter K.positiveOuter , C.yAxis)
toIncidence (P.negativeSecondAxis , S.sspPosOne) = (K.corner3 K.positiveOuter K.negativeOuter K.positiveOuter , C.xAxis)
toIncidence (P.negativeSecondAxis , S.sspNegOne) = (K.corner3 K.positiveOuter K.negativeOuter K.positiveOuter , C.zAxis)
toIncidence (P.positiveEqualDiagonal , S.sspZero) = (K.corner3 K.positiveOuter K.positiveOuter K.negativeOuter , C.yAxis)
toIncidence (P.positiveEqualDiagonal , S.sspPosOne) = (K.corner3 K.positiveOuter K.positiveOuter K.negativeOuter , C.xAxis)
toIncidence (P.positiveEqualDiagonal , S.sspNegOne) = (K.corner3 K.positiveOuter K.positiveOuter K.negativeOuter , C.zAxis)
toIncidence (P.negativeEqualDiagonal , S.sspZero) = (K.corner3 K.negativeOuter K.negativeOuter K.positiveOuter , C.yAxis)
toIncidence (P.negativeEqualDiagonal , S.sspPosOne) = (K.corner3 K.negativeOuter K.negativeOuter K.positiveOuter , C.zAxis)
toIncidence (P.negativeEqualDiagonal , S.sspNegOne) = (K.corner3 K.negativeOuter K.negativeOuter K.positiveOuter , C.xAxis)
toIncidence (P.positiveOppositeDiagonal , S.sspZero) = (K.corner3 K.positiveOuter K.positiveOuter K.positiveOuter , C.zAxis)
toIncidence (P.positiveOppositeDiagonal , S.sspPosOne) = (K.corner3 K.positiveOuter K.positiveOuter K.positiveOuter , C.yAxis)
toIncidence (P.positiveOppositeDiagonal , S.sspNegOne) = (K.corner3 K.positiveOuter K.positiveOuter K.positiveOuter , C.xAxis)
toIncidence (P.negativeOppositeDiagonal , S.sspZero) = (K.corner3 K.negativeOuter K.negativeOuter K.negativeOuter , C.zAxis)
toIncidence (P.negativeOppositeDiagonal , S.sspPosOne) = (K.corner3 K.negativeOuter K.negativeOuter K.negativeOuter , C.xAxis)
toIncidence (P.negativeOppositeDiagonal , S.sspNegOne) = (K.corner3 K.negativeOuter K.negativeOuter K.negativeOuter , C.yAxis)

fromIncidence : Incidence → P.PuncturedNineSheet × S.SSPTrit
fromIncidence (K.corner3 K.negativeOuter K.negativeOuter K.negativeOuter , C.xAxis) = P.negativeOppositeDiagonal , S.sspPosOne
fromIncidence (K.corner3 K.negativeOuter K.negativeOuter K.negativeOuter , C.yAxis) = P.negativeOppositeDiagonal , S.sspNegOne
fromIncidence (K.corner3 K.negativeOuter K.negativeOuter K.negativeOuter , C.zAxis) = P.negativeOppositeDiagonal , S.sspZero
fromIncidence (K.corner3 K.positiveOuter K.negativeOuter K.negativeOuter , C.xAxis) = P.positiveFirstAxis , S.sspZero
fromIncidence (K.corner3 K.positiveOuter K.negativeOuter K.negativeOuter , C.yAxis) = P.positiveFirstAxis , S.sspPosOne
fromIncidence (K.corner3 K.positiveOuter K.negativeOuter K.negativeOuter , C.zAxis) = P.positiveFirstAxis , S.sspNegOne
fromIncidence (K.corner3 K.negativeOuter K.positiveOuter K.negativeOuter , C.xAxis) = P.positiveSecondAxis , S.sspNegOne
fromIncidence (K.corner3 K.negativeOuter K.positiveOuter K.negativeOuter , C.yAxis) = P.positiveSecondAxis , S.sspZero
fromIncidence (K.corner3 K.negativeOuter K.positiveOuter K.negativeOuter , C.zAxis) = P.positiveSecondAxis , S.sspPosOne
fromIncidence (K.corner3 K.positiveOuter K.positiveOuter K.negativeOuter , C.xAxis) = P.positiveEqualDiagonal , S.sspPosOne
fromIncidence (K.corner3 K.positiveOuter K.positiveOuter K.negativeOuter , C.yAxis) = P.positiveEqualDiagonal , S.sspZero
fromIncidence (K.corner3 K.positiveOuter K.positiveOuter K.negativeOuter , C.zAxis) = P.positiveEqualDiagonal , S.sspNegOne
fromIncidence (K.corner3 K.negativeOuter K.negativeOuter K.positiveOuter , C.xAxis) = P.negativeEqualDiagonal , S.sspNegOne
fromIncidence (K.corner3 K.negativeOuter K.negativeOuter K.positiveOuter , C.yAxis) = P.negativeEqualDiagonal , S.sspZero
fromIncidence (K.corner3 K.negativeOuter K.negativeOuter K.positiveOuter , C.zAxis) = P.negativeEqualDiagonal , S.sspPosOne
fromIncidence (K.corner3 K.positiveOuter K.negativeOuter K.positiveOuter , C.xAxis) = P.negativeSecondAxis , S.sspPosOne
fromIncidence (K.corner3 K.positiveOuter K.negativeOuter K.positiveOuter , C.yAxis) = P.negativeSecondAxis , S.sspZero
fromIncidence (K.corner3 K.positiveOuter K.negativeOuter K.positiveOuter , C.zAxis) = P.negativeSecondAxis , S.sspNegOne
fromIncidence (K.corner3 K.negativeOuter K.positiveOuter K.positiveOuter , C.xAxis) = P.negativeFirstAxis , S.sspZero
fromIncidence (K.corner3 K.negativeOuter K.positiveOuter K.positiveOuter , C.yAxis) = P.negativeFirstAxis , S.sspNegOne
fromIncidence (K.corner3 K.negativeOuter K.positiveOuter K.positiveOuter , C.zAxis) = P.negativeFirstAxis , S.sspPosOne
fromIncidence (K.corner3 K.positiveOuter K.positiveOuter K.positiveOuter , C.xAxis) = P.positiveOppositeDiagonal , S.sspNegOne
fromIncidence (K.corner3 K.positiveOuter K.positiveOuter K.positiveOuter , C.yAxis) = P.positiveOppositeDiagonal , S.sspPosOne
fromIncidence (K.corner3 K.positiveOuter K.positiveOuter K.positiveOuter , C.zAxis) = P.positiveOppositeDiagonal , S.sspZero

incidenceLeft : ∀ x → fromIncidence (toIncidence x) ≡ x
incidenceLeft (P.positiveFirstAxis , S.sspZero) = refl
incidenceLeft (P.positiveFirstAxis , S.sspPosOne) = refl
incidenceLeft (P.positiveFirstAxis , S.sspNegOne) = refl
incidenceLeft (P.negativeFirstAxis , S.sspZero) = refl
incidenceLeft (P.negativeFirstAxis , S.sspPosOne) = refl
incidenceLeft (P.negativeFirstAxis , S.sspNegOne) = refl
incidenceLeft (P.positiveSecondAxis , S.sspZero) = refl
incidenceLeft (P.positiveSecondAxis , S.sspPosOne) = refl
incidenceLeft (P.positiveSecondAxis , S.sspNegOne) = refl
incidenceLeft (P.negativeSecondAxis , S.sspZero) = refl
incidenceLeft (P.negativeSecondAxis , S.sspPosOne) = refl
incidenceLeft (P.negativeSecondAxis , S.sspNegOne) = refl
incidenceLeft (P.positiveEqualDiagonal , S.sspZero) = refl
incidenceLeft (P.positiveEqualDiagonal , S.sspPosOne) = refl
incidenceLeft (P.positiveEqualDiagonal , S.sspNegOne) = refl
incidenceLeft (P.negativeEqualDiagonal , S.sspZero) = refl
incidenceLeft (P.negativeEqualDiagonal , S.sspPosOne) = refl
incidenceLeft (P.negativeEqualDiagonal , S.sspNegOne) = refl
incidenceLeft (P.positiveOppositeDiagonal , S.sspZero) = refl
incidenceLeft (P.positiveOppositeDiagonal , S.sspPosOne) = refl
incidenceLeft (P.positiveOppositeDiagonal , S.sspNegOne) = refl
incidenceLeft (P.negativeOppositeDiagonal , S.sspZero) = refl
incidenceLeft (P.negativeOppositeDiagonal , S.sspPosOne) = refl
incidenceLeft (P.negativeOppositeDiagonal , S.sspNegOne) = refl

incidenceRight : ∀ x → toIncidence (fromIncidence x) ≡ x
incidenceRight (K.corner3 K.negativeOuter K.negativeOuter K.negativeOuter , C.xAxis) = refl
incidenceRight (K.corner3 K.negativeOuter K.negativeOuter K.negativeOuter , C.yAxis) = refl
incidenceRight (K.corner3 K.negativeOuter K.negativeOuter K.negativeOuter , C.zAxis) = refl
incidenceRight (K.corner3 K.positiveOuter K.negativeOuter K.negativeOuter , C.xAxis) = refl
incidenceRight (K.corner3 K.positiveOuter K.negativeOuter K.negativeOuter , C.yAxis) = refl
incidenceRight (K.corner3 K.positiveOuter K.negativeOuter K.negativeOuter , C.zAxis) = refl
incidenceRight (K.corner3 K.negativeOuter K.positiveOuter K.negativeOuter , C.xAxis) = refl
incidenceRight (K.corner3 K.negativeOuter K.positiveOuter K.negativeOuter , C.yAxis) = refl
incidenceRight (K.corner3 K.negativeOuter K.positiveOuter K.negativeOuter , C.zAxis) = refl
incidenceRight (K.corner3 K.positiveOuter K.positiveOuter K.negativeOuter , C.xAxis) = refl
incidenceRight (K.corner3 K.positiveOuter K.positiveOuter K.negativeOuter , C.yAxis) = refl
incidenceRight (K.corner3 K.positiveOuter K.positiveOuter K.negativeOuter , C.zAxis) = refl
incidenceRight (K.corner3 K.negativeOuter K.negativeOuter K.positiveOuter , C.xAxis) = refl
incidenceRight (K.corner3 K.negativeOuter K.negativeOuter K.positiveOuter , C.yAxis) = refl
incidenceRight (K.corner3 K.negativeOuter K.negativeOuter K.positiveOuter , C.zAxis) = refl
incidenceRight (K.corner3 K.positiveOuter K.negativeOuter K.positiveOuter , C.xAxis) = refl
incidenceRight (K.corner3 K.positiveOuter K.negativeOuter K.positiveOuter , C.yAxis) = refl
incidenceRight (K.corner3 K.positiveOuter K.negativeOuter K.positiveOuter , C.zAxis) = refl
incidenceRight (K.corner3 K.negativeOuter K.positiveOuter K.positiveOuter , C.xAxis) = refl
incidenceRight (K.corner3 K.negativeOuter K.positiveOuter K.positiveOuter , C.yAxis) = refl
incidenceRight (K.corner3 K.negativeOuter K.positiveOuter K.positiveOuter , C.zAxis) = refl
incidenceRight (K.corner3 K.positiveOuter K.positiveOuter K.positiveOuter , C.xAxis) = refl
incidenceRight (K.corner3 K.positiveOuter K.positiveOuter K.positiveOuter , C.yAxis) = refl
incidenceRight (K.corner3 K.positiveOuter K.positiveOuter K.positiveOuter , C.zAxis) = refl

axisNext : C.Axis3 → C.Axis3
axisNext C.xAxis = C.yAxis
axisNext C.yAxis = C.zAxis
axisNext C.zAxis = C.xAxis

rotateIncidence : Incidence → Incidence
rotateIncidence (K.corner3 x y z , i) = K.corner3 z x y , axisNext i

rotateActive : P.PuncturedNineSheet × S.SSPTrit → P.PuncturedNineSheet × S.SSPTrit
rotateActive (P.positiveFirstAxis , t) = R.rotate3 P.positiveFirstAxis , F.add3 t S.sspZero
rotateActive (P.negativeFirstAxis , t) = R.rotate3 P.negativeFirstAxis , F.add3 t S.sspZero
rotateActive (P.positiveSecondAxis , t) = R.rotate3 P.positiveSecondAxis , F.add3 t S.sspPosOne
rotateActive (P.negativeSecondAxis , t) = R.rotate3 P.negativeSecondAxis , F.add3 t S.sspNegOne
rotateActive (P.positiveEqualDiagonal , t) = R.rotate3 P.positiveEqualDiagonal , F.add3 t S.sspPosOne
rotateActive (P.negativeEqualDiagonal , t) = R.rotate3 P.negativeEqualDiagonal , F.add3 t S.sspNegOne
rotateActive (P.positiveOppositeDiagonal , t) = R.rotate3 P.positiveOppositeDiagonal , F.add3 t S.sspNegOne
rotateActive (P.negativeOppositeDiagonal , t) = R.rotate3 P.negativeOppositeDiagonal , F.add3 t S.sspPosOne

incidenceRotation : ∀ x → toIncidence (rotateActive x) ≡ rotateIncidence (toIncidence x)
incidenceRotation (P.positiveFirstAxis , S.sspZero) = refl
incidenceRotation (P.positiveFirstAxis , S.sspPosOne) = refl
incidenceRotation (P.positiveFirstAxis , S.sspNegOne) = refl
incidenceRotation (P.negativeFirstAxis , S.sspZero) = refl
incidenceRotation (P.negativeFirstAxis , S.sspPosOne) = refl
incidenceRotation (P.negativeFirstAxis , S.sspNegOne) = refl
incidenceRotation (P.positiveSecondAxis , S.sspZero) = refl
incidenceRotation (P.positiveSecondAxis , S.sspPosOne) = refl
incidenceRotation (P.positiveSecondAxis , S.sspNegOne) = refl
incidenceRotation (P.negativeSecondAxis , S.sspZero) = refl
incidenceRotation (P.negativeSecondAxis , S.sspPosOne) = refl
incidenceRotation (P.negativeSecondAxis , S.sspNegOne) = refl
incidenceRotation (P.positiveEqualDiagonal , S.sspZero) = refl
incidenceRotation (P.positiveEqualDiagonal , S.sspPosOne) = refl
incidenceRotation (P.positiveEqualDiagonal , S.sspNegOne) = refl
incidenceRotation (P.negativeEqualDiagonal , S.sspZero) = refl
incidenceRotation (P.negativeEqualDiagonal , S.sspPosOne) = refl
incidenceRotation (P.negativeEqualDiagonal , S.sspNegOne) = refl
incidenceRotation (P.positiveOppositeDiagonal , S.sspZero) = refl
incidenceRotation (P.positiveOppositeDiagonal , S.sspPosOne) = refl
incidenceRotation (P.positiveOppositeDiagonal , S.sspNegOne) = refl
incidenceRotation (P.negativeOppositeDiagonal , S.sspZero) = refl
incidenceRotation (P.negativeOppositeDiagonal , S.sspPosOne) = refl
incidenceRotation (P.negativeOppositeDiagonal , S.sspNegOne) = refl


-- Original three coordinate references (marked incident axes).
-- Changing charts reopens the same raw point; no arbitrary phase gauge.
rhoCube : ∀ x → G.rotateRaw (G.rotateRaw (G.rotateRaw x)) ≡ x
rhoCube (C.ternary27Point p n t) = refl

anchorEncode : C.Axis3 → C.Ternary27Point → FullChart
anchorEncode C.xAxis x = project (G.rotateRaw (G.rotateRaw x))
anchorEncode C.yAxis x = project (G.rotateRaw x)
anchorEncode C.zAxis x = project x

anchorDecode : C.Axis3 → FullChart → C.Ternary27Point
anchorDecode C.xAxis x = G.rotateRaw (reopen x)
anchorDecode C.yAxis x = G.rotateRaw (G.rotateRaw (reopen x))
anchorDecode C.zAxis x = reopen x

anchorLeft : ∀ i x → anchorDecode i (anchorEncode i x) ≡ x
anchorLeft C.xAxis x =
  trans (cong G.rotateRaw (projectReopens (G.rotateRaw (G.rotateRaw x)))) (rhoCube x)
anchorLeft C.yAxis x =
  trans (cong (λ v → G.rotateRaw (G.rotateRaw v)) (projectReopens (G.rotateRaw x))) (rhoCube x)
anchorLeft C.zAxis x = projectReopens x

anchorRight : ∀ i s → anchorEncode i (anchorDecode i s) ≡ s
anchorRight C.xAxis s = trans (cong project (rhoCube (reopen s))) (reopenProjects s)
anchorRight C.yAxis s = trans (cong project (rhoCube (reopen s))) (reopenProjects s)
anchorRight C.zAxis s = reopenProjects s

transition : C.Axis3 → C.Axis3 → FullChart → FullChart
transition i j s = anchorEncode j (anchorDecode i s)

transitionIdentity : ∀ i s → transition i i s ≡ s
transitionIdentity = anchorRight

transitionComposition : ∀ i j k s → transition j k (transition i j s) ≡ transition i k s
transitionComposition i j k s =
  cong (anchorEncode k) (anchorLeft j (anchorDecode i s))

transitionReopens : ∀ i j s → anchorDecode j (transition i j s) ≡ anchorDecode i s
transitionReopens i j s = anchorLeft j (anchorDecode i s)
