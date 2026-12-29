module DASHI.Mathematics.CrossPollination.PleccativeLiteralSquare24Exact where

-- Actual original binary four-cube face ports. A square has two fixed
-- axes and two free axes. The selected incidence orientation assigns
-- each square to ONE of its two incident cubic facets, three per facet.
-- This is an explicit equivariant chart, not an isometry of raw F3^3.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_)
import DASHI.Cognition.PNF.X369BinaryOuterT27HyperfabricExact as B
import DASHI.Foundations.Base369FaceSheetPunctureIncidenceIdentityExact as A
import DASHI.Foundations.SSPTritCarrier as S
import DASHI.Moonshine.OggSSPP2BalancedTernaryPuncturedPlaneExact as N
import DASHI.Moonshine.Griess1990Moufang81IbrahimProjective13Exact as F
import DASHI.Reasoning.LeechPuncturedNineLearningBridgeExact as L
import DASHI.Mathematics.CrossPollination.PleccativePuncturedFacetIncidenceExact as P

Active : Set
Active = N.PuncturedNineSheet × S.SSPTrit

toSquare : Active → B.Face4
toSquare (N.positiveFirstAxis , S.sspZero) = (B.face4 (B.fixed true) (B.fixed true) B.free B.free)
toSquare (N.negativeFirstAxis , S.sspZero) = (B.face4 (B.fixed false) (B.fixed false) B.free B.free)
toSquare (N.positiveSecondAxis , S.sspZero) = (B.face4 B.free (B.fixed true) (B.fixed false) B.free)
toSquare (N.positiveEqualDiagonal , S.sspZero) = (B.face4 B.free B.free (B.fixed true) (B.fixed true))
toSquare (N.negativeOppositeDiagonal , S.sspZero) = (B.face4 (B.fixed false) B.free B.free (B.fixed false))
toSquare (N.negativeSecondAxis , S.sspZero) = (B.face4 B.free (B.fixed false) (B.fixed true) B.free)
toSquare (N.positiveOppositeDiagonal , S.sspZero) = (B.face4 (B.fixed true) B.free B.free (B.fixed true))
toSquare (N.negativeEqualDiagonal , S.sspZero) = (B.face4 B.free B.free (B.fixed false) (B.fixed false))
toSquare (N.negativeEqualDiagonal , S.sspPosOne) = (B.face4 (B.fixed true) B.free (B.fixed false) B.free)
toSquare (N.negativeSecondAxis , S.sspPosOne) = (B.face4 B.free (B.fixed false) B.free (B.fixed true))
toSquare (N.positiveOppositeDiagonal , S.sspPosOne) = (B.face4 B.free B.free (B.fixed false) (B.fixed true))
toSquare (N.negativeFirstAxis , S.sspPosOne) = (B.face4 (B.fixed false) B.free B.free (B.fixed true))
toSquare (N.positiveFirstAxis , S.sspPosOne) = (B.face4 (B.fixed true) (B.fixed false) B.free B.free)
toSquare (N.negativeOppositeDiagonal , S.sspPosOne) = (B.face4 B.free (B.fixed false) B.free (B.fixed false))
toSquare (N.positiveSecondAxis , S.sspPosOne) = (B.face4 B.free (B.fixed true) (B.fixed true) B.free)
toSquare (N.positiveEqualDiagonal , S.sspPosOne) = (B.face4 (B.fixed true) B.free (B.fixed true) B.free)
toSquare (N.positiveEqualDiagonal , S.sspNegOne) = (B.face4 (B.fixed false) B.free (B.fixed true) B.free)
toSquare (N.negativeOppositeDiagonal , S.sspNegOne) = (B.face4 B.free B.free (B.fixed true) (B.fixed false))
toSquare (N.positiveSecondAxis , S.sspNegOne) = (B.face4 B.free (B.fixed true) B.free (B.fixed false))
toSquare (N.positiveOppositeDiagonal , S.sspNegOne) = (B.face4 B.free (B.fixed true) B.free (B.fixed true))
toSquare (N.negativeEqualDiagonal , S.sspNegOne) = (B.face4 (B.fixed false) B.free (B.fixed false) B.free)
toSquare (N.negativeSecondAxis , S.sspNegOne) = (B.face4 B.free (B.fixed false) (B.fixed false) B.free)
toSquare (N.positiveFirstAxis , S.sspNegOne) = (B.face4 (B.fixed true) B.free B.free (B.fixed false))
toSquare (N.negativeFirstAxis , S.sspNegOne) = (B.face4 (B.fixed false) (B.fixed true) B.free B.free)

fromSquare : B.Face4 → Maybe Active
fromSquare (B.face4 (B.fixed true) (B.fixed true) B.free B.free) = just (N.positiveFirstAxis , S.sspZero)
fromSquare (B.face4 (B.fixed false) (B.fixed false) B.free B.free) = just (N.negativeFirstAxis , S.sspZero)
fromSquare (B.face4 B.free (B.fixed true) (B.fixed false) B.free) = just (N.positiveSecondAxis , S.sspZero)
fromSquare (B.face4 B.free B.free (B.fixed true) (B.fixed true)) = just (N.positiveEqualDiagonal , S.sspZero)
fromSquare (B.face4 (B.fixed false) B.free B.free (B.fixed false)) = just (N.negativeOppositeDiagonal , S.sspZero)
fromSquare (B.face4 B.free (B.fixed false) (B.fixed true) B.free) = just (N.negativeSecondAxis , S.sspZero)
fromSquare (B.face4 (B.fixed true) B.free B.free (B.fixed true)) = just (N.positiveOppositeDiagonal , S.sspZero)
fromSquare (B.face4 B.free B.free (B.fixed false) (B.fixed false)) = just (N.negativeEqualDiagonal , S.sspZero)
fromSquare (B.face4 (B.fixed true) B.free (B.fixed false) B.free) = just (N.negativeEqualDiagonal , S.sspPosOne)
fromSquare (B.face4 B.free (B.fixed false) B.free (B.fixed true)) = just (N.negativeSecondAxis , S.sspPosOne)
fromSquare (B.face4 B.free B.free (B.fixed false) (B.fixed true)) = just (N.positiveOppositeDiagonal , S.sspPosOne)
fromSquare (B.face4 (B.fixed false) B.free B.free (B.fixed true)) = just (N.negativeFirstAxis , S.sspPosOne)
fromSquare (B.face4 (B.fixed true) (B.fixed false) B.free B.free) = just (N.positiveFirstAxis , S.sspPosOne)
fromSquare (B.face4 B.free (B.fixed false) B.free (B.fixed false)) = just (N.negativeOppositeDiagonal , S.sspPosOne)
fromSquare (B.face4 B.free (B.fixed true) (B.fixed true) B.free) = just (N.positiveSecondAxis , S.sspPosOne)
fromSquare (B.face4 (B.fixed true) B.free (B.fixed true) B.free) = just (N.positiveEqualDiagonal , S.sspPosOne)
fromSquare (B.face4 (B.fixed false) B.free (B.fixed true) B.free) = just (N.positiveEqualDiagonal , S.sspNegOne)
fromSquare (B.face4 B.free B.free (B.fixed true) (B.fixed false)) = just (N.negativeOppositeDiagonal , S.sspNegOne)
fromSquare (B.face4 B.free (B.fixed true) B.free (B.fixed false)) = just (N.positiveSecondAxis , S.sspNegOne)
fromSquare (B.face4 B.free (B.fixed true) B.free (B.fixed true)) = just (N.positiveOppositeDiagonal , S.sspNegOne)
fromSquare (B.face4 (B.fixed false) B.free (B.fixed false) B.free) = just (N.negativeEqualDiagonal , S.sspNegOne)
fromSquare (B.face4 B.free (B.fixed false) (B.fixed false) B.free) = just (N.negativeSecondAxis , S.sspNegOne)
fromSquare (B.face4 (B.fixed true) B.free B.free (B.fixed false)) = just (N.positiveFirstAxis , S.sspNegOne)
fromSquare (B.face4 (B.fixed false) (B.fixed true) B.free B.free) = just (N.negativeFirstAxis , S.sspNegOne)
fromSquare _ = nothing

squareReopens : ∀ x → fromSquare (toSquare x) ≡ just x
squareReopens (N.positiveFirstAxis , S.sspZero) = refl
squareReopens (N.negativeFirstAxis , S.sspZero) = refl
squareReopens (N.positiveSecondAxis , S.sspZero) = refl
squareReopens (N.positiveEqualDiagonal , S.sspZero) = refl
squareReopens (N.negativeOppositeDiagonal , S.sspZero) = refl
squareReopens (N.negativeSecondAxis , S.sspZero) = refl
squareReopens (N.positiveOppositeDiagonal , S.sspZero) = refl
squareReopens (N.negativeEqualDiagonal , S.sspZero) = refl
squareReopens (N.negativeEqualDiagonal , S.sspPosOne) = refl
squareReopens (N.negativeSecondAxis , S.sspPosOne) = refl
squareReopens (N.positiveOppositeDiagonal , S.sspPosOne) = refl
squareReopens (N.negativeFirstAxis , S.sspPosOne) = refl
squareReopens (N.positiveFirstAxis , S.sspPosOne) = refl
squareReopens (N.negativeOppositeDiagonal , S.sspPosOne) = refl
squareReopens (N.positiveSecondAxis , S.sspPosOne) = refl
squareReopens (N.positiveEqualDiagonal , S.sspPosOne) = refl
squareReopens (N.positiveEqualDiagonal , S.sspNegOne) = refl
squareReopens (N.negativeOppositeDiagonal , S.sspNegOne) = refl
squareReopens (N.positiveSecondAxis , S.sspNegOne) = refl
squareReopens (N.positiveOppositeDiagonal , S.sspNegOne) = refl
squareReopens (N.negativeEqualDiagonal , S.sspNegOne) = refl
squareReopens (N.negativeSecondAxis , S.sspNegOne) = refl
squareReopens (N.positiveFirstAxis , S.sspNegOne) = refl
squareReopens (N.negativeFirstAxis , S.sspNegOne) = refl

-- In phase-oriented basis the first three axes cycle, the fourth
-- is fixed. Relative to the ORIGINAL endpoint conventions, axis 2
-- reverses sign on entering and leaving it.
flip : B.FaceAxis → B.FaceAxis
flip B.free = B.free
flip (B.fixed true) = B.fixed false
flip (B.fixed false) = B.fixed true

rotateFace : B.Face4 → B.Face4
rotateFace (B.face4 a b c d) = B.face4 (flip c) a (flip b) d

antipodeFace : B.Face4 → B.Face4
antipodeFace (B.face4 a b c d) = B.face4 (flip a) (flip b) (flip c) (flip d)

antipodeActive : Active → Active
antipodeActive (p , t) = L.oppositePoint p , F.neg3 t

squareRotation : ∀ x → toSquare (P.rotateActive x) ≡ rotateFace (toSquare x)
squareRotation (N.positiveFirstAxis , S.sspZero) = refl
squareRotation (N.negativeFirstAxis , S.sspZero) = refl
squareRotation (N.positiveSecondAxis , S.sspZero) = refl
squareRotation (N.positiveEqualDiagonal , S.sspZero) = refl
squareRotation (N.negativeOppositeDiagonal , S.sspZero) = refl
squareRotation (N.negativeSecondAxis , S.sspZero) = refl
squareRotation (N.positiveOppositeDiagonal , S.sspZero) = refl
squareRotation (N.negativeEqualDiagonal , S.sspZero) = refl
squareRotation (N.negativeEqualDiagonal , S.sspPosOne) = refl
squareRotation (N.negativeSecondAxis , S.sspPosOne) = refl
squareRotation (N.positiveOppositeDiagonal , S.sspPosOne) = refl
squareRotation (N.negativeFirstAxis , S.sspPosOne) = refl
squareRotation (N.positiveFirstAxis , S.sspPosOne) = refl
squareRotation (N.negativeOppositeDiagonal , S.sspPosOne) = refl
squareRotation (N.positiveSecondAxis , S.sspPosOne) = refl
squareRotation (N.positiveEqualDiagonal , S.sspPosOne) = refl
squareRotation (N.positiveEqualDiagonal , S.sspNegOne) = refl
squareRotation (N.negativeOppositeDiagonal , S.sspNegOne) = refl
squareRotation (N.positiveSecondAxis , S.sspNegOne) = refl
squareRotation (N.positiveOppositeDiagonal , S.sspNegOne) = refl
squareRotation (N.negativeEqualDiagonal , S.sspNegOne) = refl
squareRotation (N.negativeSecondAxis , S.sspNegOne) = refl
squareRotation (N.positiveFirstAxis , S.sspNegOne) = refl
squareRotation (N.negativeFirstAxis , S.sspNegOne) = refl

squareAntipode : ∀ x → toSquare (antipodeActive x) ≡ antipodeFace (toSquare x)
squareAntipode (N.positiveFirstAxis , S.sspZero) = refl
squareAntipode (N.negativeFirstAxis , S.sspZero) = refl
squareAntipode (N.positiveSecondAxis , S.sspZero) = refl
squareAntipode (N.positiveEqualDiagonal , S.sspZero) = refl
squareAntipode (N.negativeOppositeDiagonal , S.sspZero) = refl
squareAntipode (N.negativeSecondAxis , S.sspZero) = refl
squareAntipode (N.positiveOppositeDiagonal , S.sspZero) = refl
squareAntipode (N.negativeEqualDiagonal , S.sspZero) = refl
squareAntipode (N.negativeEqualDiagonal , S.sspPosOne) = refl
squareAntipode (N.negativeSecondAxis , S.sspPosOne) = refl
squareAntipode (N.positiveOppositeDiagonal , S.sspPosOne) = refl
squareAntipode (N.negativeFirstAxis , S.sspPosOne) = refl
squareAntipode (N.positiveFirstAxis , S.sspPosOne) = refl
squareAntipode (N.negativeOppositeDiagonal , S.sspPosOne) = refl
squareAntipode (N.positiveSecondAxis , S.sspPosOne) = refl
squareAntipode (N.positiveEqualDiagonal , S.sspPosOne) = refl
squareAntipode (N.positiveEqualDiagonal , S.sspNegOne) = refl
squareAntipode (N.negativeOppositeDiagonal , S.sspNegOne) = refl
squareAntipode (N.positiveSecondAxis , S.sspNegOne) = refl
squareAntipode (N.positiveOppositeDiagonal , S.sspNegOne) = refl
squareAntipode (N.negativeEqualDiagonal , S.sspNegOne) = refl
squareAntipode (N.negativeSecondAxis , S.sspNegOne) = refl
squareAntipode (N.positiveFirstAxis , S.sspNegOne) = refl
squareAntipode (N.negativeFirstAxis , S.sspNegOne) = refl

axisAt : A.FaceDirection4 → B.Face4 → B.FaceAxis
axisAt A.horizontalDirection (B.face4 a b c d) = a
axisAt A.verticalDirection (B.face4 a b c d) = b
axisAt A.positiveDiagonalDirection (B.face4 a b c d) = c
axisAt A.negativeDiagonalDirection (B.face4 a b c d) = d

orientationBit : A.FaceEndpointOrientation2 → Bool
orientationBit A.negativeEndpoint = false
orientationBit A.positiveEndpoint = true

-- Exact incidence in the original Face4 axis convention.
incident : P.Facet → B.Face4 → Set
incident (d , e) f = axisAt d f ≡ B.fixed (orientationBit e)

squareIncident : ∀ p t → incident (P.facet p) (toSquare (p , t))
squareIncident N.positiveFirstAxis S.sspZero = refl
squareIncident N.negativeFirstAxis S.sspZero = refl
squareIncident N.positiveSecondAxis S.sspZero = refl
squareIncident N.positiveEqualDiagonal S.sspZero = refl
squareIncident N.negativeOppositeDiagonal S.sspZero = refl
squareIncident N.negativeSecondAxis S.sspZero = refl
squareIncident N.positiveOppositeDiagonal S.sspZero = refl
squareIncident N.negativeEqualDiagonal S.sspZero = refl
squareIncident N.negativeEqualDiagonal S.sspPosOne = refl
squareIncident N.negativeSecondAxis S.sspPosOne = refl
squareIncident N.positiveOppositeDiagonal S.sspPosOne = refl
squareIncident N.negativeFirstAxis S.sspPosOne = refl
squareIncident N.positiveFirstAxis S.sspPosOne = refl
squareIncident N.negativeOppositeDiagonal S.sspPosOne = refl
squareIncident N.positiveSecondAxis S.sspPosOne = refl
squareIncident N.positiveEqualDiagonal S.sspPosOne = refl
squareIncident N.positiveEqualDiagonal S.sspNegOne = refl
squareIncident N.negativeOppositeDiagonal S.sspNegOne = refl
squareIncident N.positiveSecondAxis S.sspNegOne = refl
squareIncident N.positiveOppositeDiagonal S.sspNegOne = refl
squareIncident N.negativeEqualDiagonal S.sspNegOne = refl
squareIncident N.negativeSecondAxis S.sspNegOne = refl
squareIncident N.positiveFirstAxis S.sspNegOne = refl
squareIncident N.negativeFirstAxis S.sspNegOne = refl

-- Decoder is partial precisely because not every face of the full
-- cubical atlas is a square. The original 27 full state and common
-- axis remain in P.FullChart; only the active 24 have square ports.

fixedCount : B.FaceAxis → Nat
fixedCount B.free = 0
fixedCount (B.fixed b) = 1

squareCount : B.Face4 → Nat
squareCount (B.face4 a b c d) =
  fixedCount a + fixedCount b + fixedCount c + fixedCount d

isLiteralSquare : ∀ x → squareCount (toSquare x) ≡ 2
isLiteralSquare (N.positiveFirstAxis , S.sspZero) = refl
isLiteralSquare (N.negativeFirstAxis , S.sspZero) = refl
isLiteralSquare (N.positiveSecondAxis , S.sspZero) = refl
isLiteralSquare (N.positiveEqualDiagonal , S.sspZero) = refl
isLiteralSquare (N.negativeOppositeDiagonal , S.sspZero) = refl
isLiteralSquare (N.negativeSecondAxis , S.sspZero) = refl
isLiteralSquare (N.positiveOppositeDiagonal , S.sspZero) = refl
isLiteralSquare (N.negativeEqualDiagonal , S.sspZero) = refl
isLiteralSquare (N.negativeEqualDiagonal , S.sspPosOne) = refl
isLiteralSquare (N.negativeSecondAxis , S.sspPosOne) = refl
isLiteralSquare (N.positiveOppositeDiagonal , S.sspPosOne) = refl
isLiteralSquare (N.negativeFirstAxis , S.sspPosOne) = refl
isLiteralSquare (N.positiveFirstAxis , S.sspPosOne) = refl
isLiteralSquare (N.negativeOppositeDiagonal , S.sspPosOne) = refl
isLiteralSquare (N.positiveSecondAxis , S.sspPosOne) = refl
isLiteralSquare (N.positiveEqualDiagonal , S.sspPosOne) = refl
isLiteralSquare (N.positiveEqualDiagonal , S.sspNegOne) = refl
isLiteralSquare (N.negativeOppositeDiagonal , S.sspNegOne) = refl
isLiteralSquare (N.positiveSecondAxis , S.sspNegOne) = refl
isLiteralSquare (N.positiveOppositeDiagonal , S.sspNegOne) = refl
isLiteralSquare (N.negativeEqualDiagonal , S.sspNegOne) = refl
isLiteralSquare (N.negativeSecondAxis , S.sspNegOne) = refl
isLiteralSquare (N.positiveFirstAxis , S.sspNegOne) = refl
isLiteralSquare (N.negativeFirstAxis , S.sspNegOne) = refl

-- All 81 original Face4 codes, including the 57 nonsquares.
-- Exhaustiveness is with respect to the actual fixed/free geometry.
squareComplete : ∀ f → squareCount f ≡ 2 → Σ Active (λ x → toSquare x ≡ f)
squareComplete (B.face4 B.free B.free B.free B.free) ()
squareComplete (B.face4 B.free B.free B.free (B.fixed false)) ()
squareComplete (B.face4 B.free B.free B.free (B.fixed true)) ()
squareComplete (B.face4 B.free B.free (B.fixed false) B.free) ()
squareComplete (B.face4 B.free B.free (B.fixed false) (B.fixed false)) eq = (N.negativeEqualDiagonal , S.sspZero) , refl
squareComplete (B.face4 B.free B.free (B.fixed false) (B.fixed true)) eq = (N.positiveOppositeDiagonal , S.sspPosOne) , refl
squareComplete (B.face4 B.free B.free (B.fixed true) B.free) ()
squareComplete (B.face4 B.free B.free (B.fixed true) (B.fixed false)) eq = (N.negativeOppositeDiagonal , S.sspNegOne) , refl
squareComplete (B.face4 B.free B.free (B.fixed true) (B.fixed true)) eq = (N.positiveEqualDiagonal , S.sspZero) , refl
squareComplete (B.face4 B.free (B.fixed false) B.free B.free) ()
squareComplete (B.face4 B.free (B.fixed false) B.free (B.fixed false)) eq = (N.negativeOppositeDiagonal , S.sspPosOne) , refl
squareComplete (B.face4 B.free (B.fixed false) B.free (B.fixed true)) eq = (N.negativeSecondAxis , S.sspPosOne) , refl
squareComplete (B.face4 B.free (B.fixed false) (B.fixed false) B.free) eq = (N.negativeSecondAxis , S.sspNegOne) , refl
squareComplete (B.face4 B.free (B.fixed false) (B.fixed false) (B.fixed false)) ()
squareComplete (B.face4 B.free (B.fixed false) (B.fixed false) (B.fixed true)) ()
squareComplete (B.face4 B.free (B.fixed false) (B.fixed true) B.free) eq = (N.negativeSecondAxis , S.sspZero) , refl
squareComplete (B.face4 B.free (B.fixed false) (B.fixed true) (B.fixed false)) ()
squareComplete (B.face4 B.free (B.fixed false) (B.fixed true) (B.fixed true)) ()
squareComplete (B.face4 B.free (B.fixed true) B.free B.free) ()
squareComplete (B.face4 B.free (B.fixed true) B.free (B.fixed false)) eq = (N.positiveSecondAxis , S.sspNegOne) , refl
squareComplete (B.face4 B.free (B.fixed true) B.free (B.fixed true)) eq = (N.positiveOppositeDiagonal , S.sspNegOne) , refl
squareComplete (B.face4 B.free (B.fixed true) (B.fixed false) B.free) eq = (N.positiveSecondAxis , S.sspZero) , refl
squareComplete (B.face4 B.free (B.fixed true) (B.fixed false) (B.fixed false)) ()
squareComplete (B.face4 B.free (B.fixed true) (B.fixed false) (B.fixed true)) ()
squareComplete (B.face4 B.free (B.fixed true) (B.fixed true) B.free) eq = (N.positiveSecondAxis , S.sspPosOne) , refl
squareComplete (B.face4 B.free (B.fixed true) (B.fixed true) (B.fixed false)) ()
squareComplete (B.face4 B.free (B.fixed true) (B.fixed true) (B.fixed true)) ()
squareComplete (B.face4 (B.fixed false) B.free B.free B.free) ()
squareComplete (B.face4 (B.fixed false) B.free B.free (B.fixed false)) eq = (N.negativeOppositeDiagonal , S.sspZero) , refl
squareComplete (B.face4 (B.fixed false) B.free B.free (B.fixed true)) eq = (N.negativeFirstAxis , S.sspPosOne) , refl
squareComplete (B.face4 (B.fixed false) B.free (B.fixed false) B.free) eq = (N.negativeEqualDiagonal , S.sspNegOne) , refl
squareComplete (B.face4 (B.fixed false) B.free (B.fixed false) (B.fixed false)) ()
squareComplete (B.face4 (B.fixed false) B.free (B.fixed false) (B.fixed true)) ()
squareComplete (B.face4 (B.fixed false) B.free (B.fixed true) B.free) eq = (N.positiveEqualDiagonal , S.sspNegOne) , refl
squareComplete (B.face4 (B.fixed false) B.free (B.fixed true) (B.fixed false)) ()
squareComplete (B.face4 (B.fixed false) B.free (B.fixed true) (B.fixed true)) ()
squareComplete (B.face4 (B.fixed false) (B.fixed false) B.free B.free) eq = (N.negativeFirstAxis , S.sspZero) , refl
squareComplete (B.face4 (B.fixed false) (B.fixed false) B.free (B.fixed false)) ()
squareComplete (B.face4 (B.fixed false) (B.fixed false) B.free (B.fixed true)) ()
squareComplete (B.face4 (B.fixed false) (B.fixed false) (B.fixed false) B.free) ()
squareComplete (B.face4 (B.fixed false) (B.fixed false) (B.fixed false) (B.fixed false)) ()
squareComplete (B.face4 (B.fixed false) (B.fixed false) (B.fixed false) (B.fixed true)) ()
squareComplete (B.face4 (B.fixed false) (B.fixed false) (B.fixed true) B.free) ()
squareComplete (B.face4 (B.fixed false) (B.fixed false) (B.fixed true) (B.fixed false)) ()
squareComplete (B.face4 (B.fixed false) (B.fixed false) (B.fixed true) (B.fixed true)) ()
squareComplete (B.face4 (B.fixed false) (B.fixed true) B.free B.free) eq = (N.negativeFirstAxis , S.sspNegOne) , refl
squareComplete (B.face4 (B.fixed false) (B.fixed true) B.free (B.fixed false)) ()
squareComplete (B.face4 (B.fixed false) (B.fixed true) B.free (B.fixed true)) ()
squareComplete (B.face4 (B.fixed false) (B.fixed true) (B.fixed false) B.free) ()
squareComplete (B.face4 (B.fixed false) (B.fixed true) (B.fixed false) (B.fixed false)) ()
squareComplete (B.face4 (B.fixed false) (B.fixed true) (B.fixed false) (B.fixed true)) ()
squareComplete (B.face4 (B.fixed false) (B.fixed true) (B.fixed true) B.free) ()
squareComplete (B.face4 (B.fixed false) (B.fixed true) (B.fixed true) (B.fixed false)) ()
squareComplete (B.face4 (B.fixed false) (B.fixed true) (B.fixed true) (B.fixed true)) ()
squareComplete (B.face4 (B.fixed true) B.free B.free B.free) ()
squareComplete (B.face4 (B.fixed true) B.free B.free (B.fixed false)) eq = (N.positiveFirstAxis , S.sspNegOne) , refl
squareComplete (B.face4 (B.fixed true) B.free B.free (B.fixed true)) eq = (N.positiveOppositeDiagonal , S.sspZero) , refl
squareComplete (B.face4 (B.fixed true) B.free (B.fixed false) B.free) eq = (N.negativeEqualDiagonal , S.sspPosOne) , refl
squareComplete (B.face4 (B.fixed true) B.free (B.fixed false) (B.fixed false)) ()
squareComplete (B.face4 (B.fixed true) B.free (B.fixed false) (B.fixed true)) ()
squareComplete (B.face4 (B.fixed true) B.free (B.fixed true) B.free) eq = (N.positiveEqualDiagonal , S.sspPosOne) , refl
squareComplete (B.face4 (B.fixed true) B.free (B.fixed true) (B.fixed false)) ()
squareComplete (B.face4 (B.fixed true) B.free (B.fixed true) (B.fixed true)) ()
squareComplete (B.face4 (B.fixed true) (B.fixed false) B.free B.free) eq = (N.positiveFirstAxis , S.sspPosOne) , refl
squareComplete (B.face4 (B.fixed true) (B.fixed false) B.free (B.fixed false)) ()
squareComplete (B.face4 (B.fixed true) (B.fixed false) B.free (B.fixed true)) ()
squareComplete (B.face4 (B.fixed true) (B.fixed false) (B.fixed false) B.free) ()
squareComplete (B.face4 (B.fixed true) (B.fixed false) (B.fixed false) (B.fixed false)) ()
squareComplete (B.face4 (B.fixed true) (B.fixed false) (B.fixed false) (B.fixed true)) ()
squareComplete (B.face4 (B.fixed true) (B.fixed false) (B.fixed true) B.free) ()
squareComplete (B.face4 (B.fixed true) (B.fixed false) (B.fixed true) (B.fixed false)) ()
squareComplete (B.face4 (B.fixed true) (B.fixed false) (B.fixed true) (B.fixed true)) ()
squareComplete (B.face4 (B.fixed true) (B.fixed true) B.free B.free) eq = (N.positiveFirstAxis , S.sspZero) , refl
squareComplete (B.face4 (B.fixed true) (B.fixed true) B.free (B.fixed false)) ()
squareComplete (B.face4 (B.fixed true) (B.fixed true) B.free (B.fixed true)) ()
squareComplete (B.face4 (B.fixed true) (B.fixed true) (B.fixed false) B.free) ()
squareComplete (B.face4 (B.fixed true) (B.fixed true) (B.fixed false) (B.fixed false)) ()
squareComplete (B.face4 (B.fixed true) (B.fixed true) (B.fixed false) (B.fixed true)) ()
squareComplete (B.face4 (B.fixed true) (B.fixed true) (B.fixed true) B.free) ()
squareComplete (B.face4 (B.fixed true) (B.fixed true) (B.fixed true) (B.fixed false)) ()
squareComplete (B.face4 (B.fixed true) (B.fixed true) (B.fixed true) (B.fixed true)) ()
