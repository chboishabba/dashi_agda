module DASHI.Mathematics.CrossPollination.PleccativePuncturedCentreTransportExact where

-- Reuse original punctured plane, recorded modular word and centre-only
-- residual. Do not identify geometric antipode with finite Fricke complement.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Relation.Binary.PropositionalEquality using (cong; trans)
import DASHI.Moonshine.OggSSPP2BalancedTernaryPuncturedPlaneExact as P
import DASHI.Moonshine.JInvariant369PuncturedSheetModularBraidActionExact as B
import DASHI.Moonshine.OggSSPP2TrialecticNineCentreResidualBidiExact as C
import DASHI.Biology.TriadicKernelLiftQuotientExact as T
import DASHI.Moonshine.JInvariant369BraidModularTernaryTowerExact as Tower

-- A selected lift, fixing both centre branches individually.
turn : P.DuplicatedCentreNineSheet → P.DuplicatedCentreNineSheet
turn P.lowerCentre = P.lowerCentre
turn P.upperCentre = P.upperCentre
turn (P.puncturedPoint p) = P.puncturedPoint (B.modularMatrixOnPunctured p)

geometricAntipode : P.DuplicatedCentreNineSheet → P.DuplicatedCentreNineSheet
geometricAntipode P.lowerCentre = P.lowerCentre
geometricAntipode P.upperCentre = P.upperCentre
geometricAntipode (P.puncturedPoint p) = P.puncturedPoint (B.antipode p)

turnSquare : ∀ s → turn (turn s) ≡ geometricAntipode s
turnSquare P.lowerCentre = refl
turnSquare P.upperCentre = refl
turnSquare (P.puncturedPoint p) = cong P.puncturedPoint (B.modularSquareIsAntipode p)

turnFourth : ∀ s → turn (turn (turn (turn s))) ≡ s
turnFourth P.lowerCentre = refl
turnFourth P.upperCentre = refl
turnFourth (P.puncturedPoint p) = cong P.puncturedPoint (B.modularFourthIsIdentity p)

collapseTurn : ∀ s → P.collapseDuplicatedCentre (turn s) ≡
  B.modularMatrixOnNine (P.collapseDuplicatedCentre s)
collapseTurn P.lowerCentre = refl
collapseTurn P.upperCentre = refl
collapseTurn (P.puncturedPoint p) = B.puncturedActionIsLiteralMatrix p

reopenTurn : ∀ s → C.reopenPhaseNine (C.projectToPhaseNine (turn s))
  (C.centreResidualOf (turn s)) ≡ turn s
reopenTurn s = C.reopenPhaseNineExact (turn s)

-- Same word at every precision; the mod-three order-four observation
-- is not promoted to the full integral path. Iterate the ORIGINAL word.
iterate : ∀ {n} → Nat → Tower.ModularVectorAt n → Tower.ModularVectorAt n
iterate zero v = v
iterate (suc k) v = Tower.braidWord (iterate k v)

iterateRestricts : ∀ {n} k (v : Tower.ModularVectorAt (suc n)) →
  Tower.reduceVector (iterate k v) ≡ iterate k (Tower.reduceVector v)
iterateRestricts zero v = refl
iterateRestricts (suc k) v =
  trans (Tower.braidWordReduces (iterate k v))
    (cong Tower.braidWord (iterateRestricts k v))
