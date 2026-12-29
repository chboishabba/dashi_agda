module DASHI.Mathematics.CrossPollination.PleccativePuncturedCentreTransportExact where

-- Reuse original punctured plane, recorded modular word and centre-only
-- residual. Do not identify geometric antipode with finite Fricke complement.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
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

-- Translation must carry the distinguished origin with the local chart.
-- A fixed-origin nonzero translation cannot have an injective lift:
-- it would send two centre branches into a singleton punctured fibre.
plusNine : T.NineSheet → T.NineSheet → T.NineSheet
plusNine (a , b) (c , d) = B.add3 a c , B.add3 b d

pointFibre : ∀ p s → P.collapseDuplicatedCentre s ≡ P.puncturedToNineSheet p →
  s ≡ P.puncturedPoint p
pointFibre P.negativeFirstAxis P.lowerCentre ()
pointFibre P.negativeFirstAxis P.upperCentre ()
pointFibre P.negativeFirstAxis (P.puncturedPoint P.negativeFirstAxis) e = refl
pointFibre P.negativeFirstAxis (P.puncturedPoint P.positiveFirstAxis) ()
pointFibre P.negativeFirstAxis (P.puncturedPoint P.negativeSecondAxis) ()
pointFibre P.negativeFirstAxis (P.puncturedPoint P.positiveSecondAxis) ()
pointFibre P.negativeFirstAxis (P.puncturedPoint P.negativeEqualDiagonal) ()
pointFibre P.negativeFirstAxis (P.puncturedPoint P.positiveEqualDiagonal) ()
pointFibre P.negativeFirstAxis (P.puncturedPoint P.negativeOppositeDiagonal) ()
pointFibre P.negativeFirstAxis (P.puncturedPoint P.positiveOppositeDiagonal) ()
pointFibre P.positiveFirstAxis P.lowerCentre ()
pointFibre P.positiveFirstAxis P.upperCentre ()
pointFibre P.positiveFirstAxis (P.puncturedPoint P.negativeFirstAxis) ()
pointFibre P.positiveFirstAxis (P.puncturedPoint P.positiveFirstAxis) e = refl
pointFibre P.positiveFirstAxis (P.puncturedPoint P.negativeSecondAxis) ()
pointFibre P.positiveFirstAxis (P.puncturedPoint P.positiveSecondAxis) ()
pointFibre P.positiveFirstAxis (P.puncturedPoint P.negativeEqualDiagonal) ()
pointFibre P.positiveFirstAxis (P.puncturedPoint P.positiveEqualDiagonal) ()
pointFibre P.positiveFirstAxis (P.puncturedPoint P.negativeOppositeDiagonal) ()
pointFibre P.positiveFirstAxis (P.puncturedPoint P.positiveOppositeDiagonal) ()
pointFibre P.negativeSecondAxis P.lowerCentre ()
pointFibre P.negativeSecondAxis P.upperCentre ()
pointFibre P.negativeSecondAxis (P.puncturedPoint P.negativeFirstAxis) ()
pointFibre P.negativeSecondAxis (P.puncturedPoint P.positiveFirstAxis) ()
pointFibre P.negativeSecondAxis (P.puncturedPoint P.negativeSecondAxis) e = refl
pointFibre P.negativeSecondAxis (P.puncturedPoint P.positiveSecondAxis) ()
pointFibre P.negativeSecondAxis (P.puncturedPoint P.negativeEqualDiagonal) ()
pointFibre P.negativeSecondAxis (P.puncturedPoint P.positiveEqualDiagonal) ()
pointFibre P.negativeSecondAxis (P.puncturedPoint P.negativeOppositeDiagonal) ()
pointFibre P.negativeSecondAxis (P.puncturedPoint P.positiveOppositeDiagonal) ()
pointFibre P.positiveSecondAxis P.lowerCentre ()
pointFibre P.positiveSecondAxis P.upperCentre ()
pointFibre P.positiveSecondAxis (P.puncturedPoint P.negativeFirstAxis) ()
pointFibre P.positiveSecondAxis (P.puncturedPoint P.positiveFirstAxis) ()
pointFibre P.positiveSecondAxis (P.puncturedPoint P.negativeSecondAxis) ()
pointFibre P.positiveSecondAxis (P.puncturedPoint P.positiveSecondAxis) e = refl
pointFibre P.positiveSecondAxis (P.puncturedPoint P.negativeEqualDiagonal) ()
pointFibre P.positiveSecondAxis (P.puncturedPoint P.positiveEqualDiagonal) ()
pointFibre P.positiveSecondAxis (P.puncturedPoint P.negativeOppositeDiagonal) ()
pointFibre P.positiveSecondAxis (P.puncturedPoint P.positiveOppositeDiagonal) ()
pointFibre P.negativeEqualDiagonal P.lowerCentre ()
pointFibre P.negativeEqualDiagonal P.upperCentre ()
pointFibre P.negativeEqualDiagonal (P.puncturedPoint P.negativeFirstAxis) ()
pointFibre P.negativeEqualDiagonal (P.puncturedPoint P.positiveFirstAxis) ()
pointFibre P.negativeEqualDiagonal (P.puncturedPoint P.negativeSecondAxis) ()
pointFibre P.negativeEqualDiagonal (P.puncturedPoint P.positiveSecondAxis) ()
pointFibre P.negativeEqualDiagonal (P.puncturedPoint P.negativeEqualDiagonal) e = refl
pointFibre P.negativeEqualDiagonal (P.puncturedPoint P.positiveEqualDiagonal) ()
pointFibre P.negativeEqualDiagonal (P.puncturedPoint P.negativeOppositeDiagonal) ()
pointFibre P.negativeEqualDiagonal (P.puncturedPoint P.positiveOppositeDiagonal) ()
pointFibre P.positiveEqualDiagonal P.lowerCentre ()
pointFibre P.positiveEqualDiagonal P.upperCentre ()
pointFibre P.positiveEqualDiagonal (P.puncturedPoint P.negativeFirstAxis) ()
pointFibre P.positiveEqualDiagonal (P.puncturedPoint P.positiveFirstAxis) ()
pointFibre P.positiveEqualDiagonal (P.puncturedPoint P.negativeSecondAxis) ()
pointFibre P.positiveEqualDiagonal (P.puncturedPoint P.positiveSecondAxis) ()
pointFibre P.positiveEqualDiagonal (P.puncturedPoint P.negativeEqualDiagonal) ()
pointFibre P.positiveEqualDiagonal (P.puncturedPoint P.positiveEqualDiagonal) e = refl
pointFibre P.positiveEqualDiagonal (P.puncturedPoint P.negativeOppositeDiagonal) ()
pointFibre P.positiveEqualDiagonal (P.puncturedPoint P.positiveOppositeDiagonal) ()
pointFibre P.negativeOppositeDiagonal P.lowerCentre ()
pointFibre P.negativeOppositeDiagonal P.upperCentre ()
pointFibre P.negativeOppositeDiagonal (P.puncturedPoint P.negativeFirstAxis) ()
pointFibre P.negativeOppositeDiagonal (P.puncturedPoint P.positiveFirstAxis) ()
pointFibre P.negativeOppositeDiagonal (P.puncturedPoint P.negativeSecondAxis) ()
pointFibre P.negativeOppositeDiagonal (P.puncturedPoint P.positiveSecondAxis) ()
pointFibre P.negativeOppositeDiagonal (P.puncturedPoint P.negativeEqualDiagonal) ()
pointFibre P.negativeOppositeDiagonal (P.puncturedPoint P.positiveEqualDiagonal) ()
pointFibre P.negativeOppositeDiagonal (P.puncturedPoint P.negativeOppositeDiagonal) e = refl
pointFibre P.negativeOppositeDiagonal (P.puncturedPoint P.positiveOppositeDiagonal) ()
pointFibre P.positiveOppositeDiagonal P.lowerCentre ()
pointFibre P.positiveOppositeDiagonal P.upperCentre ()
pointFibre P.positiveOppositeDiagonal (P.puncturedPoint P.negativeFirstAxis) ()
pointFibre P.positiveOppositeDiagonal (P.puncturedPoint P.positiveFirstAxis) ()
pointFibre P.positiveOppositeDiagonal (P.puncturedPoint P.negativeSecondAxis) ()
pointFibre P.positiveOppositeDiagonal (P.puncturedPoint P.positiveSecondAxis) ()
pointFibre P.positiveOppositeDiagonal (P.puncturedPoint P.negativeEqualDiagonal) ()
pointFibre P.positiveOppositeDiagonal (P.puncturedPoint P.positiveEqualDiagonal) ()
pointFibre P.positiveOppositeDiagonal (P.puncturedPoint P.negativeOppositeDiagonal) ()
pointFibre P.positiveOppositeDiagonal (P.puncturedPoint P.positiveOppositeDiagonal) e = refl

centresDistinct : P.lowerCentre ≡ P.upperCentre → ⊥
centresDistinct ()

noFixedOriginTranslation : (p : P.PuncturedNineSheet) →
  (f : P.DuplicatedCentreNineSheet → P.DuplicatedCentreNineSheet) →
  ((x y : P.DuplicatedCentreNineSheet) → f x ≡ f y → x ≡ y) →
  ((s : P.DuplicatedCentreNineSheet) →
    P.collapseDuplicatedCentre (f s) ≡
      plusNine (P.collapseDuplicatedCentre s) (P.puncturedToNineSheet p)) → ⊥
noFixedOriginTranslation p f injective square =
  centresDistinct (injective P.lowerCentre P.upperCentre
    (trans (pointFibre p (f P.lowerCentre) (square P.lowerCentre))
      (sym (pointFibre p (f P.upperCentre) (square P.upperCentre)))))

assoc3 : ∀ a b c → B.add3 (B.add3 a b) c ≡ B.add3 a (B.add3 b c)
assoc3 T.negativeTrit T.negativeTrit T.negativeTrit = refl
assoc3 T.negativeTrit T.negativeTrit T.zeroTrit = refl
assoc3 T.negativeTrit T.negativeTrit T.positiveTrit = refl
assoc3 T.negativeTrit T.zeroTrit T.negativeTrit = refl
assoc3 T.negativeTrit T.zeroTrit T.zeroTrit = refl
assoc3 T.negativeTrit T.zeroTrit T.positiveTrit = refl
assoc3 T.negativeTrit T.positiveTrit T.negativeTrit = refl
assoc3 T.negativeTrit T.positiveTrit T.zeroTrit = refl
assoc3 T.negativeTrit T.positiveTrit T.positiveTrit = refl
assoc3 T.zeroTrit T.negativeTrit T.negativeTrit = refl
assoc3 T.zeroTrit T.negativeTrit T.zeroTrit = refl
assoc3 T.zeroTrit T.negativeTrit T.positiveTrit = refl
assoc3 T.zeroTrit T.zeroTrit T.negativeTrit = refl
assoc3 T.zeroTrit T.zeroTrit T.zeroTrit = refl
assoc3 T.zeroTrit T.zeroTrit T.positiveTrit = refl
assoc3 T.zeroTrit T.positiveTrit T.negativeTrit = refl
assoc3 T.zeroTrit T.positiveTrit T.zeroTrit = refl
assoc3 T.zeroTrit T.positiveTrit T.positiveTrit = refl
assoc3 T.positiveTrit T.negativeTrit T.negativeTrit = refl
assoc3 T.positiveTrit T.negativeTrit T.zeroTrit = refl
assoc3 T.positiveTrit T.negativeTrit T.positiveTrit = refl
assoc3 T.positiveTrit T.zeroTrit T.negativeTrit = refl
assoc3 T.positiveTrit T.zeroTrit T.zeroTrit = refl
assoc3 T.positiveTrit T.zeroTrit T.positiveTrit = refl
assoc3 T.positiveTrit T.positiveTrit T.negativeTrit = refl
assoc3 T.positiveTrit T.positiveTrit T.zeroTrit = refl
assoc3 T.positiveTrit T.positiveTrit T.positiveTrit = refl

comm3 : ∀ a b → B.add3 a b ≡ B.add3 b a
comm3 T.negativeTrit T.negativeTrit = refl
comm3 T.negativeTrit T.zeroTrit = refl
comm3 T.negativeTrit T.positiveTrit = refl
comm3 T.zeroTrit T.negativeTrit = refl
comm3 T.zeroTrit T.zeroTrit = refl
comm3 T.zeroTrit T.positiveTrit = refl
comm3 T.positiveTrit T.negativeTrit = refl
comm3 T.positiveTrit T.zeroTrit = refl
comm3 T.positiveTrit T.positiveTrit = refl

addNineAssoc : ∀ a b c → plusNine (plusNine a b) c ≡ plusNine a (plusNine b c)
addNineAssoc (a , b) (c , d) (e , f) = cong₂ _,_ (assoc3 a c e) (assoc3 b d f)

addNineComm : ∀ a b → plusNine a b ≡ plusNine b a
addNineComm (a , b) (c , d) = cong₂ _,_ (comm3 a c) (comm3 b d)

-- This is the family of the original completed local charts at a
-- retained origin, not a new uniform bit on the ten-state fibre.
PointedChart : Set
PointedChart = T.NineSheet × P.DuplicatedCentreNineSheet

absolute : PointedChart → T.NineSheet
absolute (a , s) = plusNine a (P.collapseDuplicatedCentre s)

moveAnchor : T.NineSheet → PointedChart → PointedChart
moveAnchor d (a , s) = plusNine d a , s

absoluteMove : ∀ d x → absolute (moveAnchor d x) ≡ plusNine d (absolute x)
absoluteMove d (a , s) = addNineAssoc d a (P.collapseDuplicatedCentre s)

anchorComposition : ∀ d e x → moveAnchor d (moveAnchor e x) ≡ moveAnchor (plusNine d e) x
anchorComposition d e (a , s) = cong (λ w → w , s) (sym (addNineAssoc d e a))

moveReopensRelative : ∀ (d a : T.NineSheet) (s : P.DuplicatedCentreNineSheet) →
  C.reopenPhaseNine (C.projectToPhaseNine s) (C.centreResidualOf s) ≡ s
moveReopensRelative d a s = C.reopenPhaseNineExact s
