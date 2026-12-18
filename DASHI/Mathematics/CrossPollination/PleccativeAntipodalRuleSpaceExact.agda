module DASHI.Mathematics.CrossPollination.PleccativeAntipodalRuleSpaceExact where

-- JMD/DASHI: consumers of the original SSP antipodal quotient,
-- modular Jordan action, logarithmic chart, Golay message carrier
-- and actual finite F4 arithmetic. Classical projective geometry,
-- Burnside counting and finite-field isotopy retain attribution.
-- Selected six independent commutative nonzero sign products ONLY;
-- not the independently reported TIN 003 joint rule family.
-- Source-written; strict Agda replay pending; no postulates.

open import DASHI.Core.Prelude using (_≡_; refl; cong; trans; sym; ⊥; _×_; _,_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
import Data.Rational.Base as Q
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import Base369 as B
import DASHI.Foundations.Base369TriTruthField as T
import DASHI.Foundations.SSPTritCarrier as S
import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as O
import DASHI.Mathematics.CrossPollination.DirectionalAntipodalFiveCompletenessExact as P
import DASHI.Mathematics.CrossPollination.PleccativeTrialecticDivisionExact as L
import DASHI.Mathematics.Topology.AlexanderHornedC3ModularJordanF3Exact as J
import DASHI.Foundations.TernaryGolay.CodeBoundary as C
import DASHI.Foundations.TernaryGolay.ExplicitCode729 as G
import DASHI.Moonshine.OggSSPP2F4ZetaCurvePointEnumerationExact as F

-- Arithmetic, NOT the original low/mid/high semantic-order codec.
toF3 : S.SSPTrit → J.F3
toF3 S.sspZero = J.f0
toF3 S.sspPosOne = J.f1
toF3 S.sspNegOne = J.f2

fromF3 : J.F3 → S.SSPTrit
fromF3 J.f0 = S.sspZero
fromF3 J.f1 = S.sspPosOne
fromF3 J.f2 = S.sspNegOne

pack : P.Nine → J.V2
pack (a , b) = J.v2 (toF3 a) (toF3 b)

unpack : J.V2 → P.Nine
unpack (J.v2 a b) = fromF3 a , fromF3 b

-- Actual L.chart (a-b,a) reduced modulo 3, invertible with determinant 1.
chart3 : J.V2 → J.V2
chart3 (J.v2 a b) = J.v2 (J._-3_ a b) a

reopen3 : J.V2 → J.V2
reopen3 (J.v2 u v) = J.v2 v (J._-3_ v u)

chartSSP : P.Nine → P.Nine
chartSSP x = unpack (chart3 (pack x))

reopenSSP : P.Nine → P.Nine
reopenSSP x = unpack (reopen3 (pack x))

rotateSSP : P.Nine → P.Nine
rotateSSP x = unpack (J.A (pack x))

-- Chart and rotation are both integral; the balanced lift may need a carry.
rationalChartRoundtrip : ∀ x → L.reopen (L.chart (P.embed x)) ≡ P.embed x
rationalChartRoundtrip x = L.reopenChart (P.embed x)

-- The original rational log rotation and the modular J.A are the same
-- matrix formula in different coefficient rings. No R -> F3 map claimed.
chartClass : O.AntipodalClass9 → O.AntipodalClass9
chartClass O.centre9 = O.centre9
chartClass O.firstAxis9 = O.sameSignDiagonal9
chartClass O.secondAxis9 = O.firstAxis9
chartClass O.sameSignDiagonal9 = O.secondAxis9
chartClass O.oppositeSignDiagonal9 = O.oppositeSignDiagonal9

rotateClass : O.AntipodalClass9 → O.AntipodalClass9
rotateClass O.centre9 = O.centre9
rotateClass O.firstAxis9 = O.secondAxis9
rotateClass O.secondAxis9 = O.sameSignDiagonal9
rotateClass O.sameSignDiagonal9 = O.firstAxis9
rotateClass O.oppositeSignDiagonal9 = O.oppositeSignDiagonal9

reopenChartSSP : ∀ x → reopenSSP (chartSSP x) ≡ x
reopenChartSSP (S.sspNegOne , S.sspNegOne) = refl
reopenChartSSP (S.sspNegOne , S.sspZero) = refl
reopenChartSSP (S.sspNegOne , S.sspPosOne) = refl
reopenChartSSP (S.sspZero , S.sspNegOne) = refl
reopenChartSSP (S.sspZero , S.sspZero) = refl
reopenChartSSP (S.sspZero , S.sspPosOne) = refl
reopenChartSSP (S.sspPosOne , S.sspNegOne) = refl
reopenChartSSP (S.sspPosOne , S.sspZero) = refl
reopenChartSSP (S.sspPosOne , S.sspPosOne) = refl

chartReopenSSP : ∀ x → chartSSP (reopenSSP x) ≡ x
chartReopenSSP (S.sspNegOne , S.sspNegOne) = refl
chartReopenSSP (S.sspNegOne , S.sspZero) = refl
chartReopenSSP (S.sspNegOne , S.sspPosOne) = refl
chartReopenSSP (S.sspZero , S.sspNegOne) = refl
chartReopenSSP (S.sspZero , S.sspZero) = refl
chartReopenSSP (S.sspZero , S.sspPosOne) = refl
chartReopenSSP (S.sspPosOne , S.sspNegOne) = refl
chartReopenSSP (S.sspPosOne , S.sspZero) = refl
chartReopenSSP (S.sspPosOne , S.sspPosOne) = refl

chartAntipode : ∀ x → chartSSP (P.anti x) ≡ P.anti (chartSSP x)
chartAntipode (S.sspNegOne , S.sspNegOne) = refl
chartAntipode (S.sspNegOne , S.sspZero) = refl
chartAntipode (S.sspNegOne , S.sspPosOne) = refl
chartAntipode (S.sspZero , S.sspNegOne) = refl
chartAntipode (S.sspZero , S.sspZero) = refl
chartAntipode (S.sspZero , S.sspPosOne) = refl
chartAntipode (S.sspPosOne , S.sspNegOne) = refl
chartAntipode (S.sspPosOne , S.sspZero) = refl
chartAntipode (S.sspPosOne , S.sspPosOne) = refl

rotateAntipode : ∀ x → rotateSSP (P.anti x) ≡ P.anti (rotateSSP x)
rotateAntipode (S.sspNegOne , S.sspNegOne) = refl
rotateAntipode (S.sspNegOne , S.sspZero) = refl
rotateAntipode (S.sspNegOne , S.sspPosOne) = refl
rotateAntipode (S.sspZero , S.sspNegOne) = refl
rotateAntipode (S.sspZero , S.sspZero) = refl
rotateAntipode (S.sspZero , S.sspPosOne) = refl
rotateAntipode (S.sspPosOne , S.sspNegOne) = refl
rotateAntipode (S.sspPosOne , S.sspZero) = refl
rotateAntipode (S.sspPosOne , S.sspPosOne) = refl

chartOrbitSquare : ∀ x → P.orbit (chartSSP x) ≡ chartClass (P.orbit x)
chartOrbitSquare (S.sspNegOne , S.sspNegOne) = refl
chartOrbitSquare (S.sspNegOne , S.sspZero) = refl
chartOrbitSquare (S.sspNegOne , S.sspPosOne) = refl
chartOrbitSquare (S.sspZero , S.sspNegOne) = refl
chartOrbitSquare (S.sspZero , S.sspZero) = refl
chartOrbitSquare (S.sspZero , S.sspPosOne) = refl
chartOrbitSquare (S.sspPosOne , S.sspNegOne) = refl
chartOrbitSquare (S.sspPosOne , S.sspZero) = refl
chartOrbitSquare (S.sspPosOne , S.sspPosOne) = refl

rotateOrbitSquare : ∀ x → P.orbit (rotateSSP x) ≡ rotateClass (P.orbit x)
rotateOrbitSquare (S.sspNegOne , S.sspNegOne) = refl
rotateOrbitSquare (S.sspNegOne , S.sspZero) = refl
rotateOrbitSquare (S.sspNegOne , S.sspPosOne) = refl
rotateOrbitSquare (S.sspZero , S.sspNegOne) = refl
rotateOrbitSquare (S.sspZero , S.sspZero) = refl
rotateOrbitSquare (S.sspZero , S.sspPosOne) = refl
rotateOrbitSquare (S.sspPosOne , S.sspNegOne) = refl
rotateOrbitSquare (S.sspPosOne , S.sspZero) = refl
rotateOrbitSquare (S.sspPosOne , S.sspPosOne) = refl

rotationCube : ∀ x → rotateSSP (rotateSSP (rotateSSP x)) ≡ x
rotationCube (S.sspNegOne , S.sspNegOne) = refl
rotationCube (S.sspNegOne , S.sspZero) = refl
rotationCube (S.sspNegOne , S.sspPosOne) = refl
rotationCube (S.sspZero , S.sspNegOne) = refl
rotationCube (S.sspZero , S.sspZero) = refl
rotationCube (S.sspZero , S.sspPosOne) = refl
rotationCube (S.sspPosOne , S.sspNegOne) = refl
rotationCube (S.sspPosOne , S.sspZero) = refl
rotationCube (S.sspPosOne , S.sspPosOne) = refl

chartIntertwinesRotation : ∀ x → chartSSP (rotateSSP x) ≡ rotateSSP (chartSSP x)
chartIntertwinesRotation (S.sspNegOne , S.sspNegOne) = refl
chartIntertwinesRotation (S.sspNegOne , S.sspZero) = refl
chartIntertwinesRotation (S.sspNegOne , S.sspPosOne) = refl
chartIntertwinesRotation (S.sspZero , S.sspNegOne) = refl
chartIntertwinesRotation (S.sspZero , S.sspZero) = refl
chartIntertwinesRotation (S.sspZero , S.sspPosOne) = refl
chartIntertwinesRotation (S.sspPosOne , S.sspNegOne) = refl
chartIntertwinesRotation (S.sspPosOne , S.sspZero) = refl
chartIntertwinesRotation (S.sspPosOne , S.sspPosOne) = refl

-- Exact rational lift of the modular chart; only two boundary inputs
-- need a nonzero carry. This ties L.chart to the actual SSP chart
-- rather than equating the balanced representatives in Q.
chartCarry : P.Nine → S.SSPTrit
chartCarry (S.sspPosOne , S.sspNegOne) = S.sspPosOne
chartCarry (S.sspNegOne , S.sspPosOne) = S.sspNegOne
chartCarry _ = S.sspZero

liftWithCarry : P.Nine → S.SSPTrit → Q.ℚ × Q.ℚ
liftWithCarry (u , v) k =
  Q._+_ (P.q u) (Q._*_ E.qThree (P.q k)) , P.q v

chartCarryExact : ∀ x →
  L.chart (P.embed x) ≡ liftWithCarry (chartSSP x) (chartCarry x)
chartCarryExact (S.sspNegOne , S.sspNegOne) = refl
chartCarryExact (S.sspNegOne , S.sspZero) = refl
chartCarryExact (S.sspNegOne , S.sspPosOne) = refl
chartCarryExact (S.sspZero , S.sspNegOne) = refl
chartCarryExact (S.sspZero , S.sspZero) = refl
chartCarryExact (S.sspZero , S.sspPosOne) = refl
chartCarryExact (S.sspPosOne , S.sspNegOne) = refl
chartCarryExact (S.sspPosOne , S.sspZero) = refl
chartCarryExact (S.sspPosOne , S.sspPosOne) = refl

-- Same original quotient, not a five-element field or signed orientation.
expansionClass : P.orbit (S.sspPosOne , S.sspPosOne) ≡ O.sameSignDiagonal9
expansionClass = refl

contractionIClass : P.orbit (S.sspNegOne , S.sspZero) ≡ O.firstAxis9
contractionIClass = refl

contractionIIClass : P.orbit (S.sspZero , S.sspNegOne) ≡ O.secondAxis9
contractionIIClass = refl

strainClass : P.orbit (S.sspPosOne , S.sspNegOne) ≡ O.oppositeSignDiagonal9
strainClass = refl

-- The rule table is literally the original six-trit Golay MESSAGE carrier.
-- Entries are output labels 0,1,2 (plus, minus, bar), NOT field zero
-- versus nonzero. No claim the Golay code preserves table composition.
Rule : Set
Rule = C.Message6

productSign : Rule → B.TriTruth → B.TriTruth → B.TriTruth
productSign m B.tri-low B.tri-low = C.c0 m
productSign m B.tri-mid B.tri-mid = C.c1 m
productSign m B.tri-high B.tri-high = C.c2 m
productSign m B.tri-low B.tri-mid = C.c3 m
productSign m B.tri-mid B.tri-low = C.c3 m
productSign m B.tri-low B.tri-high = C.c4 m
productSign m B.tri-high B.tri-low = C.c4 m
productSign m B.tri-mid B.tri-high = C.c5 m
productSign m B.tri-high B.tri-mid = C.c5 m

tabulate : (B.TriTruth → B.TriTruth → B.TriTruth) → Rule
tabulate f = C.vec6 (f B.tri-low B.tri-low)
  (f B.tri-mid B.tri-mid) (f B.tri-high B.tri-high)
  (f B.tri-low B.tri-mid) (f B.tri-low B.tri-high)
  (f B.tri-mid B.tri-high)

readbackRule : ∀ m → tabulate (productSign m) ≡ m
readbackRule (C.vec6 a b c d e f) = refl

-- The inverse evaluation equation holds for every commutative source.
tabulateExact : (f : B.TriTruth → B.TriTruth → B.TriTruth) →
  (∀ a b → f a b ≡ f b a) → ∀ a b → productSign (tabulate f) a b ≡ f a b
tabulateExact f comm B.tri-low B.tri-low = refl
tabulateExact f comm B.tri-low B.tri-mid = refl
tabulateExact f comm B.tri-low B.tri-high = refl
tabulateExact f comm B.tri-mid B.tri-low = comm B.tri-low B.tri-mid
tabulateExact f comm B.tri-mid B.tri-mid = refl
tabulateExact f comm B.tri-mid B.tri-high = refl
tabulateExact f comm B.tri-high B.tri-low = comm B.tri-low B.tri-high
tabulateExact f comm B.tri-high B.tri-mid = comm B.tri-mid B.tri-high
tabulateExact f comm B.tri-high B.tri-high = refl

-- Original systematic Golay codec is a lossless address receiver.
golayReadback : ∀ m → G.decodeSystematic (G.encode m) ≡ m
golayReadback = G.decodeEncode

ruleCount : G.listCount G.allMessages ≡ 729
ruleCount = G.allMessagesCountIs729

notB : Bool → Bool
notB true = false
notB false = true

allSigns : (B.TriTruth → Bool) → Bool
allSigns f = G.allList f G.allF3

associative : Rule → Bool
associative m = allSigns (λ a → allSigns (λ b → allSigns (λ c →
  G.triEq (productSign m (productSign m a b) c)
          (productSign m a (productSign m b c)))))

latin : Rule → Bool
latin m = allSigns (λ a →
  G._&&_ (notB (G.triEq (productSign m a B.tri-low) (productSign m a B.tri-mid)))
    (G._&&_ (notB (G.triEq (productSign m a B.tri-mid) (productSign m a B.tri-high)))
      (notB (G.triEq (productSign m a B.tri-low) (productSign m a B.tri-high)))))

countWhere : (Rule → Bool) → Nat
countWhere f = G.listCount (G.filter f G.allMessages)

associativeCount : countWhere associative ≡ 63
associativeCount = refl

latinCount : countWhere latin ≡ 6
latinCount = refl

associativeLatinCount : countWhere (λ m → G._&&_ (associative m) (latin m)) ≡ 3
associativeLatinCount = refl

-- Output negation is the actual F3-coordinate antipode. It is NOT
-- simultaneous conjugation of input and output labels.
outputAntipode : Rule → Rule
outputAntipode m = tabulate (λ a b → T.triNeg (productSign m a b))

ordinaryC3 : Rule
ordinaryC3 = tabulate T.triAdd

ordinaryAssociative : associative ordinaryC3 ≡ true
ordinaryAssociative = refl

antipodeBreaksAssociativity : associative (outputAntipode ordinaryC3) ≡ false
antipodeBreaksAssociativity = refl

data Relabel : Set where
  identity cycle cycleBack swap01 swap02 swap12 : Relabel

applyLabel : Relabel → B.TriTruth → B.TriTruth
applyLabel identity x = x
applyLabel cycle B.tri-low = B.tri-mid
applyLabel cycle B.tri-mid = B.tri-high
applyLabel cycle B.tri-high = B.tri-low
applyLabel cycleBack B.tri-low = B.tri-high
applyLabel cycleBack B.tri-mid = B.tri-low
applyLabel cycleBack B.tri-high = B.tri-mid
applyLabel swap01 B.tri-low = B.tri-mid
applyLabel swap01 B.tri-mid = B.tri-low
applyLabel swap01 B.tri-high = B.tri-high
applyLabel swap02 B.tri-low = B.tri-high
applyLabel swap02 B.tri-mid = B.tri-mid
applyLabel swap02 B.tri-high = B.tri-low
applyLabel swap12 B.tri-low = B.tri-low
applyLabel swap12 B.tri-mid = B.tri-high
applyLabel swap12 B.tri-high = B.tri-mid

inverseLabel : Relabel → Relabel
inverseLabel identity = identity
inverseLabel cycle = cycleBack
inverseLabel cycleBack = cycle
inverseLabel swap01 = swap01
inverseLabel swap02 = swap02
inverseLabel swap12 = swap12

relabelTable : Relabel → Rule → Rule
relabelTable g m = tabulate (λ a b →
  applyLabel g (productSign m (applyLabel (inverseLabel g) a)
                               (applyLabel (inverseLabel g) b)))

fixedBy : Relabel → Rule → Bool
fixedBy g m = allSigns (λ a → allSigns (λ b →
  G.triEq (productSign m a b) (productSign (relabelTable g m) a b)))

fixedCount : Relabel → Nat
fixedCount g = countWhere (fixedBy g)

identityFixed : fixedCount identity ≡ 729
identityFixed = refl

cycleFixed : fixedCount cycle ≡ 9
cycleFixed = refl

cycleBackFixed : fixedCount cycleBack ≡ 9
cycleBackFixed = refl

swap01Fixed : fixedCount swap01 ≡ 9
swap01Fixed = refl

swap02Fixed : fixedCount swap02 ≡ 9
swap02Fixed = refl

swap12Fixed : fixedCount swap12 ≡ 9
swap12Fixed = refl

-- Burnside numerator; dividing by |S3| = 6 gives 129 classes.
burnsideNumerator : fixedCount identity + fixedCount cycle + fixedCount cycleBack
  + fixedCount swap01 + fixedCount swap02 + fixedCount swap12 ≡ 774
burnsideNumerator rewrite identityFixed | cycleFixed | cycleBackFixed
  | swap01Fixed | swap02Fixed | swap12Fixed = refl

-- Supplied non-unital variant: exponent i*j = 2-i-j.
twistedRule : Rule
twistedRule = C.vec6 B.tri-high B.tri-low B.tri-mid B.tri-mid B.tri-low B.tri-high

phase : B.TriTruth → F.F4
phase B.tri-low = F.one₄
phase B.tri-mid = F.zeta₄
phase B.tri-high = F.zetaSquared₄

star : F.F4 → F.F4 → F.F4
star x y = F._*₄_ F.zetaSquared₄ (F.square₄ (F._*₄_ x y))

untwist : F.F4 → F.F4
untwist z = F.square₄ (F._*₄_ F.zeta₄ z)

twistedTableExact : ∀ a b → phase (productSign twistedRule a b) ≡ star (phase a) (phase b)
twistedTableExact B.tri-low B.tri-low = refl
twistedTableExact B.tri-low B.tri-mid = refl
twistedTableExact B.tri-low B.tri-high = refl
twistedTableExact B.tri-mid B.tri-low = refl
twistedTableExact B.tri-mid B.tri-mid = refl
twistedTableExact B.tri-mid B.tri-high = refl
twistedTableExact B.tri-high B.tri-low = refl
twistedTableExact B.tri-high B.tri-mid = refl
twistedTableExact B.tri-high B.tri-high = refl

untwistLeft : ∀ x y → untwist (star x y) ≡ F._*₄_ x y
untwistLeft F.zero₄ F.zero₄ = refl
untwistLeft F.zero₄ F.one₄ = refl
untwistLeft F.zero₄ F.zeta₄ = refl
untwistLeft F.zero₄ F.zetaSquared₄ = refl
untwistLeft F.one₄ F.zero₄ = refl
untwistLeft F.one₄ F.one₄ = refl
untwistLeft F.one₄ F.zeta₄ = refl
untwistLeft F.one₄ F.zetaSquared₄ = refl
untwistLeft F.zeta₄ F.zero₄ = refl
untwistLeft F.zeta₄ F.one₄ = refl
untwistLeft F.zeta₄ F.zeta₄ = refl
untwistLeft F.zeta₄ F.zetaSquared₄ = refl
untwistLeft F.zetaSquared₄ F.zero₄ = refl
untwistLeft F.zetaSquared₄ F.one₄ = refl
untwistLeft F.zetaSquared₄ F.zeta₄ = refl
untwistLeft F.zetaSquared₄ F.zetaSquared₄ = refl

starCommutes : ∀ x y → star x y ≡ star y x
starCommutes F.zero₄ F.zero₄ = refl
starCommutes F.zero₄ F.one₄ = refl
starCommutes F.zero₄ F.zeta₄ = refl
starCommutes F.zero₄ F.zetaSquared₄ = refl
starCommutes F.one₄ F.zero₄ = refl
starCommutes F.one₄ F.one₄ = refl
starCommutes F.one₄ F.zeta₄ = refl
starCommutes F.one₄ F.zetaSquared₄ = refl
starCommutes F.zeta₄ F.zero₄ = refl
starCommutes F.zeta₄ F.one₄ = refl
starCommutes F.zeta₄ F.zeta₄ = refl
starCommutes F.zeta₄ F.zetaSquared₄ = refl
starCommutes F.zetaSquared₄ F.zero₄ = refl
starCommutes F.zetaSquared₄ F.one₄ = refl
starCommutes F.zetaSquared₄ F.zeta₄ = refl
starCommutes F.zetaSquared₄ F.zetaSquared₄ = refl

starDistributes : ∀ x y z → star x (F._+₄_ y z) ≡ F._+₄_ (star x y) (star x z)
starDistributes F.zero₄ F.zero₄ F.zero₄ = refl
starDistributes F.zero₄ F.zero₄ F.one₄ = refl
starDistributes F.zero₄ F.zero₄ F.zeta₄ = refl
starDistributes F.zero₄ F.zero₄ F.zetaSquared₄ = refl
starDistributes F.zero₄ F.one₄ F.zero₄ = refl
starDistributes F.zero₄ F.one₄ F.one₄ = refl
starDistributes F.zero₄ F.one₄ F.zeta₄ = refl
starDistributes F.zero₄ F.one₄ F.zetaSquared₄ = refl
starDistributes F.zero₄ F.zeta₄ F.zero₄ = refl
starDistributes F.zero₄ F.zeta₄ F.one₄ = refl
starDistributes F.zero₄ F.zeta₄ F.zeta₄ = refl
starDistributes F.zero₄ F.zeta₄ F.zetaSquared₄ = refl
starDistributes F.zero₄ F.zetaSquared₄ F.zero₄ = refl
starDistributes F.zero₄ F.zetaSquared₄ F.one₄ = refl
starDistributes F.zero₄ F.zetaSquared₄ F.zeta₄ = refl
starDistributes F.zero₄ F.zetaSquared₄ F.zetaSquared₄ = refl
starDistributes F.one₄ F.zero₄ F.zero₄ = refl
starDistributes F.one₄ F.zero₄ F.one₄ = refl
starDistributes F.one₄ F.zero₄ F.zeta₄ = refl
starDistributes F.one₄ F.zero₄ F.zetaSquared₄ = refl
starDistributes F.one₄ F.one₄ F.zero₄ = refl
starDistributes F.one₄ F.one₄ F.one₄ = refl
starDistributes F.one₄ F.one₄ F.zeta₄ = refl
starDistributes F.one₄ F.one₄ F.zetaSquared₄ = refl
starDistributes F.one₄ F.zeta₄ F.zero₄ = refl
starDistributes F.one₄ F.zeta₄ F.one₄ = refl
starDistributes F.one₄ F.zeta₄ F.zeta₄ = refl
starDistributes F.one₄ F.zeta₄ F.zetaSquared₄ = refl
starDistributes F.one₄ F.zetaSquared₄ F.zero₄ = refl
starDistributes F.one₄ F.zetaSquared₄ F.one₄ = refl
starDistributes F.one₄ F.zetaSquared₄ F.zeta₄ = refl
starDistributes F.one₄ F.zetaSquared₄ F.zetaSquared₄ = refl
starDistributes F.zeta₄ F.zero₄ F.zero₄ = refl
starDistributes F.zeta₄ F.zero₄ F.one₄ = refl
starDistributes F.zeta₄ F.zero₄ F.zeta₄ = refl
starDistributes F.zeta₄ F.zero₄ F.zetaSquared₄ = refl
starDistributes F.zeta₄ F.one₄ F.zero₄ = refl
starDistributes F.zeta₄ F.one₄ F.one₄ = refl
starDistributes F.zeta₄ F.one₄ F.zeta₄ = refl
starDistributes F.zeta₄ F.one₄ F.zetaSquared₄ = refl
starDistributes F.zeta₄ F.zeta₄ F.zero₄ = refl
starDistributes F.zeta₄ F.zeta₄ F.one₄ = refl
starDistributes F.zeta₄ F.zeta₄ F.zeta₄ = refl
starDistributes F.zeta₄ F.zeta₄ F.zetaSquared₄ = refl
starDistributes F.zeta₄ F.zetaSquared₄ F.zero₄ = refl
starDistributes F.zeta₄ F.zetaSquared₄ F.one₄ = refl
starDistributes F.zeta₄ F.zetaSquared₄ F.zeta₄ = refl
starDistributes F.zeta₄ F.zetaSquared₄ F.zetaSquared₄ = refl
starDistributes F.zetaSquared₄ F.zero₄ F.zero₄ = refl
starDistributes F.zetaSquared₄ F.zero₄ F.one₄ = refl
starDistributes F.zetaSquared₄ F.zero₄ F.zeta₄ = refl
starDistributes F.zetaSquared₄ F.zero₄ F.zetaSquared₄ = refl
starDistributes F.zetaSquared₄ F.one₄ F.zero₄ = refl
starDistributes F.zetaSquared₄ F.one₄ F.one₄ = refl
starDistributes F.zetaSquared₄ F.one₄ F.zeta₄ = refl
starDistributes F.zetaSquared₄ F.one₄ F.zetaSquared₄ = refl
starDistributes F.zetaSquared₄ F.zeta₄ F.zero₄ = refl
starDistributes F.zetaSquared₄ F.zeta₄ F.one₄ = refl
starDistributes F.zetaSquared₄ F.zeta₄ F.zeta₄ = refl
starDistributes F.zetaSquared₄ F.zeta₄ F.zetaSquared₄ = refl
starDistributes F.zetaSquared₄ F.zetaSquared₄ F.zero₄ = refl
starDistributes F.zetaSquared₄ F.zetaSquared₄ F.one₄ = refl
starDistributes F.zetaSquared₄ F.zetaSquared₄ F.zeta₄ = refl
starDistributes F.zetaSquared₄ F.zetaSquared₄ F.zetaSquared₄ = refl

divide : F.F4 → F.F4 → F.F4
divide a c = F._*₄_ (F.square₄ a) (untwist c)

divideRight : ∀ a c → (a ≡ F.zero₄ → ⊥) → star a (divide a c) ≡ c
divideRight F.zero₄ c nz with nz refl
... | ()
divideRight F.one₄ F.zero₄ nz = refl
divideRight F.one₄ F.one₄ nz = refl
divideRight F.one₄ F.zeta₄ nz = refl
divideRight F.one₄ F.zetaSquared₄ nz = refl
divideRight F.zeta₄ F.zero₄ nz = refl
divideRight F.zeta₄ F.one₄ nz = refl
divideRight F.zeta₄ F.zeta₄ nz = refl
divideRight F.zeta₄ F.zetaSquared₄ nz = refl
divideRight F.zetaSquared₄ F.zero₄ nz = refl
divideRight F.zetaSquared₄ F.one₄ nz = refl
divideRight F.zetaSquared₄ F.zeta₄ nz = refl
divideRight F.zetaSquared₄ F.zetaSquared₄ nz = refl

divideLeft : ∀ a b → (a ≡ F.zero₄ → ⊥) → divide a (star a b) ≡ b
divideLeft F.zero₄ b nz with nz refl
... | ()
divideLeft F.one₄ F.zero₄ nz = refl
divideLeft F.one₄ F.one₄ nz = refl
divideLeft F.one₄ F.zeta₄ nz = refl
divideLeft F.one₄ F.zetaSquared₄ nz = refl
divideLeft F.zeta₄ F.zero₄ nz = refl
divideLeft F.zeta₄ F.one₄ nz = refl
divideLeft F.zeta₄ F.zeta₄ nz = refl
divideLeft F.zeta₄ F.zetaSquared₄ nz = refl
divideLeft F.zetaSquared₄ F.zero₄ nz = refl
divideLeft F.zetaSquared₄ F.one₄ nz = refl
divideLeft F.zetaSquared₄ F.zeta₄ nz = refl
divideLeft F.zetaSquared₄ F.zetaSquared₄ nz = refl

nonAssociative : star (star F.one₄ F.one₄) F.zeta₄ ≡
  star F.one₄ (star F.one₄ F.zeta₄) → ⊥
nonAssociative ()

noUnit : (e : F.F4) → (∀ x → star e x ≡ x) → ⊥
noUnit F.zero₄ law with law F.one₄
... | ()
noUnit F.one₄ law with law F.one₄
... | ()
noUnit F.zeta₄ law with law F.one₄
... | ()
noUnit F.zetaSquared₄ law with law F.zeta₄
... | ()
