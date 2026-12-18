module DASHI.Moonshine.JMDSSP42NativeIncidenceValuationExact where

-- Johl Brown-directed DASHI extension, ChatGPT-assisted, 2026-12-01.
-- JMD (James Michael DuPont): supplied Monster supersingular surface image,
-- 15 strata / 42 slots, and FRACTRAN imagery; not author of native cube.
-- Ogg, Automorphismes de courbes modulaires (1974-75), MR 417184;
-- Duncan--Ono, The Jack Daniels Problem, DOI 10.1016/j.jnt.2015.06.001.
-- Conway--Norton, Monstrous Moonshine, DOI 10.1112/blms/11.3.308.
-- Classical arithmetic counts are reused through the original spectrum owner.
-- Native cube, incidence, chosen SSP rechart and affine action are DASHI donors.
-- New result: native incidence C3 chart with exact inverse; arithmetic
-- multiplicity obstruction and signed valuation readout. Not a geometric
-- supersingular-curve realization, Monster module, or physical promotion.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Fin using (Fin)
import Data.Fin as F
open import Data.Nat using (_%_)
import DASHI.Physics.Closure.SupersingularPrimeLaneBridge as P2
import DASHI.Foundations.SSPTritCarrier as T
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as G
import DASHI.Biology.Physical.BiologicalFullCubeIncidenceExact as I
import DASHI.Moonshine.OggSSP15PhaseOrbitC3EquivarianceExact as Phase
import DASHI.Moonshine.SSP15AffineC3TranslationExact as Affine
import DASHI.Moonshine.SupersingularFrobeniusOrbitSpectrumExact as SS
import DASHI.Moonshine.OggPrimeControlMatrixExact as M
import DASHI.Physics.Closure.MoonshinePrimeLaneReceiptSurface as P
import DASHI.Moonshine.Monster196884FibreInterferenceExact as Monster
import DASHI.Foundations.RadixValuationStageBridge as Radix
import DASHI.Interop.SourceAttributionShapePolicyExact as Attribution
import DASHI.Wikimedia.IbrahimMonsterTernary27PhasePreservingFiveOrbitReductionExact as R
import DASHI.Wikimedia.IbrahimMonster42dFifteenFourteenPhaseCarrierExact as F42
import DASHI.Biology.TriadicKernelLiftQuotientExact as K
import DASHI.Moonshine.JInvariant369SSP15SignedFRACTRANBranchExact as Signed
import DASHI.Moonshine.OggSSP15PhaseOrbitBidiExact as Bidi

-- No primitive decimal carrier: retain the original distinct incidence types.
NativeIncidence : Set
NativeIncidence = I.ElementarySquare ⊎ G.Face6

-- A seed is an original XY square address or an original signed segment
-- selecting the X exterior face. The outer phase selects the cyclic plane/axis.
Seed : Set
Seed = (I.Segment2 × (I.Segment2 × T.SSPTrit)) ⊎ I.Segment2

Chart : Set
Chart = T.SSPTrit × Seed

encode : NativeIncidence → Chart
encode (inj₁ (I.xySquare a b z)) = T.sspNegOne , inj₁ (a , (b , z))
encode (inj₁ (I.yzSquare x a b)) = T.sspZero , inj₁ (a , (b , x))
encode (inj₁ (I.xzSquare b y a)) = T.sspPosOne , inj₁ (a , (b , y))
encode (inj₂ G.xNegativeFace) = T.sspNegOne , inj₂ I.lower
encode (inj₂ G.xPositiveFace) = T.sspNegOne , inj₂ I.upper
encode (inj₂ G.yNegativeFace) = T.sspZero , inj₂ I.lower
encode (inj₂ G.yPositiveFace) = T.sspZero , inj₂ I.upper
encode (inj₂ G.zNegativeFace) = T.sspPosOne , inj₂ I.lower
encode (inj₂ G.zPositiveFace) = T.sspPosOne , inj₂ I.upper

decode : Chart → NativeIncidence
decode (T.sspNegOne , inj₁ (a , (b , z))) = inj₁ (I.xySquare a b z)
decode (T.sspZero , inj₁ (a , (b , z))) = inj₁ (I.yzSquare z a b)
decode (T.sspPosOne , inj₁ (a , (b , z))) = inj₁ (I.xzSquare b z a)
decode (T.sspNegOne , inj₂ I.lower) = inj₂ G.xNegativeFace
decode (T.sspNegOne , inj₂ I.upper) = inj₂ G.xPositiveFace
decode (T.sspZero , inj₂ I.lower) = inj₂ G.yNegativeFace
decode (T.sspZero , inj₂ I.upper) = inj₂ G.yPositiveFace
decode (T.sspPosOne , inj₂ I.lower) = inj₂ G.zNegativeFace
decode (T.sspPosOne , inj₂ I.upper) = inj₂ G.zPositiveFace

decodeEncode : (x : NativeIncidence) → decode (encode x) ≡ x
decodeEncode (inj₁ (I.xySquare a b z)) = refl
decodeEncode (inj₁ (I.yzSquare x a b)) = refl
decodeEncode (inj₁ (I.xzSquare b y a)) = refl
decodeEncode (inj₂ G.xNegativeFace) = refl
decodeEncode (inj₂ G.xPositiveFace) = refl
decodeEncode (inj₂ G.yNegativeFace) = refl
decodeEncode (inj₂ G.yPositiveFace) = refl
decodeEncode (inj₂ G.zNegativeFace) = refl
decodeEncode (inj₂ G.zPositiveFace) = refl

encodeDecode : (x : Chart) → encode (decode x) ≡ x
encodeDecode (T.sspNegOne , inj₁ (a , (b , z))) = refl
encodeDecode (T.sspNegOne , inj₂ I.lower) = refl
encodeDecode (T.sspNegOne , inj₂ I.upper) = refl
encodeDecode (T.sspZero , inj₁ (a , (b , z))) = refl
encodeDecode (T.sspZero , inj₂ I.lower) = refl
encodeDecode (T.sspZero , inj₂ I.upper) = refl
encodeDecode (T.sspPosOne , inj₁ (a , (b , z))) = refl
encodeDecode (T.sspPosOne , inj₂ I.lower) = refl
encodeDecode (T.sspPosOne , inj₂ I.upper) = refl

-- Literal cyclic coordinate permutation (x,y,z) -> (z,x,y).
rotate : NativeIncidence → NativeIncidence
rotate (inj₁ (I.xySquare a b z)) = inj₁ (I.yzSquare z a b)
rotate (inj₁ (I.yzSquare x a b)) = inj₁ (I.xzSquare b x a)
rotate (inj₁ (I.xzSquare b y a)) = inj₁ (I.xySquare a b y)
rotate (inj₂ G.xNegativeFace) = inj₂ G.yNegativeFace
rotate (inj₂ G.xPositiveFace) = inj₂ G.yPositiveFace
rotate (inj₂ G.yNegativeFace) = inj₂ G.zNegativeFace
rotate (inj₂ G.yPositiveFace) = inj₂ G.zPositiveFace
rotate (inj₂ G.zNegativeFace) = inj₂ G.xNegativeFace
rotate (inj₂ G.zPositiveFace) = inj₂ G.xPositiveFace

advance : Chart → Chart
advance (p , s) = Phase.advanceOuterPhase p , s

rotateCommutes : (x : NativeIncidence) → encode (rotate x) ≡ advance (encode x)
rotateCommutes (inj₁ (I.xySquare a b z)) = refl
rotateCommutes (inj₁ (I.yzSquare x a b)) = refl
rotateCommutes (inj₁ (I.xzSquare b y a)) = refl
rotateCommutes (inj₂ G.xNegativeFace) = refl
rotateCommutes (inj₂ G.xPositiveFace) = refl
rotateCommutes (inj₂ G.yNegativeFace) = refl
rotateCommutes (inj₂ G.yPositiveFace) = refl
rotateCommutes (inj₂ G.zNegativeFace) = refl
rotateCommutes (inj₂ G.zPositiveFace) = refl

rotateCubed : (x : NativeIncidence) → rotate (rotate (rotate x)) ≡ x
rotateCubed (inj₁ (I.xySquare a b z)) = refl
rotateCubed (inj₁ (I.yzSquare x a b)) = refl
rotateCubed (inj₁ (I.xzSquare b y a)) = refl
rotateCubed (inj₂ G.xNegativeFace) = refl
rotateCubed (inj₂ G.xPositiveFace) = refl
rotateCubed (inj₂ G.yNegativeFace) = refl
rotateCubed (inj₂ G.yPositiveFace) = refl
rotateCubed (inj₂ G.zNegativeFace) = refl
rotateCubed (inj₂ G.zPositiveFace) = refl

nativeCount : Nat
nativeCount = I.countList I.allElementarySquares + G.outerFaceCount

nativeCountExact : nativeCount ≡ 42
nativeCountExact = refl

seedCount : Nat
seedCount = I.countList I.allXYSquares + I.countList I.segments

seedCountExact : seedCount ≡ 14
seedCountExact = refl

nativePhaseCount : 3 * seedCount ≡ nativeCount
nativePhaseCount = refl

-- Arithmetic observation is dependent on the actual prime label, not a
-- second primitive 42-type. p2 uses the original unique-class receipt.
slotCount : P.MonsterPrimeLane → Nat
slotCount P.p2 = 1
slotCount P.p3 = SS.rationalSupersingularCount M.prime3
slotCount P.p5 = SS.rationalSupersingularCount M.prime5
slotCount P.p7 = SS.rationalSupersingularCount M.prime7
slotCount P.p11 = SS.rationalSupersingularCount M.prime11
slotCount P.p13 = SS.rationalSupersingularCount M.prime13
slotCount P.p17 = SS.rationalSupersingularCount M.prime17
slotCount P.p19 = SS.rationalSupersingularCount M.prime19
slotCount P.p23 = SS.rationalSupersingularCount M.prime23
slotCount P.p29 = SS.rationalSupersingularCount M.prime29
slotCount P.p31 = SS.rationalSupersingularCount M.prime31
slotCount P.p41 = SS.rationalSupersingularCount M.prime41
slotCount P.p47 = SS.rationalSupersingularCount M.prime47
slotCount P.p59 = SS.rationalSupersingularCount M.prime59
slotCount P.p71 = SS.rationalSupersingularCount M.prime71

ArithmeticSlot : Set
ArithmeticSlot = Σ P.MonsterPrimeLane (λ p → Fin (slotCount p))

sumSlots : List P.MonsterPrimeLane → Nat
sumSlots [] = 0
sumSlots (p ∷ ps) = slotCount p + sumSlots ps

arithmeticCountExact : sumSlots P.canonicalMonsterPrimeLane ≡ nativeCount
arithmeticCountExact = refl

-- Any fibrewise bijective lift MUST preserve slot counts. The existing
-- chosen outer-phase permutation already fails this necessary condition.
noCountPreservingPrimePhase :
  ((p : P.MonsterPrimeLane) →
    slotCount p ≡ slotCount (Phase.advanceChosenOggPresentation p)) → ⊥
noCountPreservingPrimePhase h with h P.p47
... | ()

-- Least-significant first signed digit evaluation; separate masses avoid
-- confusing a negative digit with a missing coordinate or absent slot.
positiveDigit negativeDigit : T.SSPTrit → Nat
positiveDigit T.sspNegOne = 0
positiveDigit T.sspZero = 0
positiveDigit T.sspPosOne = 1
negativeDigit T.sspNegOne = 1
negativeDigit T.sspZero = 0
negativeDigit T.sspPosOne = 0

positiveMass negativeMass : List T.SSPTrit → Nat
positiveMass [] = 0
positiveMass (d ∷ ds) = positiveDigit d + 3 * positiveMass ds
negativeMass [] = 0
negativeMass (d ∷ ds) = negativeDigit d + 3 * negativeMass ds

firstNonzero : List T.SSPTrit → Maybe Nat
firstNonzero [] = nothing
firstNonzero (T.sspNegOne ∷ ds) = just 0
firstNonzero (T.sspPosOne ∷ ds) = just 0
firstNonzero (T.sspZero ∷ ds) with firstNonzero ds
... | nothing = nothing
... | just n = just (suc n)

dFace dSquare dIncidence dBoundary : List T.SSPTrit
dFace = T.sspZero ∷ T.sspNegOne ∷ T.sspPosOne ∷ []
dSquare = T.sspZero ∷ T.sspZero ∷ T.sspPosOne ∷ T.sspPosOne ∷ []
dIncidence = T.sspZero ∷ T.sspNegOne ∷ T.sspNegOne ∷ T.sspNegOne ∷ T.sspPosOne ∷ []
dBoundary = T.sspZero ∷ T.sspZero ∷ T.sspZero ∷ T.sspNegOne ∷ T.sspPosOne ∷ []

faceReadout : positiveMass dFace ≡ G.outerFaceCount + negativeMass dFace
faceReadout = refl
squareReadout : positiveMass dSquare ≡ I.countList I.allElementarySquares + negativeMass dSquare
squareReadout = refl
incidenceReadout : positiveMass dIncidence ≡ nativeCount + negativeMass dIncidence
incidenceReadout = refl
boundaryReadout : positiveMass dBoundary ≡ Monster.coarseSectorDimension + negativeMass dBoundary
boundaryReadout = refl

depthFace : firstNonzero dFace ≡ just 1
depthFace = refl
depthSquare : firstNonzero dSquare ≡ just 2
depthSquare = refl
depthIncidence : firstNonzero dIncidence ≡ just 1
depthIncidence = refl
depthBoundary : firstNonzero dBoundary ≡ just 3
depthBoundary = refl
zeroNotFiniteDepth : firstNonzero (T.sspZero ∷ T.sspZero ∷ []) ≡ nothing
zeroNotFiniteDepth = refl

-- Exact carry: signed masses before and after normalization agree.
incidenceCarry : positiveMass dFace + positiveMass dSquare + negativeMass dIncidence
  ≡ positiveMass dIncidence + negativeMass dFace + negativeMass dSquare
incidenceCarry = refl

-- Readout factorization, not a replacement of original p-adic field theory.
nativeFactor : nativeCount ≡ 3 * seedCount
nativeFactor = refl
squareFactor : I.countList I.allElementarySquares ≡ 3 * (3 * 4)
squareFactor = refl
faceFactor : G.outerFaceCount ≡ 3 * 2
faceFactor = refl

-- Keep existing affine +42/+12 phase and 196884 readouts as separate actions.
affineClosure : (m : Affine.MobileComplementMode3) →
  Affine.advance12 (Affine.advance42 m) ≡ m
affineClosure = Affine.advance12After42

fineCount : G.hyperfabricStateCount ≡ 19683
fineCount = G.hyperfabricStateCountIs19683
monsterCount : Monster.fibreInterferenceTotal ≡ 196884
monsterCount = Monster.fibreInterferenceTotalIs196884

attributionShape : Attribution.RequiredAttributionShape
attributionShape = Attribution.requiredAttributionShape Attribution.internalDerivedTheorem

-- A direct native geometric action, not merely a permutation of labels.
rotatePoint : G.Ternary27Point → G.Ternary27Point
rotatePoint (G.ternary27Point x y z) = G.ternary27Point z x y

rotateBond : I.PositiveBond → I.PositiveBond
rotateBond (I.xBond s y z) = I.yBond z s y
rotateBond (I.yBond x s z) = I.zBond z x s
rotateBond (I.zBond x y s) = I.xBond s x y

bondStartCommutes : (e : I.PositiveBond) →
  I.bondStart (rotateBond e) ≡ rotatePoint (I.bondStart e)
bondStartCommutes (I.xBond s y z) = refl
bondStartCommutes (I.yBond x s z) = refl
bondStartCommutes (I.zBond x y s) = refl

bondEndCommutes : (e : I.PositiveBond) →
  I.bondEnd (rotateBond e) ≡ rotatePoint (I.bondEnd e)
bondEndCommutes (I.xBond s y z) = refl
bondEndCommutes (I.yBond x s z) = refl
bondEndCommutes (I.zBond x y s) = refl

rotateSquare : I.ElementarySquare → I.ElementarySquare
rotateSquare (I.xySquare a b z) = I.yzSquare z a b
rotateSquare (I.yzSquare x a b) = I.xzSquare b x a
rotateSquare (I.xzSquare b y a) = I.xySquare a b y

-- XY -> YZ preserves the first/second path order; the other two
-- plane transitions swap it. Keep the swap, do not erase orientation.
squareXYFirst : (a b : I.Segment2) (z : T.SSPTrit) →
  rotateBond (I.lowerFirst (I.xySquare a b z)) ≡
  I.lowerFirst (rotateSquare (I.xySquare a b z))
squareXYFirst a b z = refl

squareYZFirst : (x : T.SSPTrit) (a b : I.Segment2) →
  rotateBond (I.lowerFirst (I.yzSquare x a b)) ≡
  I.lowerSecond (rotateSquare (I.yzSquare x a b))
squareYZFirst x a b = refl

squareXZFirst : (a : I.Segment2) (y : T.SSPTrit) (b : I.Segment2) →
  rotateBond (I.lowerFirst (I.xzSquare a y b)) ≡
  I.lowerSecond (rotateSquare (I.xzSquare a y b))
squareXZFirst a y b = refl

rotateFree : (x : NativeIncidence) → rotate x ≡ x → ⊥
rotateFree (inj₁ (I.xySquare a b z)) ()
rotateFree (inj₁ (I.yzSquare x a b)) ()
rotateFree (inj₁ (I.xzSquare a y b)) ()
rotateFree (inj₂ G.xNegativeFace) ()
rotateFree (inj₂ G.xPositiveFace) ()
rotateFree (inj₂ G.yNegativeFace) ()
rotateFree (inj₂ G.yPositiveFace) ()
rotateFree (inj₂ G.zNegativeFace) ()
rotateFree (inj₂ G.zPositiveFace) ()

-- Explicit p=2 owner, as opposed to an inferred odd-prime formula.
p2Source : P2.Depth1SupersingularFieldCompletion P.p2
p2Source = P2.p2Depth1SupersingularFieldCompletion

-- Exact power-of-three factor and unit residue certificates.
-- firstNonzero above is a digit-origin observation, not a redefinition
-- of the analytic p-adic valuation (zero has no finite depth).
faceValuationFactor : G.outerFaceCount ≡ Radix.radixPower 3 1 * 2
faceValuationFactor = refl
squareValuationFactor : I.countList I.allElementarySquares ≡ Radix.radixPower 3 2 * 4
squareValuationFactor = refl
incidenceValuationFactor : nativeCount ≡ Radix.radixPower 3 1 * 14
incidenceValuationFactor = refl
boundaryValuationFactor : Monster.coarseSectorDimension ≡ Radix.radixPower 3 3 * 2
boundaryValuationFactor = refl
unitTwo : 2 % 3 ≡ 2
unitTwo = refl
unitFour : 4 % 3 ≡ 1
unitFour = refl
unitFourteen : 14 % 3 ≡ 2
unitFourteen = refl

-- The original Ibrahim-sourced/DASHI formal five-orbit quotient has one
-- distinguished centre and four noncentral orbits. A chosen two-bit chart
-- on the four noncentral orbits gives the two native segment coordinates.
-- The two nonzero centre phases give the two exterior-face seeds.
-- This is an explicit reversible INDEX chart, not a claim about prime,
-- D4, or geometric supersingular-curve actions.
seedToOrbit : Seed → R.PhaseOrbit15
seedToOrbit (inj₁ (I.lower , (I.lower , t))) = t , K.firstAxisOrbit
seedToOrbit (inj₁ (I.lower , (I.upper , t))) = t , K.secondAxisOrbit
seedToOrbit (inj₁ (I.upper , (I.lower , t))) = t , K.equalSignOrbit
seedToOrbit (inj₁ (I.upper , (I.upper , t))) = t , K.oppositeSignOrbit
seedToOrbit (inj₂ I.lower) = T.sspNegOne , K.zeroOrbit
seedToOrbit (inj₂ I.upper) = T.sspPosOne , K.zeroOrbit

orbitToSeed : R.PhaseOrbit15 → Maybe Seed
orbitToSeed (t , K.firstAxisOrbit) = just (inj₁ (I.lower , (I.lower , t)))
orbitToSeed (t , K.secondAxisOrbit) = just (inj₁ (I.lower , (I.upper , t)))
orbitToSeed (t , K.equalSignOrbit) = just (inj₁ (I.upper , (I.lower , t)))
orbitToSeed (t , K.oppositeSignOrbit) = just (inj₁ (I.upper , (I.upper , t)))
orbitToSeed (T.sspNegOne , K.zeroOrbit) = just (inj₂ I.lower)
orbitToSeed (T.sspPosOne , K.zeroOrbit) = just (inj₂ I.upper)
orbitToSeed (T.sspZero , K.zeroOrbit) = nothing

seedRoundTrip : (s : Seed) → orbitToSeed (seedToOrbit s) ≡ just s
seedRoundTrip (inj₁ (I.lower , (I.lower , t))) = refl
seedRoundTrip (inj₁ (I.lower , (I.upper , t))) = refl
seedRoundTrip (inj₁ (I.upper , (I.lower , t))) = refl
seedRoundTrip (inj₁ (I.upper , (I.upper , t))) = refl
seedRoundTrip (inj₂ I.lower) = refl
seedRoundTrip (inj₂ I.upper) = refl

-- The one refused point is exactly the distinguished neutral in the
-- earlier 15 -> 14 -> 42 owner, not all zero-valued pointed states.
refusedNeutral : R.phaseOrbitToSSP15 (T.sspZero , K.zeroOrbit)
  ≡ F42.distinguishedNeutralLane
refusedNeutral = refl

seedReopen : R.PhaseOrbit15 → Maybe R.PhaseOrbit15
seedReopen p with orbitToSeed p
... | nothing = nothing
... | just s = just (seedToOrbit s)

seedReopenNonNeutral : (p : R.PhaseOrbit15) →
  (p ≡ (T.sspZero , K.zeroOrbit) → ⊥) →
  seedReopen p ≡ just p
seedReopenNonNeutral (t , K.firstAxisOrbit) neq = refl
seedReopenNonNeutral (t , K.secondAxisOrbit) neq = refl
seedReopenNonNeutral (t , K.equalSignOrbit) neq = refl
seedReopenNonNeutral (t , K.oppositeSignOrbit) neq = refl
seedReopenNonNeutral (T.sspNegOne , K.zeroOrbit) neq = refl
seedReopenNonNeutral (T.sspPosOne , K.zeroOrbit) neq = refl
seedReopenNonNeutral (T.sspZero , K.zeroOrbit) neq with neq refl
... | ()

-- Source-owned pointed signed FRACTRAN input, preserving selected prime
-- even at zero multiplicity; outer incidence phase remains independent.
seedToPointed : Seed → Signed.PointedSignedSSPLane
seedToPointed s = Signed.internalLaneToPointedSigned (R.phaseOrbitToSSP15 (seedToOrbit s))

pointedToSeed : Signed.PointedSignedSSPLane → Maybe Seed
pointedToSeed p = orbitToSeed (R.ssp15ToPhaseOrbit (Signed.pointedSignedToCoarseInternal p))

pointedSeedRoundTrip : (s : Seed) → pointedToSeed (seedToPointed s) ≡ just s
pointedSeedRoundTrip s
  rewrite Signed.internalPointedCoarseRoundTrip (R.phaseOrbitToSSP15 (seedToOrbit s))
        | R.phaseOrbitSSP15RoundTrip (seedToOrbit s)
  = seedRoundTrip s

seedPrime : Seed → P.MonsterPrimeLane
seedPrime s = Signed.selectedPrime (seedToPointed s)

-- The seed chart omits p3 only in the CHOSEN internal indexing.
-- It is not an arithmetic statement that p3 is absent from SSP15.
seedPrimeAgreesWithBidi : (s : Seed) → seedPrime s ≡ Bidi.phaseOrbit15ToOgg (seedToOrbit s)
seedPrimeAgreesWithBidi (inj₁ (I.lower , (I.lower , t))) = refl
seedPrimeAgreesWithBidi (inj₁ (I.lower , (I.upper , t))) = refl
seedPrimeAgreesWithBidi (inj₁ (I.upper , (I.lower , t))) = refl
seedPrimeAgreesWithBidi (inj₁ (I.upper , (I.upper , t))) = refl
seedPrimeAgreesWithBidi (inj₂ I.lower) = refl
seedPrimeAgreesWithBidi (inj₂ I.upper) = refl

-- Chosen source-slot rechart: match the native square cycles to common
-- rank layers of the five existing prime-phase triples, in source order.
-- The original face cycles carry the leftover arithmetic slots with their
-- prime/rank retained. No equivariance is claimed on those residual faces.
-- This is distinct from the seedPrime readout above: two observer maps.
chartToArithmetic : Chart → ArithmeticSlot
chartToArithmetic (T.sspNegOne , inj₁ (I.lower , (I.lower , T.sspNegOne))) = P.p2 , F.zero
chartToArithmetic (T.sspZero , inj₁ (I.lower , (I.lower , T.sspNegOne))) = P.p3 , F.zero
chartToArithmetic (T.sspPosOne , inj₁ (I.lower , (I.lower , T.sspNegOne))) = P.p5 , F.zero
chartToArithmetic (T.sspNegOne , inj₁ (I.lower , (I.lower , T.sspZero))) = P.p7 , F.zero
chartToArithmetic (T.sspZero , inj₁ (I.lower , (I.lower , T.sspZero))) = P.p11 , F.zero
chartToArithmetic (T.sspPosOne , inj₁ (I.lower , (I.lower , T.sspZero))) = P.p13 , F.zero
chartToArithmetic (T.sspNegOne , inj₁ (I.lower , (I.lower , T.sspPosOne))) = P.p17 , F.zero
chartToArithmetic (T.sspZero , inj₁ (I.lower , (I.lower , T.sspPosOne))) = P.p19 , F.zero
chartToArithmetic (T.sspPosOne , inj₁ (I.lower , (I.lower , T.sspPosOne))) = P.p23 , F.zero
chartToArithmetic (T.sspNegOne , inj₁ (I.lower , (I.upper , T.sspNegOne))) = P.p17 , F.suc (F.zero)
chartToArithmetic (T.sspZero , inj₁ (I.lower , (I.upper , T.sspNegOne))) = P.p19 , F.suc (F.zero)
chartToArithmetic (T.sspPosOne , inj₁ (I.lower , (I.upper , T.sspNegOne))) = P.p23 , F.suc (F.zero)
chartToArithmetic (T.sspNegOne , inj₁ (I.lower , (I.upper , T.sspZero))) = P.p29 , F.zero
chartToArithmetic (T.sspZero , inj₁ (I.lower , (I.upper , T.sspZero))) = P.p31 , F.zero
chartToArithmetic (T.sspPosOne , inj₁ (I.lower , (I.upper , T.sspZero))) = P.p41 , F.zero
chartToArithmetic (T.sspNegOne , inj₁ (I.lower , (I.upper , T.sspPosOne))) = P.p29 , F.suc (F.zero)
chartToArithmetic (T.sspZero , inj₁ (I.lower , (I.upper , T.sspPosOne))) = P.p31 , F.suc (F.zero)
chartToArithmetic (T.sspPosOne , inj₁ (I.lower , (I.upper , T.sspPosOne))) = P.p41 , F.suc (F.zero)
chartToArithmetic (T.sspNegOne , inj₁ (I.upper , (I.lower , T.sspNegOne))) = P.p29 , F.suc (F.suc (F.zero))
chartToArithmetic (T.sspZero , inj₁ (I.upper , (I.lower , T.sspNegOne))) = P.p31 , F.suc (F.suc (F.zero))
chartToArithmetic (T.sspPosOne , inj₁ (I.upper , (I.lower , T.sspNegOne))) = P.p41 , F.suc (F.suc (F.zero))
chartToArithmetic (T.sspNegOne , inj₁ (I.upper , (I.lower , T.sspZero))) = P.p47 , F.zero
chartToArithmetic (T.sspZero , inj₁ (I.upper , (I.lower , T.sspZero))) = P.p59 , F.zero
chartToArithmetic (T.sspPosOne , inj₁ (I.upper , (I.lower , T.sspZero))) = P.p71 , F.zero
chartToArithmetic (T.sspNegOne , inj₁ (I.upper , (I.lower , T.sspPosOne))) = P.p47 , F.suc (F.zero)
chartToArithmetic (T.sspZero , inj₁ (I.upper , (I.lower , T.sspPosOne))) = P.p59 , F.suc (F.zero)
chartToArithmetic (T.sspPosOne , inj₁ (I.upper , (I.lower , T.sspPosOne))) = P.p71 , F.suc (F.zero)
chartToArithmetic (T.sspNegOne , inj₁ (I.upper , (I.upper , T.sspNegOne))) = P.p47 , F.suc (F.suc (F.zero))
chartToArithmetic (T.sspZero , inj₁ (I.upper , (I.upper , T.sspNegOne))) = P.p59 , F.suc (F.suc (F.zero))
chartToArithmetic (T.sspPosOne , inj₁ (I.upper , (I.upper , T.sspNegOne))) = P.p71 , F.suc (F.suc (F.zero))
chartToArithmetic (T.sspNegOne , inj₁ (I.upper , (I.upper , T.sspZero))) = P.p47 , F.suc (F.suc (F.suc (F.zero)))
chartToArithmetic (T.sspZero , inj₁ (I.upper , (I.upper , T.sspZero))) = P.p59 , F.suc (F.suc (F.suc (F.zero)))
chartToArithmetic (T.sspPosOne , inj₁ (I.upper , (I.upper , T.sspZero))) = P.p71 , F.suc (F.suc (F.suc (F.zero)))
chartToArithmetic (T.sspNegOne , inj₁ (I.upper , (I.upper , T.sspPosOne))) = P.p47 , F.suc (F.suc (F.suc (F.suc (F.zero))))
chartToArithmetic (T.sspZero , inj₁ (I.upper , (I.upper , T.sspPosOne))) = P.p59 , F.suc (F.suc (F.suc (F.suc (F.zero))))
chartToArithmetic (T.sspPosOne , inj₁ (I.upper , (I.upper , T.sspPosOne))) = P.p71 , F.suc (F.suc (F.suc (F.suc (F.zero))))
chartToArithmetic (T.sspNegOne , inj₂ I.lower) = P.p11 , F.suc (F.zero)
chartToArithmetic (T.sspZero , inj₂ I.lower) = P.p23 , F.suc (F.suc (F.zero))
chartToArithmetic (T.sspPosOne , inj₂ I.lower) = P.p41 , F.suc (F.suc (F.suc (F.zero)))
chartToArithmetic (T.sspNegOne , inj₂ I.upper) = P.p59 , F.suc (F.suc (F.suc (F.suc (F.suc (F.zero)))))
chartToArithmetic (T.sspZero , inj₂ I.upper) = P.p71 , F.suc (F.suc (F.suc (F.suc (F.suc (F.zero)))))
chartToArithmetic (T.sspPosOne , inj₂ I.upper) = P.p71 , F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.zero))))))

arithmeticToChart : ArithmeticSlot → Chart
arithmeticToChart (P.p2 , F.zero) = T.sspNegOne , inj₁ (I.lower , (I.lower , T.sspNegOne))
arithmeticToChart (P.p3 , F.zero) = T.sspZero , inj₁ (I.lower , (I.lower , T.sspNegOne))
arithmeticToChart (P.p5 , F.zero) = T.sspPosOne , inj₁ (I.lower , (I.lower , T.sspNegOne))
arithmeticToChart (P.p7 , F.zero) = T.sspNegOne , inj₁ (I.lower , (I.lower , T.sspZero))
arithmeticToChart (P.p11 , F.zero) = T.sspZero , inj₁ (I.lower , (I.lower , T.sspZero))
arithmeticToChart (P.p13 , F.zero) = T.sspPosOne , inj₁ (I.lower , (I.lower , T.sspZero))
arithmeticToChart (P.p17 , F.zero) = T.sspNegOne , inj₁ (I.lower , (I.lower , T.sspPosOne))
arithmeticToChart (P.p19 , F.zero) = T.sspZero , inj₁ (I.lower , (I.lower , T.sspPosOne))
arithmeticToChart (P.p23 , F.zero) = T.sspPosOne , inj₁ (I.lower , (I.lower , T.sspPosOne))
arithmeticToChart (P.p17 , F.suc (F.zero)) = T.sspNegOne , inj₁ (I.lower , (I.upper , T.sspNegOne))
arithmeticToChart (P.p19 , F.suc (F.zero)) = T.sspZero , inj₁ (I.lower , (I.upper , T.sspNegOne))
arithmeticToChart (P.p23 , F.suc (F.zero)) = T.sspPosOne , inj₁ (I.lower , (I.upper , T.sspNegOne))
arithmeticToChart (P.p29 , F.zero) = T.sspNegOne , inj₁ (I.lower , (I.upper , T.sspZero))
arithmeticToChart (P.p31 , F.zero) = T.sspZero , inj₁ (I.lower , (I.upper , T.sspZero))
arithmeticToChart (P.p41 , F.zero) = T.sspPosOne , inj₁ (I.lower , (I.upper , T.sspZero))
arithmeticToChart (P.p29 , F.suc (F.zero)) = T.sspNegOne , inj₁ (I.lower , (I.upper , T.sspPosOne))
arithmeticToChart (P.p31 , F.suc (F.zero)) = T.sspZero , inj₁ (I.lower , (I.upper , T.sspPosOne))
arithmeticToChart (P.p41 , F.suc (F.zero)) = T.sspPosOne , inj₁ (I.lower , (I.upper , T.sspPosOne))
arithmeticToChart (P.p29 , F.suc (F.suc (F.zero))) = T.sspNegOne , inj₁ (I.upper , (I.lower , T.sspNegOne))
arithmeticToChart (P.p31 , F.suc (F.suc (F.zero))) = T.sspZero , inj₁ (I.upper , (I.lower , T.sspNegOne))
arithmeticToChart (P.p41 , F.suc (F.suc (F.zero))) = T.sspPosOne , inj₁ (I.upper , (I.lower , T.sspNegOne))
arithmeticToChart (P.p47 , F.zero) = T.sspNegOne , inj₁ (I.upper , (I.lower , T.sspZero))
arithmeticToChart (P.p59 , F.zero) = T.sspZero , inj₁ (I.upper , (I.lower , T.sspZero))
arithmeticToChart (P.p71 , F.zero) = T.sspPosOne , inj₁ (I.upper , (I.lower , T.sspZero))
arithmeticToChart (P.p47 , F.suc (F.zero)) = T.sspNegOne , inj₁ (I.upper , (I.lower , T.sspPosOne))
arithmeticToChart (P.p59 , F.suc (F.zero)) = T.sspZero , inj₁ (I.upper , (I.lower , T.sspPosOne))
arithmeticToChart (P.p71 , F.suc (F.zero)) = T.sspPosOne , inj₁ (I.upper , (I.lower , T.sspPosOne))
arithmeticToChart (P.p47 , F.suc (F.suc (F.zero))) = T.sspNegOne , inj₁ (I.upper , (I.upper , T.sspNegOne))
arithmeticToChart (P.p59 , F.suc (F.suc (F.zero))) = T.sspZero , inj₁ (I.upper , (I.upper , T.sspNegOne))
arithmeticToChart (P.p71 , F.suc (F.suc (F.zero))) = T.sspPosOne , inj₁ (I.upper , (I.upper , T.sspNegOne))
arithmeticToChart (P.p47 , F.suc (F.suc (F.suc (F.zero)))) = T.sspNegOne , inj₁ (I.upper , (I.upper , T.sspZero))
arithmeticToChart (P.p59 , F.suc (F.suc (F.suc (F.zero)))) = T.sspZero , inj₁ (I.upper , (I.upper , T.sspZero))
arithmeticToChart (P.p71 , F.suc (F.suc (F.suc (F.zero)))) = T.sspPosOne , inj₁ (I.upper , (I.upper , T.sspZero))
arithmeticToChart (P.p47 , F.suc (F.suc (F.suc (F.suc (F.zero))))) = T.sspNegOne , inj₁ (I.upper , (I.upper , T.sspPosOne))
arithmeticToChart (P.p59 , F.suc (F.suc (F.suc (F.suc (F.zero))))) = T.sspZero , inj₁ (I.upper , (I.upper , T.sspPosOne))
arithmeticToChart (P.p71 , F.suc (F.suc (F.suc (F.suc (F.zero))))) = T.sspPosOne , inj₁ (I.upper , (I.upper , T.sspPosOne))
arithmeticToChart (P.p11 , F.suc (F.zero)) = T.sspNegOne , inj₂ I.lower
arithmeticToChart (P.p23 , F.suc (F.suc (F.zero))) = T.sspZero , inj₂ I.lower
arithmeticToChart (P.p41 , F.suc (F.suc (F.suc (F.zero)))) = T.sspPosOne , inj₂ I.lower
arithmeticToChart (P.p59 , F.suc (F.suc (F.suc (F.suc (F.suc (F.zero)))))) = T.sspNegOne , inj₂ I.upper
arithmeticToChart (P.p71 , F.suc (F.suc (F.suc (F.suc (F.suc (F.zero)))))) = T.sspZero , inj₂ I.upper
arithmeticToChart (P.p71 , F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.zero))))))) = T.sspPosOne , inj₂ I.upper

chartArithmeticRoundTrip : (x : Chart) → arithmeticToChart (chartToArithmetic x) ≡ x
chartArithmeticRoundTrip (T.sspNegOne , inj₁ (I.lower , (I.lower , T.sspNegOne))) = refl
chartArithmeticRoundTrip (T.sspZero , inj₁ (I.lower , (I.lower , T.sspNegOne))) = refl
chartArithmeticRoundTrip (T.sspPosOne , inj₁ (I.lower , (I.lower , T.sspNegOne))) = refl
chartArithmeticRoundTrip (T.sspNegOne , inj₁ (I.lower , (I.lower , T.sspZero))) = refl
chartArithmeticRoundTrip (T.sspZero , inj₁ (I.lower , (I.lower , T.sspZero))) = refl
chartArithmeticRoundTrip (T.sspPosOne , inj₁ (I.lower , (I.lower , T.sspZero))) = refl
chartArithmeticRoundTrip (T.sspNegOne , inj₁ (I.lower , (I.lower , T.sspPosOne))) = refl
chartArithmeticRoundTrip (T.sspZero , inj₁ (I.lower , (I.lower , T.sspPosOne))) = refl
chartArithmeticRoundTrip (T.sspPosOne , inj₁ (I.lower , (I.lower , T.sspPosOne))) = refl
chartArithmeticRoundTrip (T.sspNegOne , inj₁ (I.lower , (I.upper , T.sspNegOne))) = refl
chartArithmeticRoundTrip (T.sspZero , inj₁ (I.lower , (I.upper , T.sspNegOne))) = refl
chartArithmeticRoundTrip (T.sspPosOne , inj₁ (I.lower , (I.upper , T.sspNegOne))) = refl
chartArithmeticRoundTrip (T.sspNegOne , inj₁ (I.lower , (I.upper , T.sspZero))) = refl
chartArithmeticRoundTrip (T.sspZero , inj₁ (I.lower , (I.upper , T.sspZero))) = refl
chartArithmeticRoundTrip (T.sspPosOne , inj₁ (I.lower , (I.upper , T.sspZero))) = refl
chartArithmeticRoundTrip (T.sspNegOne , inj₁ (I.lower , (I.upper , T.sspPosOne))) = refl
chartArithmeticRoundTrip (T.sspZero , inj₁ (I.lower , (I.upper , T.sspPosOne))) = refl
chartArithmeticRoundTrip (T.sspPosOne , inj₁ (I.lower , (I.upper , T.sspPosOne))) = refl
chartArithmeticRoundTrip (T.sspNegOne , inj₁ (I.upper , (I.lower , T.sspNegOne))) = refl
chartArithmeticRoundTrip (T.sspZero , inj₁ (I.upper , (I.lower , T.sspNegOne))) = refl
chartArithmeticRoundTrip (T.sspPosOne , inj₁ (I.upper , (I.lower , T.sspNegOne))) = refl
chartArithmeticRoundTrip (T.sspNegOne , inj₁ (I.upper , (I.lower , T.sspZero))) = refl
chartArithmeticRoundTrip (T.sspZero , inj₁ (I.upper , (I.lower , T.sspZero))) = refl
chartArithmeticRoundTrip (T.sspPosOne , inj₁ (I.upper , (I.lower , T.sspZero))) = refl
chartArithmeticRoundTrip (T.sspNegOne , inj₁ (I.upper , (I.lower , T.sspPosOne))) = refl
chartArithmeticRoundTrip (T.sspZero , inj₁ (I.upper , (I.lower , T.sspPosOne))) = refl
chartArithmeticRoundTrip (T.sspPosOne , inj₁ (I.upper , (I.lower , T.sspPosOne))) = refl
chartArithmeticRoundTrip (T.sspNegOne , inj₁ (I.upper , (I.upper , T.sspNegOne))) = refl
chartArithmeticRoundTrip (T.sspZero , inj₁ (I.upper , (I.upper , T.sspNegOne))) = refl
chartArithmeticRoundTrip (T.sspPosOne , inj₁ (I.upper , (I.upper , T.sspNegOne))) = refl
chartArithmeticRoundTrip (T.sspNegOne , inj₁ (I.upper , (I.upper , T.sspZero))) = refl
chartArithmeticRoundTrip (T.sspZero , inj₁ (I.upper , (I.upper , T.sspZero))) = refl
chartArithmeticRoundTrip (T.sspPosOne , inj₁ (I.upper , (I.upper , T.sspZero))) = refl
chartArithmeticRoundTrip (T.sspNegOne , inj₁ (I.upper , (I.upper , T.sspPosOne))) = refl
chartArithmeticRoundTrip (T.sspZero , inj₁ (I.upper , (I.upper , T.sspPosOne))) = refl
chartArithmeticRoundTrip (T.sspPosOne , inj₁ (I.upper , (I.upper , T.sspPosOne))) = refl
chartArithmeticRoundTrip (T.sspNegOne , inj₂ I.lower) = refl
chartArithmeticRoundTrip (T.sspZero , inj₂ I.lower) = refl
chartArithmeticRoundTrip (T.sspPosOne , inj₂ I.lower) = refl
chartArithmeticRoundTrip (T.sspNegOne , inj₂ I.upper) = refl
chartArithmeticRoundTrip (T.sspZero , inj₂ I.upper) = refl
chartArithmeticRoundTrip (T.sspPosOne , inj₂ I.upper) = refl

arithmeticChartRoundTrip : (x : ArithmeticSlot) → chartToArithmetic (arithmeticToChart x) ≡ x
arithmeticChartRoundTrip (P.p2 , F.zero) = refl
arithmeticChartRoundTrip (P.p3 , F.zero) = refl
arithmeticChartRoundTrip (P.p5 , F.zero) = refl
arithmeticChartRoundTrip (P.p7 , F.zero) = refl
arithmeticChartRoundTrip (P.p11 , F.zero) = refl
arithmeticChartRoundTrip (P.p13 , F.zero) = refl
arithmeticChartRoundTrip (P.p17 , F.zero) = refl
arithmeticChartRoundTrip (P.p19 , F.zero) = refl
arithmeticChartRoundTrip (P.p23 , F.zero) = refl
arithmeticChartRoundTrip (P.p17 , F.suc (F.zero)) = refl
arithmeticChartRoundTrip (P.p19 , F.suc (F.zero)) = refl
arithmeticChartRoundTrip (P.p23 , F.suc (F.zero)) = refl
arithmeticChartRoundTrip (P.p29 , F.zero) = refl
arithmeticChartRoundTrip (P.p31 , F.zero) = refl
arithmeticChartRoundTrip (P.p41 , F.zero) = refl
arithmeticChartRoundTrip (P.p29 , F.suc (F.zero)) = refl
arithmeticChartRoundTrip (P.p31 , F.suc (F.zero)) = refl
arithmeticChartRoundTrip (P.p41 , F.suc (F.zero)) = refl
arithmeticChartRoundTrip (P.p29 , F.suc (F.suc (F.zero))) = refl
arithmeticChartRoundTrip (P.p31 , F.suc (F.suc (F.zero))) = refl
arithmeticChartRoundTrip (P.p41 , F.suc (F.suc (F.zero))) = refl
arithmeticChartRoundTrip (P.p47 , F.zero) = refl
arithmeticChartRoundTrip (P.p59 , F.zero) = refl
arithmeticChartRoundTrip (P.p71 , F.zero) = refl
arithmeticChartRoundTrip (P.p47 , F.suc (F.zero)) = refl
arithmeticChartRoundTrip (P.p59 , F.suc (F.zero)) = refl
arithmeticChartRoundTrip (P.p71 , F.suc (F.zero)) = refl
arithmeticChartRoundTrip (P.p47 , F.suc (F.suc (F.zero))) = refl
arithmeticChartRoundTrip (P.p59 , F.suc (F.suc (F.zero))) = refl
arithmeticChartRoundTrip (P.p71 , F.suc (F.suc (F.zero))) = refl
arithmeticChartRoundTrip (P.p47 , F.suc (F.suc (F.suc (F.zero)))) = refl
arithmeticChartRoundTrip (P.p59 , F.suc (F.suc (F.suc (F.zero)))) = refl
arithmeticChartRoundTrip (P.p71 , F.suc (F.suc (F.suc (F.zero)))) = refl
arithmeticChartRoundTrip (P.p47 , F.suc (F.suc (F.suc (F.suc (F.zero))))) = refl
arithmeticChartRoundTrip (P.p59 , F.suc (F.suc (F.suc (F.suc (F.zero))))) = refl
arithmeticChartRoundTrip (P.p71 , F.suc (F.suc (F.suc (F.suc (F.zero))))) = refl
arithmeticChartRoundTrip (P.p11 , F.suc (F.zero)) = refl
arithmeticChartRoundTrip (P.p23 , F.suc (F.suc (F.zero))) = refl
arithmeticChartRoundTrip (P.p41 , F.suc (F.suc (F.suc (F.zero)))) = refl
arithmeticChartRoundTrip (P.p59 , F.suc (F.suc (F.suc (F.suc (F.suc (F.zero)))))) = refl
arithmeticChartRoundTrip (P.p71 , F.suc (F.suc (F.suc (F.suc (F.suc (F.zero)))))) = refl
arithmeticChartRoundTrip (P.p71 , F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.zero))))))) = refl

squarePrimeCommutes : (t : T.SSPTrit) (a b : I.Segment2) (z : T.SSPTrit) →
  proj₁ (chartToArithmetic (advance (t , inj₁ (a , (b , z))))) ≡
  Phase.advanceChosenOggPresentation (proj₁ (chartToArithmetic (t , inj₁ (a , (b , z)))))
squarePrimeCommutes T.sspNegOne I.lower I.lower T.sspNegOne = refl
squarePrimeCommutes T.sspZero I.lower I.lower T.sspNegOne = refl
squarePrimeCommutes T.sspPosOne I.lower I.lower T.sspNegOne = refl
squarePrimeCommutes T.sspNegOne I.lower I.lower T.sspZero = refl
squarePrimeCommutes T.sspZero I.lower I.lower T.sspZero = refl
squarePrimeCommutes T.sspPosOne I.lower I.lower T.sspZero = refl
squarePrimeCommutes T.sspNegOne I.lower I.lower T.sspPosOne = refl
squarePrimeCommutes T.sspZero I.lower I.lower T.sspPosOne = refl
squarePrimeCommutes T.sspPosOne I.lower I.lower T.sspPosOne = refl
squarePrimeCommutes T.sspNegOne I.lower I.upper T.sspNegOne = refl
squarePrimeCommutes T.sspZero I.lower I.upper T.sspNegOne = refl
squarePrimeCommutes T.sspPosOne I.lower I.upper T.sspNegOne = refl
squarePrimeCommutes T.sspNegOne I.lower I.upper T.sspZero = refl
squarePrimeCommutes T.sspZero I.lower I.upper T.sspZero = refl
squarePrimeCommutes T.sspPosOne I.lower I.upper T.sspZero = refl
squarePrimeCommutes T.sspNegOne I.lower I.upper T.sspPosOne = refl
squarePrimeCommutes T.sspZero I.lower I.upper T.sspPosOne = refl
squarePrimeCommutes T.sspPosOne I.lower I.upper T.sspPosOne = refl
squarePrimeCommutes T.sspNegOne I.upper I.lower T.sspNegOne = refl
squarePrimeCommutes T.sspZero I.upper I.lower T.sspNegOne = refl
squarePrimeCommutes T.sspPosOne I.upper I.lower T.sspNegOne = refl
squarePrimeCommutes T.sspNegOne I.upper I.lower T.sspZero = refl
squarePrimeCommutes T.sspZero I.upper I.lower T.sspZero = refl
squarePrimeCommutes T.sspPosOne I.upper I.lower T.sspZero = refl
squarePrimeCommutes T.sspNegOne I.upper I.lower T.sspPosOne = refl
squarePrimeCommutes T.sspZero I.upper I.lower T.sspPosOne = refl
squarePrimeCommutes T.sspPosOne I.upper I.lower T.sspPosOne = refl
squarePrimeCommutes T.sspNegOne I.upper I.upper T.sspNegOne = refl
squarePrimeCommutes T.sspZero I.upper I.upper T.sspNegOne = refl
squarePrimeCommutes T.sspPosOne I.upper I.upper T.sspNegOne = refl
squarePrimeCommutes T.sspNegOne I.upper I.upper T.sspZero = refl
squarePrimeCommutes T.sspZero I.upper I.upper T.sspZero = refl
squarePrimeCommutes T.sspPosOne I.upper I.upper T.sspZero = refl
squarePrimeCommutes T.sspNegOne I.upper I.upper T.sspPosOne = refl
squarePrimeCommutes T.sspZero I.upper I.upper T.sspPosOne = refl
squarePrimeCommutes T.sspPosOne I.upper I.upper T.sspPosOne = refl

-- Explicit residual failure on an original exterior-face cycle.
facePrimeDoesNotCommute :
  proj₁ (chartToArithmetic (advance (T.sspNegOne , inj₂ I.lower))) ≡
  Phase.advanceChosenOggPresentation (proj₁ (chartToArithmetic (T.sspNegOne , inj₂ I.lower))) → ⊥
facePrimeDoesNotCommute ()

-- Distinct observers: the seed prime is constant through outer incidence
-- rotation; the arithmetic slot prime generally is not.
seedPrimeRotationInvariant : (t : T.SSPTrit) (s : Seed) →
  seedPrime (proj₂ (advance (t , s))) ≡ seedPrime s
seedPrimeRotationInvariant t s = refl
