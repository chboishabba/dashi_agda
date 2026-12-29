module DASHI.Cognition.Teleodynamics.T5Antipodal5E8NativePhaseCubeExact where

-- Johl Brown / DASHI: proposed 243+antipodal-five bridge, native labels,
-- selected Cartan completion and phase/cube integration.
-- Classical prior art: Conway--Sloane, Sphere Packings, Lattices and Groups
-- (3rd ed., 1999), doi:10.1007/978-1-4757-6568-7; Frenkel--Kac lattice
-- cocycle; Laurent Manivel, J. Algebra 304 (2006), 457--486,
-- doi:10.1016/j.jalgebra.2006.04.029 (Z3^2 E8 grading).
-- Robert L. Griess Jr. retains the original M81 product authorship.
-- JMD and Ibrahim/meta-introspector source ownership remains separate.
-- No new claim about the original Griess product or analytic zeta.
-- Source-written, not kernel-checked in this session.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Data.Product using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)

import DASHI.Reasoning.T5E8RelativeComplementCandidateExact as T5
import DASHI.Moonshine.Griess1990OriginalKernel5M81243240ChartExact as Relative
import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as Orbit
import DASHI.Foundations.SSPTritCarrier as SSP
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as Native27
import DASHI.Codec.TriadicPAdicCodec as Codec
import DASHI.Physics.Common.FiniteThreeCycleTorusExact as Torus
import DASHI.Cognition.PNF.X369OriginalTorusGroupLawExact as Group
import DASHI.Cognition.PNF.X369OriginalTorusCharacterOrthogonalityExact as Orth
import DASHI.Cognition.PNF.X369OriginalTorusSpectralBasisExact as Spectral
import DASHI.Algebra.TriadicDepthOneCharacters as C3
import DASHI.Core.GovernedIndexedResidualCubeExact as Cube
import DASHI.Core.GovernedDiagramCore as Diagram
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8BracketTransportExact as Bracket

-- Original carrier, no fresh Fin248 proxy.
BasisLabel : Set
BasisLabel = T5.Kernel5 ⊎ Orbit.AntipodalClass9

CartanLabel : Set
CartanLabel = Trit ⊎ Orbit.AntipodalClass9

data A2Block : Set where
  blockSecondAxis blockFirstAxis blockSameSign blockOppositeSign : A2Block

CartanCoordinate : Set
CartanCoordinate = A2Block × Bool

-- Exactly the selection in the finite producer: t=0,1,2 label the
-- first Cartan direction in blocks 0,1,2. Centre labels block 3 first.
-- The four noncentral antipodal classes label the second directions.
toCartan : CartanLabel → CartanCoordinate
toCartan (inj₁ zer) = blockSecondAxis , false
toCartan (inj₁ pos) = blockFirstAxis , false
toCartan (inj₁ neg) = blockSameSign , false
toCartan (inj₂ Orbit.centre9) = blockOppositeSign , false
toCartan (inj₂ Orbit.secondAxis9) = blockSecondAxis , true
toCartan (inj₂ Orbit.firstAxis9) = blockFirstAxis , true
toCartan (inj₂ Orbit.sameSignDiagonal9) = blockSameSign , true
toCartan (inj₂ Orbit.oppositeSignDiagonal9) = blockOppositeSign , true

fromCartan : CartanCoordinate → CartanLabel
fromCartan (blockSecondAxis , false) = inj₁ zer
fromCartan (blockFirstAxis , false) = inj₁ pos
fromCartan (blockSameSign , false) = inj₁ neg
fromCartan (blockOppositeSign , false) = inj₂ Orbit.centre9
fromCartan (blockSecondAxis , true) = inj₂ Orbit.secondAxis9
fromCartan (blockFirstAxis , true) = inj₂ Orbit.firstAxis9
fromCartan (blockSameSign , true) = inj₂ Orbit.sameSignDiagonal9
fromCartan (blockOppositeSign , true) = inj₂ Orbit.oppositeSignDiagonal9

cartanLeft : (x : CartanLabel) → fromCartan (toCartan x) ≡ x
cartanLeft (inj₁ zer) = refl
cartanLeft (inj₁ pos) = refl
cartanLeft (inj₁ neg) = refl
cartanLeft (inj₂ Orbit.centre9) = refl
cartanLeft (inj₂ Orbit.secondAxis9) = refl
cartanLeft (inj₂ Orbit.firstAxis9) = refl
cartanLeft (inj₂ Orbit.sameSignDiagonal9) = refl
cartanLeft (inj₂ Orbit.oppositeSignDiagonal9) = refl

cartanRight : (x : CartanCoordinate) → toCartan (fromCartan x) ≡ x
cartanRight (blockSecondAxis , false) = refl
cartanRight (blockFirstAxis , false) = refl
cartanRight (blockSameSign , false) = refl
cartanRight (blockOppositeSign , false) = refl
cartanRight (blockSecondAxis , true) = refl
cartanRight (blockFirstAxis , true) = refl
cartanRight (blockSameSign , true) = refl
cartanRight (blockOppositeSign , true) = refl

cartanChart : Bracket.Chart CartanLabel CartanCoordinate
cartanChart = record { forward = toCartan ; backward = fromCartan
                     ; left = cartanLeft ; right = cartanRight }

includeCartan : CartanLabel → BasisLabel
includeCartan (inj₁ t) = inj₁ (T5.diagonalKernel5 t)
includeCartan (inj₂ q) = inj₂ q

toResidue : Trit → Torus.Residue3
toResidue neg = Torus.residueMinus
toResidue zer = Torus.residueZero
toResidue pos = Torus.residuePlus

open Codec using ([]ᵥ; _∷ᵥ_)

zeroGrade : Torus.Torus3x3
zeroGrade = Torus.torusPoint Torus.residueZero Torus.residueZero

grade : BasisLabel → Torus.Torus3x3
grade (inj₁ (a ∷ᵥ b ∷ᵥ c ∷ᵥ d ∷ᵥ t ∷ᵥ []ᵥ)) =
  Torus.torusPoint (toResidue (Relative.minus3 a t))
                   (toResidue (Relative.minus3 b t))
grade (inj₂ q) = zeroGrade

cartanGrade : (x : CartanLabel) → grade (includeCartan x) ≡ zeroGrade
cartanGrade (inj₁ neg) = refl
cartanGrade (inj₁ zer) = refl
cartanGrade (inj₁ pos) = refl
cartanGrade (inj₂ q) = refl

------------------------------------------------------------------------
-- Actual 243 <-> original Torus3x3 × Ternary27Point rechart.
-- Consume Griess1990OriginalKernel5M81243240ChartExact's existing
-- two-sided carrier map, not its nonassociative multiplication.
------------------------------------------------------------------------

fromResidue : Torus.Residue3 → Trit
fromResidue Torus.residueMinus = neg
fromResidue Torus.residueZero = zer
fromResidue Torus.residuePlus = pos

tritResidueLeft : (x : Trit) → fromResidue (toResidue x) ≡ x
tritResidueLeft neg = refl
tritResidueLeft zer = refl
tritResidueLeft pos = refl

tritResidueRight : (x : Torus.Residue3) → toResidue (fromResidue x) ≡ x
tritResidueRight Torus.residueMinus = refl
tritResidueRight Torus.residueZero = refl
tritResidueRight Torus.residuePlus = refl

sspResidue : SSP.SSPTrit → Torus.Residue3
sspResidue x = toResidue (SSP.toTrit x)

residueSSP : Torus.Residue3 → SSP.SSPTrit
residueSSP x = SSP.fromTrit (fromResidue x)

sspResidueLeft : (x : SSP.SSPTrit) → residueSSP (sspResidue x) ≡ x
sspResidueLeft x rewrite tritResidueLeft (SSP.toTrit x)
  = SSP.fromTrit-toTrit x

sspResidueRight : (x : Torus.Residue3) → sspResidue (residueSSP x) ≡ x
sspResidueRight x rewrite SSP.toTrit-fromTrit (fromResidue x)
  = tritResidueRight x

NineByTwentySeven : Set
NineByTwentySeven = Torus.Torus3x3 × Native27.Ternary27Point

splitRelative : Relative.M81TimesF3 → NineByTwentySeven
splitRelative ((Native27.ternary27Point u v a , b) , t) =
  Torus.torusPoint (sspResidue u) (sspResidue v) ,
  Native27.ternary27Point a b (SSP.fromTrit t)

joinRelative : NineByTwentySeven → Relative.M81TimesF3
joinRelative (Torus.torusPoint u v , Native27.ternary27Point a b t) =
  (Native27.ternary27Point (residueSSP u) (residueSSP v) a , b) ,
  SSP.toTrit t

splitRelativeLeft : (x : Relative.M81TimesF3) →
  joinRelative (splitRelative x) ≡ x
splitRelativeLeft ((Native27.ternary27Point u v a , b) , t)
  rewrite sspResidueLeft u | sspResidueLeft v
        | SSP.toTrit-fromTrit t = refl

splitRelativeRight : (x : NineByTwentySeven) →
  splitRelative (joinRelative x) ≡ x
splitRelativeRight (Torus.torusPoint u v , Native27.ternary27Point a b t)
  rewrite sspResidueRight u | sspResidueRight v
        | SSP.fromTrit-toTrit t = refl

toNineByTwentySeven : T5.Kernel5 → NineByTwentySeven
toNineByTwentySeven x = splitRelative (Relative.kernel5ToM81 x)

fromNineByTwentySeven : NineByTwentySeven → T5.Kernel5
fromNineByTwentySeven x = Relative.m81ToKernel5 (joinRelative x)

nativeChartLeft : (x : T5.Kernel5) →
  fromNineByTwentySeven (toNineByTwentySeven x) ≡ x
nativeChartLeft x rewrite splitRelativeLeft (Relative.kernel5ToM81 x)
  = Relative.kernel5LeftRoundTrip x

nativeChartRight : (x : NineByTwentySeven) →
  toNineByTwentySeven (fromNineByTwentySeven x) ≡ x
nativeChartRight x rewrite Relative.m81RightRoundTrip (joinRelative x)
  = splitRelativeRight x

nativeChart : Bracket.Chart T5.Kernel5 NineByTwentySeven
nativeChart = record
  { forward = toNineByTwentySeven ; backward = fromNineByTwentySeven
  ; left = nativeChartLeft ; right = nativeChartRight }

diagonalChart : (t : Trit) →
  toNineByTwentySeven (T5.diagonalKernel5 t) ≡
    (zeroGrade , Native27.ternary27Point SSP.sspZero SSP.sspZero (SSP.fromTrit t))
diagonalChart neg = refl
diagonalChart zer = refl
diagonalChart pos = refl

-- Reuse the original X369 two-axis torus character theorem.
-- This is the phase-coefficient weld at a nonzero homogeneous bracket
-- term, not a claim that a concrete Agda E8 bracket table is checked.
phaseOf : Torus.Torus3x3 → BasisLabel → C3.C3Phase
phaseOf mode x = Orth.combinedCharacter mode (grade x)

homogeneousPhaseWeld :
  (x y z : BasisLabel) →
  (m : Torus.Torus3x3) →
  grade z ≡ Group.originalTorusAdd (grade x) (grade y) →
  phaseOf m z ≡ C3.multiplyPhase (phaseOf m x) (phaseOf m y)
homogeneousPhaseWeld x y z m eq rewrite eq =
  Spectral.originalCombinedCharacterAdd m (grade x) (grade y)

-- A concrete governed cube on the original 27-point mixed-fibre carrier.
-- Coordinate rotations below are local cyclic selector shifts. Their
-- chart-specific identification with Eisenstein rotations needs the
-- sign-sensitive lift at each nonzero tetracode coordinate.
cycle : SSP.SSPTrit → SSP.SSPTrit
cycle SSP.sspZero = SSP.sspPosOne
cycle SSP.sspPosOne = SSP.sspNegOne
cycle SSP.sspNegOne = SSP.sspZero

cycleThree : (x : SSP.SSPTrit) → cycle (cycle (cycle x)) ≡ x
cycleThree SSP.sspZero = refl
cycleThree SSP.sspPosOne = refl
cycleThree SSP.sspNegOne = refl

rotX rotY rotZ : Native27.Ternary27Point → Native27.Ternary27Point
rotX (Native27.ternary27Point a b c) = Native27.ternary27Point (cycle a) b c
rotY (Native27.ternary27Point a b c) = Native27.ternary27Point a (cycle b) c
rotZ (Native27.ternary27Point a b c) = Native27.ternary27Point a b (cycle c)

xyCommutes : (x : Native27.Ternary27Point) → rotY (rotX x) ≡ rotX (rotY x)
xyCommutes (Native27.ternary27Point a b c) = refl
xzCommutes : (x : Native27.Ternary27Point) → rotZ (rotX x) ≡ rotX (rotZ x)
xzCommutes (Native27.ternary27Point a b c) = refl
yzCommutes : (x : Native27.Ternary27Point) → rotZ (rotY x) ≡ rotY (rotZ x)
yzCommutes (Native27.ternary27Point a b c) = refl

selectorCube : Cube.Cube
selectorCube = record
  { A = Native27.Ternary27Point ; B = Native27.Ternary27Point
  ; C = Native27.Ternary27Point ; D = Native27.Ternary27Point
  ; E = Native27.Ternary27Point ; F = Native27.Ternary27Point
  ; H = Native27.Ternary27Point ; I = Native27.Ternary27Point
  ; x00 = rotX ; x10 = rotX ; x01 = rotX ; x11 = rotX
  ; y00 = rotY ; y10 = rotY ; y01 = rotY ; y11 = rotY
  ; z00 = rotZ ; z10 = rotZ ; z01 = rotZ ; z11 = rotZ }

selectorFaces : Cube.Faces selectorCube
selectorFaces = record
  { Rxy0 = λ _ → ⊥ ; Rxz0 = λ _ → ⊥ ; Ryz0 = λ _ → ⊥
  ; Rxy1 = λ _ → ⊥ ; Rxz1 = λ _ → ⊥ ; Ryz1 = λ _ → ⊥ }

selectorExactFaces : Cube.ExactFaces selectorCube selectorFaces
selectorExactFaces = record
  { pxy0 = Diagram.commutingSquareWitness xyCommutes
  ; pxz0 = Diagram.commutingSquareWitness xzCommutes
  ; pyz0 = Diagram.commutingSquareWitness yzCommutes
  ; pxy1 = Diagram.commutingSquareWitness xyCommutes
  ; pxz1 = Diagram.commutingSquareWitness xzCommutes
  ; pyz1 = Diagram.commutingSquareWitness yzCommutes }

selectorAllReversed :
  (x : Native27.Ternary27Point) →
  Cube.xyz selectorCube x ≡ Cube.zyx selectorCube x
selectorAllReversed =
  Cube.xyz-zyx {c = selectorCube} {r = selectorFaces} selectorExactFaces

------------------------------------------------------------------------
-- DASHI / Johl Brown: common E8 arithmetic action compiler.  Instantiate
-- on the original lattice, not on a new finite cube.  The concrete matrix
-- identities are executed in check_e8_coxeter_golden_phase_weld.cjs;
-- the lattice/real scalar-extension inhabitants remain separate.
-- Fibonacci prior art and the Bishop real constructors remain attributed
-- by their original owners; the generic cube compiler consumes them.
------------------------------------------------------------------------

module ArithmeticActionCube
  (L : Set) (inflate refine phase : L → L)
  (ir : (x : L) → refine (inflate x) ≡ inflate (refine x))
  (ip : (x : L) → phase (inflate x) ≡ inflate (phase x))
  (rp : (x : L) → phase (refine x) ≡ refine (phase x)) where

  arithmeticCube : Cube.Cube
  arithmeticCube = record
    { A = L ; B = L ; C = L ; D = L
    ; E = L ; F = L ; H = L ; I = L
    ; x00 = inflate ; x10 = inflate ; x01 = inflate ; x11 = inflate
    ; y00 = refine ; y10 = refine ; y01 = refine ; y11 = refine
    ; z00 = phase ; z10 = phase ; z01 = phase ; z11 = phase }

  arithmeticFaces : Cube.Faces arithmeticCube
  arithmeticFaces = record
    { Rxy0 = λ _ → ⊥ ; Rxz0 = λ _ → ⊥ ; Ryz0 = λ _ → ⊥
    ; Rxy1 = λ _ → ⊥ ; Rxz1 = λ _ → ⊥ ; Ryz1 = λ _ → ⊥ }

  arithmeticExactFaces : Cube.ExactFaces arithmeticCube arithmeticFaces
  arithmeticExactFaces = record
    { pxy0 = Diagram.commutingSquareWitness ir
    ; pxz0 = Diagram.commutingSquareWitness ip
    ; pyz0 = Diagram.commutingSquareWitness rp
    ; pxy1 = Diagram.commutingSquareWitness ir
    ; pxz1 = Diagram.commutingSquareWitness ip
    ; pyz1 = Diagram.commutingSquareWitness rp }

  arithmeticAllReversed :
    (x : L) → Cube.xyz arithmeticCube x ≡ Cube.zyx arithmeticCube x
  arithmeticAllReversed =
    Cube.xyz-zyx {c = arithmeticCube} {r = arithmeticFaces}
      arithmeticExactFaces
