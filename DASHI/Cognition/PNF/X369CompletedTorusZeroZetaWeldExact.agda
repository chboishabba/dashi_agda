module DASHI.Cognition.PNF.X369CompletedTorusZeroZetaWeldExact where

-- Original Leech-LILA: Anatolii Kornienko. Classical finite Fourier
-- analysis (Terras), E8 Weyl/A2 roots; DASHI source crosswalk.
-- Concrete first-Tits, original torus and cyclotomic owners reused.
-- Source-written; exact real radical/root-matrix realization separately
-- executed, no Agda kernel receipt or learned network symmetry implied.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using ([]; _∷_)
import DASHI.Cognition.PNF.X369InputIndexedFutureConsumerExact as Future
open import Agda.Builtin.Nat using (Nat) renaming (_*_ to _*N_; _+_ to _+N_)
open import Data.Integer using (ℤ; _+_; _-_; _*_; +_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:-_; _:*_; con; _:=_)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans)
import DASHI.Physics.Common.FiniteThreeCycleTorusExact as T
import DASHI.Cognition.PNF.X369OriginalTorusGroupLawExact as G
import DASHI.Cognition.PNF.X369OriginalTorusCharacterOrthogonalityExact as O
import DASHI.Cognition.PNF.X369OriginalTorusSpectralBasisExact as F
import DASHI.Algebra.TriadicDepthOneCharacters as P
import DASHI.Foundations.SSPTritCarrier as SSP
import DASHI.Mathematics.Algebra.Ternary27FirstTitsAlbertExact as Tits
import DASHI.Biology.IITCubeFirstTitsSL3TranslationIntersectionExact as Cube
import DASHI.Analysis.ZetaIrrationalFibreCommutingSquareBidiExact as Square

completedWidth : 432 ≡ 48 *N 9
completedWidth = refl
nonconstantPlusDC : 432 ≡ 384 +N 48
nonconstantPlusDC = refl

toSSP : T.Residue3 → SSP.SSPTrit
toSSP T.residueMinus = SSP.sspNegOne
toSSP T.residueZero = SSP.sspZero
toSSP T.residuePlus = SSP.sspPosOne

fromSSP : SSP.SSPTrit → T.Residue3
fromSSP SSP.sspNegOne = T.residueMinus
fromSSP SSP.sspZero = T.residueZero
fromSSP SSP.sspPosOne = T.residuePlus

residueRoundtrip : ∀ x → fromSSP (toSSP x) ≡ x
residueRoundtrip T.residueMinus = refl
residueRoundtrip T.residueZero = refl
residueRoundtrip T.residuePlus = refl

sspRoundtrip : ∀ x → toSSP (fromSSP x) ≡ x
sspRoundtrip SSP.sspNegOne = refl
sspRoundtrip SSP.sspZero = refl
sspRoundtrip SSP.sspPosOne = refl

toTits : Tits.MatrixSector3 → T.Torus3x3 → Tits.TitsBasisSlot
toTits s (T.torusPoint x y) = Tits.titsBasisSlot s (toSSP x) (toSSP y)

fromTits : Tits.TitsBasisSlot → T.Torus3x3
fromTits (Tits.titsBasisSlot s x y) = T.torusPoint (fromSSP x) (fromSSP y)

torusTitsRoundtrip : ∀ s x → fromTits (toTits s x) ≡ x
torusTitsRoundtrip s (T.torusPoint x y)
  rewrite residueRoundtrip x | residueRoundtrip y = refl

titsTorusRoundtrip : ∀ x → toTits (Tits.sector x) (fromTits x) ≡ x
titsTorusRoundtrip (Tits.titsBasisSlot s x y)
  rewrite sspRoundtrip x | sspRoundtrip y = refl

rowSquare : ∀ s x → toTits s (T.translateFirst x) ≡ Cube.rowCycleSlot (toTits s x)
rowSquare s (T.torusPoint T.residueMinus y) = refl
rowSquare s (T.torusPoint T.residueZero y) = refl
rowSquare s (T.torusPoint T.residuePlus y) = refl

columnSquare : ∀ s x → toTits s (T.translateSecond x) ≡ Cube.columnCycleSlot (toTits s x)
columnSquare s (T.torusPoint x T.residueMinus) = refl
columnSquare s (T.torusPoint x T.residueZero) = refl
columnSquare s (T.torusPoint x T.residuePlus) = refl

-- This is the actual character multiplication square on the ORIGINAL
-- finite torus. Pullback displacement t corresponds to physical
-- translate by -t; the Python pushforward convention uses f(x-t).
phaseSquare : (k t : T.Torus3x3) →
  Square.StageCommutingSquare T.Torus3x3 T.Torus3x3 P.C3Phase P.C3Phase
phaseSquare k t = record
  { toCoarse = λ x → G.originalTorusAdd x t
  ; toFine = O.combinedCharacter k
  ; observeCoarse = O.combinedCharacter k
  ; observeFine = λ p → P.multiplyPhase p (O.combinedCharacter k t)
  ; commute = λ x → F.originalCombinedCharacterAdd k x t
  }

-- Additive scalar zero is not the phase with exponent zero.
unityNotScalarZero : O.phaseE P.phase0 ≡ O.zeroE → ⊥
unityNotScalarZero ()

-- Pointed quotient with the moving centre retained. The source's
-- original pointed-eight record already supplies explicit slot BIDI;
-- these integer equalities pay re-gauging of arbitrary field values.
regauge : ℤ → ℤ → ℤ → ℤ
regauge a b c = (a - c) - (b - c)

regaugeCancelsOldCentre : ∀ a b c → regauge a b c ≡ a - b
regaugeCancelsOldCentre a b c =
  solve 3 (λ a b c → ((a :- c) :- (b :- c)) := (a :- b)) refl a b c

regaugeReopens : ∀ a b c → regauge a b c + b ≡ a
regaugeReopens a b c =
  solve 3 (λ a b c → (((a :- c) :- (b :- c)) :+ b) := a) refl a b c

pointedTranslationSquare :
  (f : T.Torus3x3 → ℤ) (x t : T.Torus3x3) →
  regauge (f (G.originalTorusAdd x t)) (f t) (f G.originalTorusZero) + f t
  ≡ f (G.originalTorusAdd x t)
pointedTranslationSquare f x t =
  regaugeReopens (f (G.originalTorusAdd x t)) (f t) (f G.originalTorusZero)

-- In the actual E8 A2 root-pair basis (a,b) with a·b=-1,
-- S_a S_b maps a -> b, b -> -a-b. Coefficients therefore
-- transform by (u,v) -> (-v,u-v). No complex approximations.
A2 : Set
A2 = ℤ × ℤ
turn : A2 → A2
turn (u , v) = ((+ 0) - v) , (u - v)

turn3 : ∀ x → turn (turn (turn x)) ≡ x
turn3 (u , v) = cong₂ _,_
  (solve 2 (λ u v → (con (+ 0) :- ((con (+ 0) :- v) :- (u :- v))) := u) refl u v)
  (solve 2 (λ u v → ((con (+ 0) :- (u :- v)) :-
     ((con (+ 0) :- v) :- (u :- v))) := v) refl u v)

q : A2 → ℤ
q (u , v) = u * u - u * v + v * v

turnNorm : ∀ x → q (turn x) ≡ q x
turnNorm (u , v) = solve 2 (λ u v →
  ((((con (+ 0) :- v) :* (con (+ 0) :- v)) :-
     ((con (+ 0) :- v) :* (u :- v))) :+ ((u :- v) :* (u :- v)))
  := (((u :* u) :- (u :* v)) :+ (v :* v))) refl u v

act : P.C3Phase → A2 → A2
act P.phase0 x = x
act P.phase1 x = turn x
act P.phase2 x = turn (turn x)

actProduct : ∀ a b x → act a (act b x) ≡ act (P.multiplyPhase a b) x
actProduct P.phase0 b x = refl
actProduct P.phase1 P.phase0 x = refl
actProduct P.phase1 P.phase1 x = refl
actProduct P.phase1 P.phase2 x = turn3 x
actProduct P.phase2 P.phase0 x = refl
actProduct P.phase2 P.phase1 x = turn3 x
actProduct P.phase2 P.phase2 x = cong turn (turn3 x)

-- For each of the four actual nonconstant conjugate frequency pairs,
-- the two torus generators act by its corresponding character. Their
-- composition is proved on arbitrary A2 integer coefficients.
torusAct : T.Torus3x3 → T.Torus3x3 → A2 → A2
torusAct k t = act (O.combinedCharacter k t)

torusActAdd : ∀ k t u x →
  torusAct k t (torusAct k u x) ≡ torusAct k (G.originalTorusAdd t u) x
torusActAdd k t u x =
  trans (actProduct (O.combinedCharacter k t) (O.combinedCharacter k u) x)
        (cong (λ p → act p x) (symChar k t u))
  where
  symChar : ∀ k t u →
    P.multiplyPhase (O.combinedCharacter k t) (O.combinedCharacter k u)
      ≡ O.combinedCharacter k (G.originalTorusAdd t u)
  symChar k t u rewrite F.originalCombinedCharacterAdd k t u = refl


-- The sector cycle on the actual first-Tits basis completes the
-- independent third C3. Each of the sixteen native 24D blocks is
-- the nonconstant row/column part of one full 27-slot carrier.
cycleSector : Tits.MatrixSector3 → Tits.MatrixSector3
cycleSector s = Tits.sectorOfTrit (Cube.cycleSSP (Tits.tritOfSector s))

sectorCycleSlot : Tits.TitsBasisSlot → Tits.TitsBasisSlot
sectorCycleSlot (Tits.titsBasisSlot s x y) =
  Tits.titsBasisSlot (cycleSector s) x y

sectorSquare : ∀ s x → toTits (cycleSector s) x ≡ sectorCycleSlot (toTits s x)
sectorSquare s (T.torusPoint x y) = refl

sectorCube : ∀ x → sectorCycleSlot (sectorCycleSlot (sectorCycleSlot x)) ≡ x
sectorCube (Tits.titsBasisSlot Tits.sector0 x y) = refl
sectorCube (Tits.titsBasisSlot Tits.sector1 x y) = refl
sectorCube (Tits.titsBasisSlot Tits.sector2 x y) = refl

sectorRowCommute : ∀ x →
  sectorCycleSlot (Cube.rowCycleSlot x) ≡ Cube.rowCycleSlot (sectorCycleSlot x)
sectorRowCommute (Tits.titsBasisSlot s x y) = refl

sectorColumnCommute : ∀ x →
  sectorCycleSlot (Cube.columnCycleSlot x) ≡ Cube.columnCycleSlot (sectorCycleSlot x)
sectorColumnCommute (Tits.titsBasisSlot s x y) = refl

-- In the same A2 coordinates, q is the half squared root-space norm.
-- Its polarized bilinear and oriented area consumers are preserved.
pairDot : A2 → A2 → ℤ
pairDot (u , v) (x , y) = (+ 2) * u * x + (+ 2) * v * y - u * y - v * x

pairArea : A2 → A2 → ℤ
pairArea (u , v) (x , y) = u * y - v * x

turnArea : ∀ a b → pairArea (turn a) (turn b) ≡ pairArea a b
turnArea (u , v) (x , y) = solve 4 (λ u v x y →
  (((con (+ 0) :- v) :* (x :- y)) :- ((u :- v) :* (con (+ 0) :- y)))
  := ((u :* y) :- (v :* x))) refl u v x y

turnDot : ∀ a b → pairDot (turn a) (turn b) ≡ pairDot a b
turnDot (u , v) (x , y) = solve 4 (λ u v x y →
  (((((con (+ 2) :* (con (+ 0) :- v)) :* (con (+ 0) :- y)) :+
     ((con (+ 2) :* (u :- v)) :* (x :- y))) :-
     ((con (+ 0) :- v) :* (x :- y))) :- ((u :- v) :* (con (+ 0) :- y)))
  := (((((con (+ 2) :* u) :* x) :+ ((con (+ 2) :* v) :* y)) :- (u :* y)) :- (v :* x)))
  refl u v x y

actDot : ∀ p a b → pairDot (act p a) (act p b) ≡ pairDot a b
actDot P.phase0 a b = refl
actDot P.phase1 a b = turnDot a b
actDot P.phase2 a b = trans (turnDot (turn a) (turn b)) (turnDot a b)

actArea : ∀ p a b → pairArea (act p a) (act p b) ≡ pairArea a b
actArea P.phase0 a b = refl
actArea P.phase1 a b = turnArea a b
actArea P.phase2 a b = trans (turnArea (turn a) (turn b)) (turnArea a b)

torusDotConsumer : ∀ k t a b →
  pairDot (torusAct k t a) (torusAct k t b) ≡ pairDot a b
torusDotConsumer k t = actDot (O.combinedCharacter k t)

torusAreaConsumer : ∀ k t a b →
  pairArea (torusAct k t a) (torusAct k t b) ≡ pairArea a b
torusAreaConsumer k t = actArea (O.combinedCharacter k t)


-- In the existing A2 root-pair chart, conjugation fixes a and
-- sends b to -a-b, hence (u,v) -> (u-v,-v). Four orthogonal
-- planes realize the actual runtime reflection -I times four
-- root reflections; exact 240-root enumeration is a separate receipt.
conjugateA2 : A2 → A2
conjugateA2 (u , v) = (u - v) , ((+ 0) - v)

conjugateA2Twice : ∀ a → conjugateA2 (conjugateA2 a) ≡ a
conjugateA2Twice (u , v) = cong₂ _,_
  (solve 2 (λ u v → ((u :- v) :- (con (+ 0) :- v)) := u) refl u v)
  (solve 1 (λ v → (con (+ 0) :- (con (+ 0) :- v)) := v) refl v)

conjugateA2Norm : ∀ a → q (conjugateA2 a) ≡ q a
conjugateA2Norm (u , v) = solve 2 (λ u v →
  ((((u :- v) :* (u :- v)) :- ((u :- v) :* (con (+ 0) :- v)))
    :+ ((con (+ 0) :- v) :* (con (+ 0) :- v)))
  := (((u :* u) :- (u :* v)) :+ (v :* v))) refl u v

conjugateA2Dot : ∀ a b → pairDot (conjugateA2 a) (conjugateA2 b) ≡ pairDot a b
conjugateA2Dot (u , v) (x , y) = solve 4 (λ u v x y →
  (((((con (+ 2) :* (u :- v)) :* (x :- y)) :+
     ((con (+ 2) :* (con (+ 0) :- v)) :* (con (+ 0) :- y))) :-
     ((u :- v) :* (con (+ 0) :- y))) :- ((con (+ 0) :- v) :* (x :- y)))
  := (((((con (+ 2) :* u) :* x) :+ ((con (+ 2) :* v) :* y)) :- (u :* y)) :- (v :* x)))
  refl u v x y

-- Concrete signed opposite-root witness for the actual relative-dot
-- component. With zero activation the current dot and radial norm
-- are equal; with fixed root activation the dots are +2 and -2.
-- The normalized real source consumer has the same separating sign.
-- Identity history is explicitly declared for this two-read witness,
-- NOT asserted for fitted recurrent Torch transitions.
orientedRoot : Bool → A2
orientedRoot true = (+ 1) , (+ 0)
orientedRoot false = ((+ 0) - (+ 1)) , (+ 0)

probeRoot : Bool → A2
probeRoot false = (+ 0) , (+ 0)
probeRoot true = orientedRoot true

rootRead : Bool → Bool → ℤ
rootRead u h = pairDot (probeRoot u) (orientedRoot h)

frozenRootStep : Bool → Bool → Bool
frozenRootStep _ h = h

sameInitialRootDot : rootRead false true ≡ rootRead false false
sameInitialRootDot = refl

sameOppositeRootNorm : q (orientedRoot true) ≡ q (orientedRoot false)
sameOppositeRootNorm = refl

rootFixedInputSeparates : rootRead true true ≡ rootRead true false → ⊥
rootFixedInputSeparates ()

rootFutureSeparates :
  Future.trace frozenRootStep rootRead (false ∷ true ∷ []) true ≡
  Future.trace frozenRootStep rootRead (false ∷ true ∷ []) false → ⊥
rootFutureSeparates ()

rootCurrentDotCannotLicenseFuture :
  ((x y : Bool) → rootRead false x ≡ rootRead false y →
    Future.TraceEquivalent frozenRootStep rootRead x y) → ⊥
rootCurrentDotCannotLicenseFuture =
  Future.futureSeparationRefutesCodec frozenRootStep rootRead (rootRead false)
    true false sameInitialRootDot (false ∷ true ∷ []) rootFutureSeparates
