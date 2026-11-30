module DASHI.Cognition.PNF.X369CompletedTorusZeroZetaWeldExact where

-- Original Leech-LILA: Anatolii Kornienko. Classical finite Fourier
-- analysis (Terras), E8 Weyl/A2 roots; DASHI source crosswalk.
-- Concrete first-Tits, original torus and cyclotomic owners reused.
-- Source-written; exact real radical/root-matrix realization separately
-- executed, no Agda kernel receipt or learned network symmetry implied.
open import Agda.Builtin.Equality using (_≡_; refl)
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
