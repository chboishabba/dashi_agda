module DASHI.Reasoning.ZetaRetainedPacketExact where

-- DASHI extension 2026-12-13. Original phaseTraceSquare, C3Phase,
-- tagged zero/unit, cyclotomic algebra and retained-packet witnesses.
-- Washington DOI 10.1007/978-1-4612-1934-7; Terras DOI
-- 10.1017/CBO9780511626265; Serre DOI 10.1007/978-1-4684-9458-7.
-- No analytic zeta, physical, or Monster same-object promotion.
open import DASHI.Core.Prelude using
  (Bool; true; false; ⊤; tt; ⊥; Σ; _×_; _,_; []; _∷_; _≡_; refl; sym; cong)
open import Data.Rational.Base using (ℚ; 1ℚ; _+_; _-_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)
import DASHI.Algebra.TriadicDepthOneCharacters as P
import DASHI.Moonshine.C3FourierConjugationExact as F
import DASHI.Moonshine.C3CyclotomicAmplitudeAlgebraExact as C
import DASHI.Moonshine.Monster3BCyclotomicLinearAlgebraExact as L
import DASHI.Moonshine.Monster3BZeroZetaSquaredC3SeparationExact as M
import DASHI.Cognition.PNF.X369TernarySupportOrientationConsumerExact as S
import DASHI.Analysis.ZetaIrrationalFibreCommutingSquareBidiExact as Z
import DASHI.Reasoning.CoherentUniversalInhabitationExact as U
import DASHI.Reasoning.CoherentRetainedPacketExact as R
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Core.ObserverFactorizedRefinementExact as Factor
import DASHI.Core.QueryFactorisationSufficiency as Query

pairSum : L.add C.zeta C.zetaSquared ≡ C.embedRational (- 1ℚ)
pairSum = refl

pairProduct : C.multiply C.zeta C.zetaSquared ≡ C.one
pairProduct = C.zetaTimesConjugateZetaIsOne

cycleSum : L.add C.one (L.add C.zeta C.zetaSquared) ≡ C.zero
cycleSum = L.zetaSumZero

cycleProduct : C.multiply (C.multiply C.one C.zeta) C.zetaSquared ≡ C.one
cycleProduct = refl

zeroNotUnit : M.nonzeroPhase P.phase0 ≡ M.scalarZero → ⊥
zeroNotUnit = M.exponentZeroCannotBeScalarZero

sourceTraceAgreement = Z.squareConsumerAgreement S.phaseTraceSquare (λ x → x)

data Action : Set where
  reflect advance : Action

step : Action → P.C3Phase → P.C3Phase
step reflect = F.inversePhase
step advance = P.multiplyPhase P.phase1

cycleThree : (x : P.C3Phase) → step advance (step advance (step advance x)) ≡ x
cycleThree P.phase0 = refl
cycleThree P.phase1 = refl
cycleThree P.phase2 = refl

advanceNoFixed : (x : P.C3Phase) → step advance x ≡ x → ⊥
advanceNoFixed P.phase0 ()
advanceNoFixed P.phase1 ()
advanceNoFixed P.phase2 ()

phaseDiagram : U.ContextDiagram ⊤ (λ _ _ → Action) (λ _ → P.C3Phase)
phaseDiagram = record { transport = λ {c} {d} → step }

module Packet = R.PacketTheory phaseDiagram

fullPhasePacket : Packet.CoherentPacket
fullPhasePacket = record
  { Member = λ _ _ → ⊤
  ; inhabited = λ _ → P.phase0 , tt
  ; forward = λ a x p → tt
  ; backward = λ a y p → inverse a y
  }
  where
    inverse : (a : Action) (y : P.C3Phase) →
      Σ P.C3Phase (λ x → ⊤ × (step a x ≡ y))
    inverse reflect y = step reflect y , (tt , F.inversePhaseInvolutive y)
    inverse advance y = step advance (step advance y) , (tt , cycleThree y)

noAtomicPhaseSection : U.UniversalExists phaseDiagram → ⊥
noAtomicPhaseSection s = advanceNoFixed (U.choose s tt)
  (U.coherent s {c = tt} {d = tt} advance)

noPhaseSelector : Packet.CoherentSelector fullPhasePacket → ⊥
noPhaseSelector s = noAtomicPhaseSection (Packet.selectorSection fullPhasePacket s)

Opposed : P.C3Phase → Set
Opposed P.phase0 = ⊥
Opposed P.phase1 = ⊤
Opposed P.phase2 = ⊤

opposedReflect : (x : P.C3Phase) → Opposed x → Opposed (step reflect x)
opposedReflect P.phase0 ()
opposedReflect P.phase1 p = tt
opposedReflect P.phase2 p = tt

pairFailsAdvance : Opposed (step advance P.phase2) → ⊥
pairFailsAdvance p = p

-- Rational identities hold for signed weights as well; admission of
-- nonnegative integer multiplicities remains separate.
record PhaseMass : Set where
  constructor phaseMass
  field
    mOne mZeta mSquared mScalarZero : ℚ
open PhaseMass public

dc : PhaseMass → ℚ
dc m = mOne m + mZeta m + mSquared m

moment : PhaseMass → C.Cyclotomic3
moment m = C.cyclotomic3 (mOne m - mSquared m) (mZeta m - mSquared m)

recoverOne : (m : PhaseMass) →
  dc m + C.rationalCoeff (moment m) + C.rationalCoeff (moment m) -
    C.zetaCoeff (moment m) ≡ (mOne m + mOne m) + mOne m
recoverOne (phaseMass x y z w) = solve (x ∷ y ∷ z ∷ [])

recoverZeta : (m : PhaseMass) →
  dc m - C.rationalCoeff (moment m) + C.zetaCoeff (moment m) +
    C.zetaCoeff (moment m) ≡ (mZeta m + mZeta m) + mZeta m
recoverZeta (phaseMass x y z w) = solve (x ∷ y ∷ z ∷ [])

recoverSquared : (m : PhaseMass) →
  dc m - C.rationalCoeff (moment m) - C.zetaCoeff (moment m) ≡
    (mSquared m + mSquared m) + mSquared m
recoverSquared (phaseMass x y z w) = solve (x ∷ y ∷ z ∷ [])

packetTraceSquare : Z.StageCommutingSquare PhaseMass (ℚ × ℚ)
  (ℚ × C.Cyclotomic3) (ℚ × ℚ)
packetTraceSquare = record
  { toCoarse = λ m → dc m , C.trace (moment m)
  ; toFine = λ m → dc m , C.conjugate (moment m)
  ; observeCoarse = λ x → x
  ; observeFine = λ { (n , a) → n , C.trace a }
  ; commute = λ m → cong (λ t → dc m , t)
      (sym (C.traceConjugationInvariant (moment m)))
  }

-- Independent face relation, on the actual source C3Phase constructors.
face : P.C3Phase → P.C3Phase → P.C3Phase → P.C3Phase
face a b c = P.multiplyPhase (P.multiplyPhase a b) c

third : P.C3Phase → P.C3Phase → P.C3Phase → P.C3Phase
third r a b = P.multiplyPhase (P.conjugatePhase (P.multiplyPhase a b)) r

faceComplete : (r a b : P.C3Phase) → face a b (third r a b) ≡ r
faceComplete P.phase0 P.phase0 P.phase0 = refl
faceComplete P.phase0 P.phase0 P.phase1 = refl
faceComplete P.phase0 P.phase0 P.phase2 = refl
faceComplete P.phase0 P.phase1 P.phase0 = refl
faceComplete P.phase0 P.phase1 P.phase1 = refl
faceComplete P.phase0 P.phase1 P.phase2 = refl
faceComplete P.phase0 P.phase2 P.phase0 = refl
faceComplete P.phase0 P.phase2 P.phase1 = refl
faceComplete P.phase0 P.phase2 P.phase2 = refl
faceComplete P.phase1 P.phase0 P.phase0 = refl
faceComplete P.phase1 P.phase0 P.phase1 = refl
faceComplete P.phase1 P.phase0 P.phase2 = refl
faceComplete P.phase1 P.phase1 P.phase0 = refl
faceComplete P.phase1 P.phase1 P.phase1 = refl
faceComplete P.phase1 P.phase1 P.phase2 = refl
faceComplete P.phase1 P.phase2 P.phase0 = refl
faceComplete P.phase1 P.phase2 P.phase1 = refl
faceComplete P.phase1 P.phase2 P.phase2 = refl
faceComplete P.phase2 P.phase0 P.phase0 = refl
faceComplete P.phase2 P.phase0 P.phase1 = refl
faceComplete P.phase2 P.phase0 P.phase2 = refl
faceComplete P.phase2 P.phase1 P.phase0 = refl
faceComplete P.phase2 P.phase1 P.phase1 = refl
faceComplete P.phase2 P.phase1 P.phase2 = refl
faceComplete P.phase2 P.phase2 P.phase0 = refl
faceComplete P.phase2 P.phase2 P.phase1 = refl
faceComplete P.phase2 P.phase2 P.phase2 = refl

faceCompleteMiddle : (r a c : P.C3Phase) → face a (third r a c) c ≡ r
faceCompleteMiddle P.phase0 P.phase0 P.phase0 = refl
faceCompleteMiddle P.phase0 P.phase0 P.phase1 = refl
faceCompleteMiddle P.phase0 P.phase0 P.phase2 = refl
faceCompleteMiddle P.phase0 P.phase1 P.phase0 = refl
faceCompleteMiddle P.phase0 P.phase1 P.phase1 = refl
faceCompleteMiddle P.phase0 P.phase1 P.phase2 = refl
faceCompleteMiddle P.phase0 P.phase2 P.phase0 = refl
faceCompleteMiddle P.phase0 P.phase2 P.phase1 = refl
faceCompleteMiddle P.phase0 P.phase2 P.phase2 = refl
faceCompleteMiddle P.phase1 P.phase0 P.phase0 = refl
faceCompleteMiddle P.phase1 P.phase0 P.phase1 = refl
faceCompleteMiddle P.phase1 P.phase0 P.phase2 = refl
faceCompleteMiddle P.phase1 P.phase1 P.phase0 = refl
faceCompleteMiddle P.phase1 P.phase1 P.phase1 = refl
faceCompleteMiddle P.phase1 P.phase1 P.phase2 = refl
faceCompleteMiddle P.phase1 P.phase2 P.phase0 = refl
faceCompleteMiddle P.phase1 P.phase2 P.phase1 = refl
faceCompleteMiddle P.phase1 P.phase2 P.phase2 = refl
faceCompleteMiddle P.phase2 P.phase0 P.phase0 = refl
faceCompleteMiddle P.phase2 P.phase0 P.phase1 = refl
faceCompleteMiddle P.phase2 P.phase0 P.phase2 = refl
faceCompleteMiddle P.phase2 P.phase1 P.phase0 = refl
faceCompleteMiddle P.phase2 P.phase1 P.phase1 = refl
faceCompleteMiddle P.phase2 P.phase1 P.phase2 = refl
faceCompleteMiddle P.phase2 P.phase2 P.phase0 = refl
faceCompleteMiddle P.phase2 P.phase2 P.phase1 = refl
faceCompleteMiddle P.phase2 P.phase2 P.phase2 = refl

faceCompleteFirst : (r b c : P.C3Phase) → face (third r b c) b c ≡ r
faceCompleteFirst P.phase0 P.phase0 P.phase0 = refl
faceCompleteFirst P.phase0 P.phase0 P.phase1 = refl
faceCompleteFirst P.phase0 P.phase0 P.phase2 = refl
faceCompleteFirst P.phase0 P.phase1 P.phase0 = refl
faceCompleteFirst P.phase0 P.phase1 P.phase1 = refl
faceCompleteFirst P.phase0 P.phase1 P.phase2 = refl
faceCompleteFirst P.phase0 P.phase2 P.phase0 = refl
faceCompleteFirst P.phase0 P.phase2 P.phase1 = refl
faceCompleteFirst P.phase0 P.phase2 P.phase2 = refl
faceCompleteFirst P.phase1 P.phase0 P.phase0 = refl
faceCompleteFirst P.phase1 P.phase0 P.phase1 = refl
faceCompleteFirst P.phase1 P.phase0 P.phase2 = refl
faceCompleteFirst P.phase1 P.phase1 P.phase0 = refl
faceCompleteFirst P.phase1 P.phase1 P.phase1 = refl
faceCompleteFirst P.phase1 P.phase1 P.phase2 = refl
faceCompleteFirst P.phase1 P.phase2 P.phase0 = refl
faceCompleteFirst P.phase1 P.phase2 P.phase1 = refl
faceCompleteFirst P.phase1 P.phase2 P.phase2 = refl
faceCompleteFirst P.phase2 P.phase0 P.phase0 = refl
faceCompleteFirst P.phase2 P.phase0 P.phase1 = refl
faceCompleteFirst P.phase2 P.phase0 P.phase2 = refl
faceCompleteFirst P.phase2 P.phase1 P.phase0 = refl
faceCompleteFirst P.phase2 P.phase1 P.phase1 = refl
faceCompleteFirst P.phase2 P.phase1 P.phase2 = refl
faceCompleteFirst P.phase2 P.phase2 P.phase0 = refl
faceCompleteFirst P.phase2 P.phase2 P.phase1 = refl
faceCompleteFirst P.phase2 P.phase2 P.phase2 = refl

differentFaceSectors : face P.phase0 P.phase0 P.phase0 ≡ P.phase1 → ⊥
differentFaceSectors ()

------------------------------------------------------------------------
-- Consumer minimum on the actual phase action: the unit flag is
-- sufficient for its present question, but not its transported question.
-- Two queries suffice and force separation of all three phases.
-- This is the exponent-zero unit flag, NOT the SSP scalar-zero label.
------------------------------------------------------------------------
unitFlag : P.C3Phase → Bool
unitFlag P.phase0 = true
unitFlag P.phase1 = false
unitFlag P.phase2 = false

nextUnitFlag : P.C3Phase → Bool
nextUnitFlag x = unitFlag (step advance x)

unitNotFutureSufficient : Descent.ConsumerSufficient unitFlag nextUnitFlag → ⊥
unitNotFutureSufficient safe = impossible (safe P.phase1 P.phase2 refl)
  where
    impossible : false ≡ true → ⊥
    impossible ()

unitProfile : P.C3Phase → Bool × Bool
unitProfile x = unitFlag x , nextUnitFlag x

profileReflects : (x y : P.C3Phase) → unitProfile x ≡ unitProfile y → x ≡ y
profileReflects P.phase0 P.phase0 e = refl
profileReflects P.phase0 P.phase1 ()
profileReflects P.phase0 P.phase2 ()
profileReflects P.phase1 P.phase0 ()
profileReflects P.phase1 P.phase1 e = refl
profileReflects P.phase1 P.phase2 ()
profileReflects P.phase2 P.phase0 ()
profileReflects P.phase2 P.phase1 ()
profileReflects P.phase2 P.phase2 e = refl

data UnitQuestion : Set where current next : UnitQuestion

unitQuestions : Query.InquiryQuestionFamily P.C3Phase UnitQuestion
unitQuestions = Query.inquiryQuestionFamily (λ _ → Bool)
  (λ { current → unitFlag ; next → nextUnitFlag })

profileSufficient : Query.StaticSufficient unitQuestions unitProfile
profileSufficient = Query.staticSufficient λ
  { current → Query.factorsThrough (λ { (x , y) → x }) (λ _ → refl)
  ; next → Query.factorsThrough (λ { (x , y) → y }) (λ _ → refl) }

-- Every observer sufficient for the two actual questions must retain
-- all three distinctions. No function extensionality or quotient axiom.
twoQuestionsForceSeparation : ∀ {Code : Set} (observe : P.C3Phase → Code) →
  Query.StaticSufficient unitQuestions observe →
  (x y : P.C3Phase) → observe x ≡ observe y → x ≡ y
twoQuestionsForceSeparation observe sufficient x y same =
  profileReflects x y (pairEqual (equal current) (equal next))
  where
    equal : (q : UnitQuestion) →
      Query.ask unitQuestions q x ≡ Query.ask unitQuestions q y
    equal q = trans (Query.factorisation (Query.factorFor sufficient q) x)
      (trans (cong (Query.quotientAnswer (Query.factorFor sufficient q)) same)
        (sym (Query.factorisation (Query.factorFor sufficient q) y)))
    pairEqual : ∀ {a b c d : Bool} → a ≡ c → b ≡ d → (a , b) ≡ (c , d)
    pairEqual refl refl = refl
