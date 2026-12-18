module DASHI.Cognition.Teleodynamics.E8RamifiedWaveRefinementExact where

-- JMD/DASHI, ChatGPT-assisted. Classical E8, finite Fourier and profinite
-- mathematics retain separate attribution. Original lattice matrices and
-- Q.e8Order3Quotient/Section are the source, not a new E8 proxy.
-- Exact finite table construction; normalized conditional expectation and
-- full L2 completion remain separate from this integer-pair section seam.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (cong; trans)
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
import Data.Integer as Int
open import Relation.Nullary using (yes; no)
import DASHI.Cognition.Teleodynamics.ExceptionalE8Order3SameObjectSymplecticExact as Q
import DASHI.Cognition.Teleodynamics.ExceptionalE6E8PluckerDualityExact as P
import DASHI.Physics.ShiftDiscreteWaveStep as SDWS
import DASHI.Physics.WaveAlgorithmLift as Wave
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Analysis.ZetaIrrationalFibreCommutingSquareBidiExact as Square

Word : Nat → Set
Word n = Vec Trit n

fromFine : Word 8 → Q.E8SimpleRootMod3
fromFine (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []) =
  Q.e8m3 a b c d e f g h

toFine : Q.E8SimpleRootMod3 → Word 8
toFine (Q.e8m3 a b c d e f g h) =
  a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []

fromCoarse : Word 4 → P.Symplectic4
fromCoarse (a ∷ b ∷ c ∷ d ∷ []) = P.s4 a b c d

toCoarse : P.Symplectic4 → Word 4
toCoarse (P.s4 a b c d) = a ∷ b ∷ c ∷ d ∷ []

project : Word 8 → Word 4
project x = toCoarse (Q.e8Order3Quotient (fromFine x))

section : Word 4 → Word 8
section y = toFine (Q.e8Order3Section (fromCoarse y))

-- A finite decision compiler with a proof of soundness, not an unchecked
-- boolean receipt. Closed checks reduce on the ORIGINAL trit operations.
infixr 5 _&&_
_&&_ : Bool → Bool → Bool
true && b = b
false && b = false

andLeft : ∀ {a b} → a && b ≡ true → a ≡ true
andLeft {true} p = refl
andLeft {false} ()

andRight : ∀ {a b} → a && b ≡ true → b ≡ true
andRight {true} p = p
andRight {false} ()

allTrit : (Trit → Bool) → Bool
allTrit f = f neg && f zer && f pos

allTritSound : (f : Trit → Bool) → allTrit f ≡ true →
  (t : Trit) → f t ≡ true
allTritSound f p neg = andLeft {f neg} {f zer && f pos} p
allTritSound f p zer = andLeft {f zer} {f pos}
  (andRight {f neg} {f zer && f pos} p)
allTritSound f p pos = andRight {f zer} {f pos}
  (andRight {f neg} {f zer && f pos} p)

allWords : ∀ {n} → (Word n → Bool) → Bool
allWords {zero} f = f []
allWords {suc n} f = allTrit (λ t → allWords (λ ts → f (t ∷ ts)))

allWordsSound : ∀ {n} (f : Word n → Bool) →
  allWords f ≡ true → (x : Word n) → f x ≡ true
allWordsSound {zero} f p [] = p
allWordsSound {suc n} f p (t ∷ ts) =
  allWordsSound (λ ys → f (t ∷ ys))
    (allTritSound (λ u → allWords (λ ys → f (u ∷ ys))) p t) ts

eqTrit : Trit → Trit → Bool
eqTrit neg neg = true
eqTrit zer zer = true
eqTrit pos pos = true
eqTrit _ _ = false

eqTritSound : (a b : Trit) → eqTrit a b ≡ true → a ≡ b
eqTritSound neg neg p = refl
eqTritSound neg zer ()
eqTritSound neg pos ()
eqTritSound zer neg ()
eqTritSound zer zer p = refl
eqTritSound zer pos ()
eqTritSound pos neg ()
eqTritSound pos zer ()
eqTritSound pos pos p = refl

eqWord : ∀ {n} → Word n → Word n → Bool
eqWord [] [] = true
eqWord (a ∷ as) (b ∷ bs) = eqTrit a b && eqWord as bs

eqWordSound : ∀ {n} (a b : Word n) → eqWord a b ≡ true → a ≡ b
eqWordSound [] [] p = refl
eqWordSound (a ∷ as) (b ∷ bs) p
  rewrite eqTritSound a b (andLeft {eqTrit a b} {eqWord as bs} p)
        | eqWordSound as bs (andRight {eqTrit a b} {eqWord as bs} p) = refl

sectionCheck : allWords (λ y → eqWord (project (section y)) y) ≡ true
sectionCheck = refl

sectionExact : (y : Word 4) → project (section y) ≡ y
sectionExact y = eqWordSound (project (section y)) y
  (allWordsSound (λ z → eqWord (project (section z)) z) sectionCheck y)

-- The following rows are generated from the original integer Coxeter
-- matrices w=c^10, g=c^6, F=1+g+g^-1, and -I, reduced mod 3.
-- Coarse matrices are U A R mod 3; phase3 is the identity there.
data Actor : Set where
  phase3 phase5 inflate flip : Actor

fineAction : Actor → Word 8 → Word 8
fineAction phase3 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ []) = ((Q.neg3 x0) Q.⊕ (Q.neg3 x1) Q.⊕ (x5) Q.⊕ (x7)) ∷ ((Q.neg3 x0) Q.⊕ (x1) Q.⊕ (Q.neg3 x2) Q.⊕ (x3) Q.⊕ (x5) Q.⊕ (x6) Q.⊕ (Q.neg3 x7)) ∷ ((x0) Q.⊕ (x1) Q.⊕ (x2) Q.⊕ (x3) Q.⊕ (x4) Q.⊕ (x5) Q.⊕ (x6)) ∷ ((Q.neg3 x0) Q.⊕ (x1) Q.⊕ (Q.neg3 x2) Q.⊕ (x4) Q.⊕ (x5) Q.⊕ (x6) Q.⊕ (Q.neg3 x7)) ∷ ((Q.neg3 x0) Q.⊕ (Q.neg3 x1) Q.⊕ (Q.neg3 x2) Q.⊕ (x5) Q.⊕ (x6) Q.⊕ (Q.neg3 x7)) ∷ ((Q.neg3 x0) Q.⊕ (Q.neg3 x1) Q.⊕ (x6) Q.⊕ (x7)) ∷ ((Q.neg3 x1) Q.⊕ (x7)) ∷ ((Q.neg3 x0) Q.⊕ (Q.neg3 x1) Q.⊕ (Q.neg3 x2) Q.⊕ (x3) Q.⊕ (x5) Q.⊕ (x7)) ∷ []
fineAction phase5 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ []) = ((Q.neg3 x0) Q.⊕ (Q.neg3 x2) Q.⊕ (x3) Q.⊕ (x6) Q.⊕ (x7)) ∷ ((x0) Q.⊕ (Q.neg3 x1) Q.⊕ (Q.neg3 x2) Q.⊕ (x3) Q.⊕ (x4) Q.⊕ (x6) Q.⊕ (Q.neg3 x7)) ∷ ((x0) Q.⊕ (x1) Q.⊕ (x2) Q.⊕ (Q.neg3 x3) Q.⊕ (x4) Q.⊕ (x5) Q.⊕ (x6)) ∷ ((x0) Q.⊕ (Q.neg3 x1) Q.⊕ (x2) Q.⊕ (x3) Q.⊕ (x4) Q.⊕ (x5) Q.⊕ (x6)) ∷ ((x0) Q.⊕ (Q.neg3 x1) Q.⊕ (Q.neg3 x2) Q.⊕ (x3) Q.⊕ (x5) Q.⊕ (x6) Q.⊕ (Q.neg3 x7)) ∷ ((Q.neg3 x0) Q.⊕ (Q.neg3 x1) Q.⊕ (Q.neg3 x2) Q.⊕ (x3) Q.⊕ (x6) Q.⊕ (Q.neg3 x7)) ∷ ((Q.neg3 x0) Q.⊕ (Q.neg3 x2) Q.⊕ (x3) Q.⊕ (x7)) ∷ ((Q.neg3 x0) Q.⊕ (Q.neg3 x1) Q.⊕ (Q.neg3 x2) Q.⊕ (x3) Q.⊕ (x4) Q.⊕ (x6) Q.⊕ (x7)) ∷ []
fineAction inflate (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ []) = ((x0) Q.⊕ (x3) Q.⊕ (Q.neg3 x4)) ∷ ((x1) Q.⊕ (x3) Q.⊕ (Q.neg3 x5)) ∷ ((x2) Q.⊕ (x3) Q.⊕ (Q.neg3 x6)) ∷ ((x3) Q.⊕ (x7)) ∷ ((Q.neg3 x0) Q.⊕ (x3) Q.⊕ (x7)) ∷ ((Q.neg3 x1) Q.⊕ (x3) Q.⊕ (x7)) ∷ ((Q.neg3 x2) Q.⊕ (x3) Q.⊕ (x7)) ∷ ((x3)) ∷ []
fineAction flip (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ []) = ((Q.neg3 x0)) ∷ ((Q.neg3 x1)) ∷ ((Q.neg3 x2)) ∷ ((Q.neg3 x3)) ∷ ((Q.neg3 x4)) ∷ ((Q.neg3 x5)) ∷ ((Q.neg3 x6)) ∷ ((Q.neg3 x7)) ∷ []

coarseAction : Actor → Word 4 → Word 4
coarseAction phase3 x = x
coarseAction phase5 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ []) = ((Q.neg3 x0) Q.⊕ (Q.neg3 x1) Q.⊕ (x3)) ∷ ((x0) Q.⊕ (x1) Q.⊕ (Q.neg3 x2)) ∷ ((Q.neg3 x0) Q.⊕ (Q.neg3 x1)) ∷ ((x0) Q.⊕ (x2) Q.⊕ (Q.neg3 x3)) ∷ []
coarseAction inflate (x0 ∷ x1 ∷ x2 ∷ x3 ∷ []) = ((x0) Q.⊕ (Q.neg3 x3)) ∷ ((x1) Q.⊕ (x2) Q.⊕ (Q.neg3 x3)) ∷ ((Q.neg3 x0) Q.⊕ (x1)) ∷ ((Q.neg3 x0)) ∷ []
coarseAction flip (x0 ∷ x1 ∷ x2 ∷ x3 ∷ []) = ((Q.neg3 x0)) ∷ ((Q.neg3 x1)) ∷ ((Q.neg3 x2)) ∷ ((Q.neg3 x3)) ∷ []

actorPredicate : Actor → Word 8 → Bool
actorPredicate a x = eqWord (project (fineAction a x)) (coarseAction a (project x))

actorCheck : (a : Actor) → allWords (actorPredicate a) ≡ true
actorCheck phase3 = refl
actorCheck phase5 = refl
actorCheck inflate = refl
actorCheck flip = refl

actorSquare : (a : Actor) (x : Word 8) →
  project (fineAction a x) ≡ coarseAction a (project x)
actorSquare a x = eqWordSound _ _
  (allWordsSound (actorPredicate a) (actorCheck a) x)

stageSquare : Actor → Square.StageCommutingSquare (Word 8) (Word 8) (Word 4) (Word 4)
stageSquare a = record
  { toCoarse = fineAction a
  ; toFine = project
  ; observeCoarse = project
  ; observeFine = coarseAction a
  ; commute = actorSquare a
  }

fineOrder3Check : allWords (λ x →
  eqWord (fineAction phase3 (fineAction phase3 (fineAction phase3 x))) x) ≡ true
fineOrder3Check = refl

fineOrder3 : (x : Word 8) →
  fineAction phase3 (fineAction phase3 (fineAction phase3 x)) ≡ x
fineOrder3 x = eqWordSound _ _
  (allWordsSound (λ z →
    eqWord (fineAction phase3 (fineAction phase3 (fineAction phase3 z))) z)
    fineOrder3Check x)

-- A literal consumer collision: first simple root and its phase translate
-- have the same coarse state, but different fine phase outcomes.
firstRoot : Word 8
firstRoot = pos ∷ zer ∷ zer ∷ zer ∷ zer ∷ zer ∷ zer ∷ zer ∷ []

phaseCollision : Descent.ConsumerNonDescentWitness project (fineAction phase3)
phaseCollision = Descent.consumerNonDescentWitness
  (fineAction phase3 firstRoot) firstRoot (actorSquare phase3 firstRoot) (λ ())

phaseDoesNotFactor : Descent.FactorsThrough project (fineAction phase3) → ⊥
phaseDoesNotFactor = Descent.nonDescentWitnessBlocksFactorization phaseCollision

------------------------------------------------------------------------
-- Finite fields as actual tabulated data, not functions needing funext.
-- Reuse the original integer-pair DiscreteWave amplitudes.
data Table : Nat → Set where
  leaf : SDWS.DiscreteWave → Table zero
  node : ∀ {n} → Table n → Table n → Table n → Table (suc n)

tabulate : ∀ {n} → (Word n → SDWS.DiscreteWave) → Table n
tabulate {zero} f = leaf (f [])
tabulate {suc n} f =
  node (tabulate (λ x → f (neg ∷ x)))
       (tabulate (λ x → f (zer ∷ x)))
       (tabulate (λ x → f (pos ∷ x)))

eval : ∀ {n} → Table n → Word n → SDWS.DiscreteWave
eval (leaf v) [] = v
eval (node a b c) (neg ∷ xs) = eval a xs
eval (node a b c) (zer ∷ xs) = eval b xs
eval (node a b c) (pos ∷ xs) = eval c xs

evalTabulate : ∀ {n} (f : Word n → SDWS.DiscreteWave) (x : Word n) →
  eval (tabulate f) x ≡ f x
evalTabulate f [] = refl
evalTabulate f (neg ∷ xs) = evalTabulate (λ x → f (neg ∷ x)) xs
evalTabulate f (zer ∷ xs) = evalTabulate (λ x → f (zer ∷ x)) xs
evalTabulate f (pos ∷ xs) = evalTabulate (λ x → f (pos ∷ x)) xs

tableExt : ∀ {n} (a b : Table n) →
  ((x : Word n) → eval a x ≡ eval b x) → a ≡ b
tableExt (leaf a) (leaf b) p = cong leaf (p [])
tableExt (node a b c) (node d e f) p
  rewrite tableExt a d (λ x → p (neg ∷ x))
        | tableExt b e (λ x → p (zer ∷ x))
        | tableExt c f (λ x → p (pos ∷ x)) = refl

lift : Table 4 → Table 8
lift f = tabulate (λ x → eval f (project x))

sample : Table 8 → Table 4
sample f = tabulate (λ y → eval f (section y))

sampleAfterLift : (f : Table 4) → sample (lift f) ≡ f
sampleAfterLift f = tableExt (sample (lift f)) f proof
  where
  proof : (y : Word 4) → eval (sample (lift f)) y ≡ eval f y
  proof y = trans (evalTabulate (λ z → eval (lift f) (section z)) y)
    (trans (evalTabulate (λ x → eval f (project x)) (section y))
           (cong (eval f) (sectionExact y)))

pull : ∀ {n} → (Word n → Word n) → Table n → Table n
pull a f = tabulate (λ x → eval f (a x))

actorLift : (a : Actor) (f : Table 4) →
  pull (fineAction a) (lift f) ≡ lift (pull (coarseAction a) f)
actorLift a f = tableExt _ _ proof
  where
  proof : (x : Word 8) →
    eval (pull (fineAction a) (lift f)) x ≡ eval (lift (pull (coarseAction a) f)) x
  proof x
    rewrite evalTabulate (λ z → eval (lift f) (fineAction a z)) x
          | evalTabulate (λ z → eval f (project z)) (fineAction a x)
          | actorSquare a x
          | evalTabulate (λ z → eval (pull (coarseAction a) f) (project z)) x
          | evalTabulate (λ z → eval f (coarseAction a z)) (project x) = refl

intEq : Int.ℤ → Int.ℤ → Bool
intEq x y with x Int.≟ y
... | yes _ = true
... | no _ = false

waveEq : SDWS.DiscreteWave → SDWS.DiscreteWave → Bool
waveEq (SDWS.mkDiscreteWave a b) (SDWS.mkDiscreteWave c d) =
  intEq a c && intEq b d

surface : (n : Nat) → (Actor → Word n → Word n) → Wave.WaveInferenceSurface
surface n action = record
  { Hypothesis = Actor
  ; Wave = Table n
  ; Observable = Table n
  ; zeroAmplitude = tabulate (λ _ → Wave.zeroWave)
  ; superpose = λ f g → tabulate (λ x → SDWS.waveAdd (eval f x) (eval g x))
  ; phaseAction = λ a → pull (action a)
  ; evolve = pull (action phase3)
  ; observe = λ f → f
  ; coherent = λ f → allWords (λ x → waveEq (eval f x) (eval f (action phase3 x)))
  ; admissible = λ _ → true
  }

-- Actual original WaveRefinementTower inhabited on finite tables.
-- Section sampling is not the Haar conditional expectation on arbitrary fine fields.
waveTower : Wave.WaveRefinementTower (surface 4 coarseAction) (surface 8 fineAction)
waveTower = record
  { lift = lift
  ; projectWave = sample
  ; projectObservable = sample
  ; projectAfterLift = sampleAfterLift
  ; exactEvolutionCompatibility = actorLift phase3
  ; agreesAfterObservation = sampleAfterLift
  }
