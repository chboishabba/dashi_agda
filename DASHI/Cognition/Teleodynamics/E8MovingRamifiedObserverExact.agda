module DASHI.Cognition.Teleodynamics.E8MovingRamifiedObserverExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Classical Weyl action,
-- orbit-stabilizer, finite Fourier and signed conjugation retain prior art.
-- Actual first tetracode rotation from #1579 bafefa49d038a558d6cb4b26cf638a4a768bf6aa;
-- generated in the original simple-root basis using its Dynkin isometry.
-- Source-written; finite decision reductions require Agda acceptance.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (true)
open import Data.Vec using ([]; _∷_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (cong; trans)
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
open import Data.Rational.Base using (ℚ; _*_)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Cognition.Teleodynamics.E8RamifiedWaveRefinementExact as W
import DASHI.Cognition.Teleodynamics.ExceptionalE8Order3SameObjectSymplecticExact as Q
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Analysis.ZetaIrrationalFibreCommutingSquareBidiExact as Square

forward backward : W.Word 8 → W.Word 8
forward (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ []) = ((Q.neg3 x0) Q.⊕ (Q.neg3 x5) Q.⊕ x6) ∷ (x1) ∷ ((Q.neg3 x0) Q.⊕ x2 Q.⊕ x5 Q.⊕ (Q.neg3 x6)) ∷ (x3) ∷ (x0 Q.⊕ x4 Q.⊕ (Q.neg3 x5) Q.⊕ x6) ∷ ((Q.neg3 x0) Q.⊕ (Q.neg3 x5) Q.⊕ (Q.neg3 x6)) ∷ (x5 Q.⊕ (Q.neg3 x6)) ∷ (x0 Q.⊕ (Q.neg3 x5) Q.⊕ x6 Q.⊕ x7) ∷ []
backward (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ []) = ((Q.neg3 x0) Q.⊕ (Q.neg3 x6)) ∷ (x1) ∷ ((Q.neg3 x0) Q.⊕ x2 Q.⊕ x6) ∷ (x3) ∷ (x0 Q.⊕ x4 Q.⊕ (Q.neg3 x6)) ∷ ((Q.neg3 x0) Q.⊕ x5 Q.⊕ x6) ∷ ((Q.neg3 x0) Q.⊕ x5) ∷ (x0 Q.⊕ (Q.neg3 x6) Q.⊕ x7) ∷ []

leftCheck : W.allWords (λ x → W.eqWord (backward (forward x)) x) ≡ true
leftCheck = refl

rightCheck : W.allWords (λ x → W.eqWord (forward (backward x)) x) ≡ true
rightCheck = refl

leftInverse : (x : W.Word 8) → backward (forward x) ≡ x
leftInverse x = W.eqWordSound _ _
  (W.allWordsSound (λ z → W.eqWord (backward (forward z)) z) leftCheck x)

rightInverse : (x : W.Word 8) → forward (backward x) ≡ x
rightInverse x = W.eqWordSound _ _
  (W.allWordsSound (λ z → W.eqWord (forward (backward z)) z) rightCheck x)

-- Negative control: the actual first tetracode rotation does not act
-- on the fixed U quotient. Keep the original lattice root collision.
leftRoot rightRoot : W.Word 8
leftRoot = zer ∷ neg ∷ pos ∷ neg ∷ neg ∷ neg ∷ neg ∷ neg ∷ []
rightRoot = neg ∷ neg ∷ neg ∷ neg ∷ neg ∷ neg ∷ zer ∷ zer ∷ []

fixedCollision : Descent.ConsumerNonDescentWitness W.project
  (λ x → W.project (forward x))
fixedCollision = Descent.consumerNonDescentWitness leftRoot rightRoot refl (λ ())

fixedDoesNotFactor : Descent.FactorsThrough W.project
  (λ x → W.project (forward x)) → ⊥
fixedDoesNotFactor = Descent.nonDescentWitnessBlocksFactorization fixedCollision

-- Move the quotient itself, rather than pretending a fixed quotient
-- admits this actor. Coarse labels are retained in the transported chart.
movingProject : W.Word 8 → W.Word 4
movingProject x = W.project (backward x)

movingSection : W.Word 4 → W.Word 8
movingSection y = forward (W.section y)

movingSquare : (x : W.Word 8) → movingProject (forward x) ≡ W.project x
movingSquare x = cong W.project (leftInverse x)

movingSectionExact : (y : W.Word 4) → movingProject (movingSection y) ≡ y
movingSectionExact y =
  trans (movingSquare (W.section y)) (W.sectionExact y)

stageSquare : Square.StageCommutingSquare (W.Word 8) (W.Word 8) (W.Word 4) (W.Word 4)
stageSquare = record
  { toCoarse = forward
  ; toFine = W.project
  ; observeCoarse = movingProject
  ; observeFine = λ x → x
  ; commute = movingSquare
  }

movingLift : W.Table 4 → W.Table 8
movingLift f = W.tabulate (λ x → W.eval f (movingProject x))

movingSample : W.Table 8 → W.Table 4
movingSample f = W.tabulate (λ y → W.eval f (movingSection y))

movingSampleLift : (f : W.Table 4) → movingSample (movingLift f) ≡ f
movingSampleLift f = W.tableExt _ _ proof
  where
  proof : (y : W.Word 4) → W.eval (movingSample (movingLift f)) y ≡ W.eval f y
  proof y
    rewrite W.evalTabulate (λ z → W.eval (movingLift f) (movingSection z)) y
          | W.evalTabulate (λ x → W.eval f (movingProject x)) (movingSection y)
          | movingSectionExact y = refl

movingLiftSquare : (f : W.Table 4) →
  W.pull forward (movingLift f) ≡ W.lift f
movingLiftSquare f = W.tableExt _ _ proof
  where
  proof : (x : W.Word 8) →
    W.eval (W.pull forward (movingLift f)) x ≡ W.eval (W.lift f) x
  proof x
    rewrite W.evalTabulate (λ z → W.eval (movingLift f) (forward z)) x
          | W.evalTabulate (λ z → W.eval f (movingProject z)) (forward x)
          | movingSquare x
          | W.evalTabulate (λ z → W.eval f (W.project z)) x = refl

-- Signed Lie-root coefficients: a transported projection entry on
-- root pair i,j is s_i P_ij s_j, not P_ij in an unchanged gauge.
-- This coefficient law works for every rational entry and amplitude.
data Sign : Set where
  direct counter : Sign

value : Sign → ℚ
value direct = E.qOne
value counter = E.qMinusOne

gaugeCoefficient : Sign → Sign → ℚ → ℚ
gaugeCoefficient i j p = value i * p * value j

gaugeIntertwines : (i j : Sign) (p a : ℚ) →
  gaugeCoefficient i j p * (value j * a) ≡ value i * (p * a)
gaugeIntertwines direct direct = Ring.solve-∀
gaugeIntertwines direct counter = Ring.solve-∀
gaugeIntertwines counter direct = Ring.solve-∀
gaugeIntertwines counter counter = Ring.solve-∀
