module DASHI.Mathematics.Complexity.ETHActualHaltingBoundaryExact where

-- Impagliazzo and Paturi (2001), On the complexity of k-SAT.
-- Reuse the original actual-halting physical execution and canonical input.
-- The polynomial cap is deliberately removed from the clock receipt:
-- restricting candidate machines to P would not express ETH.
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (nothing; just)
open import Agda.Builtin.Nat using (Nat)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (_≤_)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import Data.Fin.Base as Fin

import DASHI.Mathematics.Complexity.CookLevinCircuitGCTBoundary as Cook
import DASHI.Mathematics.Complexity.CodedFiniteStandardMachineExact as Coded
import DASHI.Mathematics.Complexity.CodedStandardPolynomialDeciderExact as InputCodec
import DASHI.Mathematics.Complexity.CodedStandardCanonicalInputExact as CanonicalInput
import DASHI.Mathematics.Complexity.PolynomialClockArithmeticExact as Clock
import DASHI.Mathematics.Complexity.StandardFiniteTapePresentationExact as Presented
import DASHI.Mathematics.Complexity.StandardSingleTapeMachineExact as Standard
import DASHI.Mathematics.Complexity.ConcreteTapeStandardRunExact as Run
import DASHI.Mathematics.Complexity.ConcreteTapeStandardLanguageEquivalenceExact as Language


open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Nat using (zero; suc; _*_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product using (Σ; _,_; _×_)
import DASHI.Mathematics.Complexity.DistinctVariableSATExact as D
import DASHI.Mathematics.Complexity.CodedStandardHaltingPolynomialDeciderExact as Old

record ActualHaltingDecider
    (decider : Cook.BooleanFormula → Bool) : Set where
  field
    code : Coded.CodedFiniteStandardTM

    zeroSymbol : Fin.Fin (Coded.symbolCount code)
    oneSymbol : Fin.Fin (Coded.symbolCount code)
    binarySymbolsDistinct : zeroSymbol ≡ oneSymbol → ⊥
    zeroSymbolNotBlank : zeroSymbol ≡ Coded.blank code → ⊥
    oneSymbolNotBlank : oneSymbol ≡ Coded.blank code → ⊥

    actualSteps : Cook.BooleanFormula → Nat

    finish :
      (formula : Cook.BooleanFormula) →
      Standard.StandardConfiguration
        (Presented.finitePresentedStandardMachine
          (Coded.decodeCodedStandardTM code))

    execution :
      (formula : Cook.BooleanFormula) →
      Run.StandardExactRun
        (Presented.finitePresentedStandardMachine
          (Coded.decodeCodedStandardTM code))
        (actualSteps formula)
        (CanonicalInput.canonicalStandardStart
          (InputCodec.formulaInput code zeroSymbol oneSymbol formula))
        (finish formula)

    finishQuiescent :
      (formula : Cook.BooleanFormula) →
      Standard.standardNext
        (Presented.finitePresentedStandardMachine
          (Coded.decodeCodedStandardTM code))
        (finish formula)
      ≡ nothing

    decisionExact :
      (formula : Cook.BooleanFormula) →
      Coded.finEqual
        (Standard.state (finish formula))
        (Coded.acceptingState code)
      ≡ decider formula


open ActualHaltingDecider

forgetPolynomialCap : ∀ {d} → Old.CodedStandardHaltingPolynomialDecider d → ActualHaltingDecider d
forgetPolynomialCap p = record
  { code = Old.code p
  ; zeroSymbol = Old.zeroSymbol p ; oneSymbol = Old.oneSymbol p
  ; binarySymbolsDistinct = Old.binarySymbolsDistinct p
  ; zeroSymbolNotBlank = Old.zeroSymbolNotBlank p
  ; oneSymbolNotBlank = Old.oneSymbolNotBlank p
  ; actualSteps = Old.actualSteps p ; finish = Old.finish p
  ; execution = Old.execution p ; finishQuiescent = Old.finishQuiescent p
  ; decisionExact = Old.decisionExact p }

record Literal : Set where
  constructor lit
  field index : Nat
        positive : Bool

literalFormula : Literal → Cook.BooleanFormula
literalFormula (lit i true) = Cook.formulaVar i
literalFormula (lit i false) = Cook.negate (Cook.formulaVar i)

data Clause3 : Set where
  emptyClause : Clause3
  single : Literal → Clause3
  double : Literal → Literal → Clause3
  triple : Literal → Literal → Literal → Clause3

clauseFormula : Clause3 → Cook.BooleanFormula
clauseFormula emptyClause = Cook.constant false
clauseFormula (single x) = literalFormula x
clauseFormula (double x y) = Cook.disjunction (literalFormula x) (literalFormula y)
clauseFormula (triple x y z) = Cook.disjunction (literalFormula x)
  (Cook.disjunction (literalFormula y) (literalFormula z))

formula3 : List Clause3 → Cook.BooleanFormula
formula3 [] = Cook.constant true
formula3 (c ∷ cs) = Cook.conjunction (clauseFormula c) (formula3 cs)

power : Nat → Nat → Nat
power a zero = 1
power a (suc n) = a * power a n

-- For every positive integer q, T^q <= 2^n * polynomial(size)^q.
-- This is the integer formulation of a uniform 2^{o(n)} poly(size)
-- upper bound, with a single machine for every q and n.
Subexponential : ∀ {d} → ActualHaltingDecider d → Set
Subexponential p = ∀ q → Σ Nat (λ coefficient → Σ Nat (λ degree →
  ∀ clauses →
    power (actualSteps p (formula3 clauses)) (suc q)
    ≤ power 2 (D.variableCount (formula3 clauses)) *
      power (Clock.formulaPolynomialBudget coefficient degree (formula3 clauses)) (suc q)))

Correct3SAT : (Cook.BooleanFormula → Bool) → Set
Correct3SAT d = ∀ clauses →
  ((d (formula3 clauses) ≡ true → Cook.Satisfiable (formula3 clauses)) ×
   (Cook.Satisfiable (formula3 clauses) → d (formula3 clauses) ≡ true))

-- Explicit no-single-uniform-subexponential-algorithm formulation.
-- The stronger positive infimum of exponential rates and robustness
-- across textbook machine models are not inferred here.
NoUniformSubexponential3SAT : Set
NoUniformSubexponential3SAT =
  ∀ d (p : ActualHaltingDecider d) → Correct3SAT d → Subexponential p → ⊥


-- Reverse from the Boolean endpoint, not from the exhaustive search clock.
-- Correctness is pointwise equality to the independently proved decision
-- consumer on exactly the 3-CNF source domain.
Agrees3SAT : (Cook.BooleanFormula → Bool) → Set
Agrees3SAT d = ∀ clauses → d (formula3 clauses) ≡ D.decide (formula3 clauses)

boolTruthExt : ∀ a b → (a ≡ true → b ≡ true) →
  (b ≡ true → a ≡ true) → a ≡ b
boolTruthExt true true f g = refl
boolTruthExt false false f g = refl
boolTruthExt true false f g with f refl
... | ()
boolTruthExt false true f g with g refl
... | ()

correctToAgreement : ∀ d → Correct3SAT d → Agrees3SAT d
correctToAgreement d correct cs with correct cs
... | sound , complete =
  boolTruthExt (d (formula3 cs)) (D.decide (formula3 cs))
    (λ p → D.decideComplete (formula3 cs) (sound p))
    (λ p → complete (D.decideSound (formula3 cs) p))

agreementToCorrect : ∀ d → Agrees3SAT d → Correct3SAT d
agreementToCorrect d agrees cs =
  (λ p → D.decideSound (formula3 cs) (trans (sym (agrees cs)) p)) ,
  (λ s → trans (agrees cs) (D.decideComplete (formula3 cs) s))

NoUniformAgreement : Set
NoUniformAgreement =
  ∀ d (p : ActualHaltingDecider d) → Agrees3SAT d → Subexponential p → ⊥

obstructionToAgreement : NoUniformSubexponential3SAT → NoUniformAgreement
obstructionToAgreement obstruct d p agree small =
  obstruct d p (agreementToCorrect d agree) small

agreementToObstruction : NoUniformAgreement → NoUniformSubexponential3SAT
agreementToObstruction obstruct d p correct small =
  obstruct d p (correctToAgreement d correct) small

-- A sufficient witnessed reverse target: one exponent per correct machine,
-- then a violating instance for EVERY proposed polynomial prefactor.
-- We prove sufficiency only: constructive negation does not in general
-- produce a counterexample, and no such universal witness is asserted.
ExceedsBudget : ∀ {d} → ActualHaltingDecider d → Nat → Nat → Nat →
  List Clause3 → Set
ExceedsBudget p q coefficient degree clauses =
  (power (actualSteps p (formula3 clauses)) (suc q)
    ≤ power 2 (D.variableCount (formula3 clauses)) *
      power (Clock.formulaPolynomialBudget coefficient degree (formula3 clauses)) (suc q))
  → ⊥

WitnessedClockObstruction : Set
WitnessedClockObstruction =
  ∀ d (p : ActualHaltingDecider d) → Agrees3SAT d →
    Σ Nat (λ q → ∀ coefficient degree →
      Σ (List Clause3) (λ clauses → ExceedsBudget p q coefficient degree clauses))

witnessedSuffices : WitnessedClockObstruction → NoUniformSubexponential3SAT
witnessedSuffices w d p correct small with w d p (correctToAgreement d correct)
... | q , fail with small q
...   | coefficient , degree , bound with fail coefficient degree
...     | clauses , notBound = notBound (bound clauses)
