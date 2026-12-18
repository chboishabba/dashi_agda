module DASHI.Mathematics.Complexity.CodedFiniteStandardMachineExact where

------------------------------------------------------------------------
-- LOW-UNIVERSE CODED FINITE STANDARD TURING MACHINE
--
-- PolynomialCostModel.polynomialTimeDecider returns a witness in `Set`.  The
-- existing universe-polymorphic `FinitePresentedStandardTM` is the right
-- semantic machine carrier but is too large to serve directly as such a code.
--
-- This owner supplies a literal `Set`-level program representation:
--
--   states  = Fin stateCount
--   symbols = Fin symbolCount
--   program = blank/initial/accepting indices + finite rule list.
--
-- The ordinary finite enumerations and genuine EnumerationCoverage witnesses
-- are constructed from the cardinalities, then the code is decoded into the
-- existing FinitePresentedStandardTM *without changing the rule table*.
--
-- No claim is made that the old abstract PolynomialCostModel supplies this code.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Empty using (⊥; ⊥-elim)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (sym; trans)
open import Data.Unit using (⊤; tt)
import Data.Fin.Base as Fin

import DASHI.Mathematics.Complexity.ConcreteTapeMachineLocalityExact as Local
import DASHI.Mathematics.Complexity.ConcreteTapeCanonicalCellBitsExact as Canonical
import DASHI.Mathematics.Complexity.StandardFiniteTapePresentationExact as Presented
import DASHI.Mathematics.Complexity.StandardSingleTapeMachineExact as Standard
import DASHI.Mathematics.Complexity.PNotEqualsNPConcreteTapeRuleTableInterpreterExact as Interpreter

------------------------------------------------------------------------
-- Canonical Fin enumeration.
------------------------------------------------------------------------

mapFinSuc :
  ∀ {n : Nat} →
  List (Fin.Fin n) →
  List (Fin.Fin (suc n))
mapFinSuc [] = []
mapFinSuc (x ∷ xs) = Fin.suc x ∷ mapFinSuc xs

allFin :
  (n : Nat) →
  List (Fin.Fin n)
allFin zero = []
allFin (suc n) = Fin.zero ∷ mapFinSuc (allFin n)

finEqual :
  ∀ {n : Nat} →
  Fin.Fin n →
  Fin.Fin n →
  Bool
finEqual {suc n} Fin.zero Fin.zero = true
finEqual {suc n} Fin.zero (Fin.suc y) = false
finEqual {suc n} (Fin.suc x) Fin.zero = false
finEqual {suc n} (Fin.suc x) (Fin.suc y) = finEqual x y

finEqualRefl :
  ∀ {n : Nat} →
  (x : Fin.Fin n) →
  finEqual x x ≡ true
finEqualRefl {suc n} Fin.zero = refl
finEqualRefl {suc n} (Fin.suc x) = finEqualRefl x

finEqualSound :
  ∀ {n : Nat} {x y : Fin.Fin n} →
  finEqual x y ≡ true →
  x ≡ y
finEqualSound {suc n} {Fin.zero} {Fin.zero} proof = refl
finEqualSound {suc n} {Fin.zero} {Fin.suc y} ()
finEqualSound {suc n} {Fin.suc x} {Fin.zero} ()
finEqualSound {suc n} {Fin.suc x} {Fin.suc y} proof
    with finEqualSound {x = x} {y = y} proof
... | refl = refl

canonicalFinEnumeration :
  (n : Nat) →
  Local.FiniteEnumeration (Fin.Fin n)
canonicalFinEnumeration n = record
  { values = allFin n
  ; occurs = λ x → ⊤
  ; complete = λ x → tt
  ; decideEqual = finEqual
  ; decideEqualRefl = finEqualRefl
  ; decideEqualSound = finEqualSound
  }

------------------------------------------------------------------------
-- Genuine list-membership coverage for `allFin`.
------------------------------------------------------------------------

mapSucMember :
  ∀ {n : Nat} {x : Fin.Fin n} {xs : List (Fin.Fin n)} →
  Canonical.Member x xs →
  Canonical.Member (Fin.suc x) (mapFinSuc xs)
mapSucMember Canonical.here = Canonical.here
mapSucMember (Canonical.there member) =
  Canonical.there (mapSucMember member)

allFinMember :
  ∀ {n : Nat} →
  (x : Fin.Fin n) →
  Canonical.Member x (allFin n)
allFinMember {suc n} Fin.zero = Canonical.here
allFinMember {suc n} (Fin.suc x) =
  Canonical.there (mapSucMember (allFinMember x))

canonicalFinCoverage :
  (n : Nat) →
  Canonical.EnumerationCoverage (canonicalFinEnumeration n)
canonicalFinCoverage n = record
  { listed = allFinMember }

------------------------------------------------------------------------
-- Set-level finite program text.
------------------------------------------------------------------------

record CodedFiniteStandardTM : Set where
  field
    stateCount : Nat
    symbolCount : Nat

    blank : Fin.Fin symbolCount
    initialState : Fin.Fin stateCount
    acceptingState : Fin.Fin stateCount

    rules :
      List
        (Local.TapeRule
          (Fin.Fin stateCount)
          (Fin.Fin symbolCount))

    dispatchUnique :
      ∀ {left right :
          Local.TapeRule
            (Fin.Fin stateCount)
            (Fin.Fin symbolCount)} →
      Local.RuleOccurs left rules →
      Local.RuleOccurs right rules →
      Local.sourceState left ≡ Local.sourceState right →
      Local.readSymbol left ≡ Local.readSymbol right →
      left ≡ right

open CodedFiniteStandardTM public

------------------------------------------------------------------------
-- Decode into the already-established standard finite presentation.
------------------------------------------------------------------------

decodeCodedStandardTM :
  CodedFiniteStandardTM →
  Presented.FinitePresentedStandardTM
decodeCodedStandardTM code = record
  { State = Fin.Fin (stateCount code)
  ; Symbol = Fin.Fin (symbolCount code)
  ; finiteState = canonicalFinEnumeration (stateCount code)
  ; finiteSymbol = canonicalFinEnumeration (symbolCount code)
  ; blank = blank code
  ; initialState = initialState code
  ; acceptingState = acceptingState code
  ; rules = rules code
  ; dispatchUnique = dispatchUnique code
  }

codedStateCoverage :
  (code : CodedFiniteStandardTM) →
  Canonical.EnumerationCoverage
    (Presented.finiteState (decodeCodedStandardTM code))
codedStateCoverage code =
  canonicalFinCoverage (stateCount code)

codedSymbolCoverage :
  (code : CodedFiniteStandardTM) →
  Canonical.EnumerationCoverage
    (Presented.finiteSymbol (decodeCodedStandardTM code))
codedSymbolCoverage code =
  canonicalFinCoverage (symbolCount code)

------------------------------------------------------------------------
-- Exact program-data preservation.
------------------------------------------------------------------------

codedRulesExact :
  (code : CodedFiniteStandardTM) →
  Presented.rules (decodeCodedStandardTM code) ≡ rules code
codedRulesExact code = refl

codedBlankExact :
  (code : CodedFiniteStandardTM) →
  Presented.blank (decodeCodedStandardTM code) ≡ blank code
codedBlankExact code = refl

codedInitialExact :
  (code : CodedFiniteStandardTM) →
  Presented.initialState (decodeCodedStandardTM code) ≡ initialState code
codedInitialExact code = refl

codedAcceptingExact :
  (code : CodedFiniteStandardTM) →
  Presented.acceptingState (decodeCodedStandardTM code) ≡ acceptingState code
codedAcceptingExact code = refl

------------------------------------------------------------------------
-- FRONTIER
--
-- The repository now has a genuine `Set`-level standard-machine program code,
-- suitable in principle for a machine-bearing PolynomialCostModel predicate.
-- What is NOT yet paid is the universal interpreter/evaluator layer that maps
-- such a code plus a serialized BooleanFormula input to its bounded execution.
-- That evaluator is the remaining representation ingredient needed to define
-- a fully concrete standard-machine cost model inside `PolynomialCostModel`.
------------------------------------------------------------------------


------------------------------------------------------------------------
-- Literal finite tabulation of a finite local transition function.
-- The inverse of the already established rule-table -> standard adapter.
-- All keys are enumerated once from finite control/symbol inventories.
-- No oracle is stored in the returned CodedFiniteStandardTM.
------------------------------------------------------------------------

private
  appendList : ∀ {A : Set} → List A → List A → List A
  appendList [] ys = ys
  appendList (x ∷ xs) ys = x ∷ appendList xs ys

  leftMember : ∀ {A : Set} {x : A} {xs ys : List A} →
    Canonical.Member x xs → Canonical.Member x (appendList xs ys)
  leftMember Canonical.here = Canonical.here
  leftMember (Canonical.there h) = Canonical.there (leftMember h)

  rightMember : ∀ {A : Set} {x : A} (xs : List A) {ys : List A} →
    Canonical.Member x ys → Canonical.Member x (appendList xs ys)
  rightMember [] h = h
  rightMember (_ ∷ xs) h = Canonical.there (rightMember xs h)

  keysAt : ∀ {Q A : Set} → Q → List A → List (Q × A)
  keysAt q [] = []
  keysAt q (a ∷ as) = (q , a) ∷ keysAt q as

  keysAtMember : ∀ {Q A : Set} (q : Q) {a : A} {as : List A} →
    Canonical.Member a as → Canonical.Member (q , a) (keysAt q as)
  keysAtMember q Canonical.here = Canonical.here
  keysAtMember q (Canonical.there h) = Canonical.there (keysAtMember q h)

  keys : ∀ {Q A : Set} → List Q → List A → List (Q × A)
  keys [] as = []
  keys (q ∷ qs) as = appendList (keysAt q as) (keys qs as)

  keysMember : ∀ {Q A : Set} {q : Q} {a : A} {qs : List Q} {as : List A} →
    Canonical.Member q qs → Canonical.Member a as →
    Canonical.Member (q , a) (keys qs as)
  keysMember Canonical.here ha = leftMember (keysAtMember _ ha)
  keysMember (Canonical.there hq) ha = rightMember (keysAt _ _) (keysMember hq ha)

  makeRule : ∀ {Q A : Set} → Q → A → Standard.StandardTransition Q A →
    Local.TapeRule Q A
  makeRule q a (Standard.standard-transition z b d) = Local.tape-rule q a z b d

  ruleValue : ∀ {Q A : Set} → Local.TapeRule Q A → Standard.StandardTransition Q A
  ruleValue (Local.tape-rule q a z b d) = Standard.standard-transition z b d

  tabulate : ∀ {Q A : Set} → (Q → A → Maybe (Standard.StandardTransition Q A)) →
    List (Q × A) → List (Local.TapeRule Q A)
  tabulate f [] = []
  tabulate f ((q , a) ∷ rest) with f q a
  ... | nothing = tabulate f rest
  ... | just t = makeRule q a t ∷ tabulate f rest

  tabulateSound : ∀ {Q A : Set}
    (f : Q → A → Maybe (Standard.StandardTransition Q A))
    (ks : List (Q × A)) {r : Local.TapeRule Q A} →
    Local.RuleOccurs r (tabulate f ks) →
    f (Local.sourceState r) (Local.readSymbol r) ≡ just (ruleValue r)
  tabulateSound f [] ()
  tabulateSound f ((q , a) ∷ ks) h with f q a in eq
  ... | nothing = tabulateSound f ks h
  ... | just (Standard.standard-transition z b d) with h
  ...   | Local.ruleHere = eq
  ...   | Local.ruleThere rest = tabulateSound f ks rest

  tabulateComplete : ∀ {Q A : Set}
    (f : Q → A → Maybe (Standard.StandardTransition Q A))
    {ks : List (Q × A)} {q a t} →
    Canonical.Member (q , a) ks → f q a ≡ just t →
    Local.RuleOccurs (makeRule q a t) (tabulate f ks)
  tabulateComplete f Canonical.here eq rewrite eq = Local.ruleHere
  tabulateComplete f {ks = (q , a) ∷ ks} (Canonical.there h) eq with f q a
  ... | nothing = tabulateComplete f h eq
  ... | just t = Local.ruleThere (tabulateComplete f h eq)

  sameRule : ∀ {Q A : Set} {r s : Local.TapeRule Q A} →
    Local.sourceState r ≡ Local.sourceState s →
    Local.readSymbol r ≡ Local.readSymbol s →
    just (ruleValue r) ≡ just (ruleValue s) → r ≡ s
  sameRule {r = Local.tape-rule q a z b d}
    {s = Local.tape-rule .q .a z′ b′ d′} refl refl refl = refl

compileFiniteStandard : ∀ {q a : Nat} →
  Standard.StandardSingleTapeMachine (Fin.Fin q) (Fin.Fin a) →
  CodedFiniteStandardTM
compileFiniteStandard {q} {a} m = record
  { stateCount = q
  ; symbolCount = a
  ; blank = Standard.blank m
  ; initialState = Standard.initialState m
  ; acceptingState = Standard.acceptingState m
  ; rules = tabulate (Standard.transition m) (keys (allFin q) (allFin a))
  ; dispatchUnique = λ h k e f → sameRule e f
      (trans
        (sym (tabulateSound (Standard.transition m)
          (keys (allFin q) (allFin a)) h))
        (trans (cong₂Transition e f)
          (tabulateSound (Standard.transition m)
            (keys (allFin q) (allFin a)) k)))
  }
  where
    cong₂Transition : ∀ {r s : Fin.Fin q} {x y : Fin.Fin a} →
      r ≡ s → x ≡ y → Standard.transition m r x ≡ Standard.transition m s y
    cong₂Transition refl refl = refl

compiledTransitionJustCase : ∀ {q a : Nat}
    (m : Standard.StandardSingleTapeMachine (Fin.Fin q) (Fin.Fin a))
    (s : Fin.Fin q) (x : Fin.Fin a) {t : Standard.StandardTransition (Fin.Fin q) (Fin.Fin a)} →
    Standard.transition m s x ≡ just t →
    Standard.transition (Presented.finitePresentedStandardMachine
      (decodeCodedStandardTM (compileFiniteStandard m))) s x ≡
      Standard.transition m s x
compiledTransitionJustCase m s x {t} eq
  with Standard.listedRuleDeterminesStandardTransition
    (Presented.finitePresentedStandardToConcrete_dispatchUnique
      (decodeCodedStandardTM (compileFiniteStandard m)))
    (tabulateComplete (Standard.transition m)
      (keysMember (allFinMember s) (allFinMember x)) eq)
    refl refl
... | matched , fetch , exact with t
...   | Standard.standard-transition z b d = trans exact (sym eq)

compiledTransitionNothingCase : ∀ {q a : Nat}
    (m : Standard.StandardSingleTapeMachine (Fin.Fin q) (Fin.Fin a))
    (s : Fin.Fin q) (x : Fin.Fin a) →
    Standard.transition m s x ≡ nothing →
    Standard.transition (Presented.finitePresentedStandardMachine
      (decodeCodedStandardTM (compileFiniteStandard m))) s x ≡
      Standard.transition m s x
compiledTransitionNothingCase {q} {a} m s x eq
  with Interpreter.fetchConcreteRule
    (Presented.finitePresentedStandardToConcrete
      (decodeCodedStandardTM (compileFiniteStandard m))) s x in fetch
... | nothing =
  trans
    refl
    (sym eq)
... | just (Interpreter.matched-rule rule occurs refl refl)
  with trans (sym eq)
    (tabulateSound (Standard.transition m)
      (keys (allFin q) (allFin a)) occurs)
...   | ()

compiledTransitionExact : ∀ {q a : Nat}
    (m : Standard.StandardSingleTapeMachine (Fin.Fin q) (Fin.Fin a))
    (s : Fin.Fin q) (x : Fin.Fin a) →
  Standard.transition (Presented.finitePresentedStandardMachine
    (decodeCodedStandardTM (compileFiniteStandard m))) s x ≡
      Standard.transition m s x
compiledTransitionExact {q} {a} m s x with Standard.transition m s x in eq
... | just t = trans (compiledTransitionJustCase m s x eq) eq
... | nothing = trans (compiledTransitionNothingCase m s x eq) eq

