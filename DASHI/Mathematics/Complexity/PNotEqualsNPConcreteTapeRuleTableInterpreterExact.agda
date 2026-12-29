module DASHI.Mathematics.Complexity.PNotEqualsNPConcreteTapeRuleTableInterpreterExact where

------------------------------------------------------------------------
-- OPERATIONAL INTERPRETER FOR THE EXISTING ConcreteTapeMachine RULE TABLE
--
-- This owner does NOT introduce a new machine language. It consumes the
-- literal finite rule list already carried by ConcreteTapeMachine.
--
-- Given a current state q and scanned symbol a, it sequentially searches
-- the machine's own rule table. A successful result carries:
--   * the exact returned rule;
--   * a proof that this rule occurs in the machine table;
--   * equality of its source state with q;
--   * equality of its read symbol with a.
--
-- Work is the number of table entries inspected, and is bounded by the
-- literal rule-table length. Thus one operational rule fetch cannot hide
-- an extensional transition oracle.
--
-- This is a key adapter toward machine-model invariance, but it is not yet
-- a whole-tape step/run simulator or a theorem equating DASHI's model with
-- every standard deterministic Turing-machine presentation.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (trans)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Nat.Base using (_≤_; z≤n; s≤s)

import DASHI.Mathematics.Complexity.ConcreteTapeMachineLocalityExact as Local
import DASHI.Mathematics.Complexity.ConcreteTapeCanonicalCellBitsExact as Canonical

------------------------------------------------------------------------
-- A returned rule is theorem-bearing evidence about the ACTUAL table.
------------------------------------------------------------------------

record MatchedRule
    (machine : Local.ConcreteTapeMachine)
    (q : Local.State machine)
    (a : Local.Symbol machine)
    (rules :
      List
        (Local.TapeRule
          (Local.State machine)
          (Local.Symbol machine))) : Set where
  constructor matched-rule
  field
    rule :
      Local.TapeRule
        (Local.State machine)
        (Local.Symbol machine)
    occurs :
      Local.RuleOccurs rule rules
    sourceExact :
      Local.sourceState rule ≡ q
    readExact :
      Local.readSymbol rule ≡ a

open MatchedRule public

liftMatchedRule :
  ∀ {machine q a}
    {head :
      Local.TapeRule
        (Local.State machine)
        (Local.Symbol machine)}
    {tail} →
  MatchedRule machine q a tail →
  MatchedRule machine q a (head ∷ tail)
liftMatchedRule (matched-rule rule occurrence sourceEq readEq) =
  matched-rule
    rule
    (Local.ruleThere occurrence)
    sourceEq
    readEq

------------------------------------------------------------------------
-- Literal sequential scan using the finite enumeration equality deciders.
------------------------------------------------------------------------

mutual
  liftScanRuleHead :
    (machine : Local.ConcreteTapeMachine) →
    (q : Local.State machine) →
    (a : Local.Symbol machine) →
    (rule : Local.TapeRule (Local.State machine) (Local.Symbol machine)) →
    (rest : List (Local.TapeRule (Local.State machine) (Local.Symbol machine))) →
    Maybe (MatchedRule machine q a (rule ∷ rest))
  liftScanRuleHead machine q a rule rest with scanRuleTable machine q a rest
  ... | nothing = nothing
  ... | just matched = just (liftMatchedRule matched)

  scanRuleHead :
    (machine : Local.ConcreteTapeMachine) →
    (q : Local.State machine) →
    (a : Local.Symbol machine) →
    (rule : Local.TapeRule (Local.State machine) (Local.Symbol machine)) →
    (rest : List (Local.TapeRule (Local.State machine) (Local.Symbol machine))) →
    (stateBit symbolBit : Bool) →
    Local.decideEqual (Local.finiteState machine)
      (Local.sourceState rule) q ≡ stateBit →
    Local.decideEqual (Local.finiteSymbol machine)
      (Local.readSymbol rule) a ≡ symbolBit →
    Maybe (MatchedRule machine q a (rule ∷ rest))
  scanRuleHead machine q a rule rest true true stateProof symbolProof =
    just
      (matched-rule
        rule
        Local.ruleHere
        (Local.decideEqualSound (Local.finiteState machine) stateProof)
        (Local.decideEqualSound (Local.finiteSymbol machine) symbolProof))
  scanRuleHead machine q a rule rest true false stateProof symbolProof =
    liftScanRuleHead machine q a rule rest
  scanRuleHead machine q a rule rest false true stateProof symbolProof =
    liftScanRuleHead machine q a rule rest
  scanRuleHead machine q a rule rest false false stateProof symbolProof =
    liftScanRuleHead machine q a rule rest

  scanRuleTable :
    (machine : Local.ConcreteTapeMachine) →
    (q : Local.State machine) →
    (a : Local.Symbol machine) →
    (rules :
      List
        (Local.TapeRule
          (Local.State machine)
          (Local.Symbol machine))) →
    Maybe (MatchedRule machine q a rules)
  scanRuleTable machine q a [] =
    nothing
  scanRuleTable machine q a (rule ∷ rest) =
    scanRuleHead
      machine q a rule rest
      (Local.decideEqual (Local.finiteState machine)
        (Local.sourceState rule) q)
      (Local.decideEqual (Local.finiteSymbol machine)
        (Local.readSymbol rule) a)
      refl
      refl

proofIrrelevance :
  ∀ {A : Set} {x y : A} (p q : x ≡ y) → p ≡ q
proofIrrelevance refl refl = refl

scanRuleHeadTrue :
  (machine : Local.ConcreteTapeMachine) →
  (q : Local.State machine) →
  (a : Local.Symbol machine) →
  (rule : Local.TapeRule (Local.State machine) (Local.Symbol machine)) →
  (rest : List (Local.TapeRule (Local.State machine) (Local.Symbol machine))) →
  (stateBit symbolBit : Bool) →
  (stateSelf : Local.decideEqual (Local.finiteState machine)
    (Local.sourceState rule) q ≡ stateBit) →
  (symbolSelf : Local.decideEqual (Local.finiteSymbol machine)
    (Local.readSymbol rule) a ≡ symbolBit) →
  (stateTrue : stateBit ≡ true) →
  (symbolTrue : symbolBit ≡ true) →
  scanRuleHead machine q a rule rest
    stateBit symbolBit stateSelf symbolSelf
  ≡ just
      (matched-rule
        rule
        Local.ruleHere
        (Local.decideEqualSound (Local.finiteState machine)
          (trans stateSelf stateTrue))
        (Local.decideEqualSound (Local.finiteSymbol machine)
          (trans symbolSelf symbolTrue)))
scanRuleHeadTrue machine q a rule rest true true stateSelf symbolSelf refl refl
  rewrite proofIrrelevance (trans stateSelf refl) stateSelf
        | proofIrrelevance (trans symbolSelf refl) symbolSelf = refl
scanRuleHeadTrue machine q a rule rest false symbolBit stateSelf symbolSelf () symbolTrue
scanRuleHeadTrue machine q a rule rest true false stateSelf symbolSelf stateTrue ()
scanRuleHeadTrue machine q a rule rest false false stateSelf symbolSelf () symbolTrue

scanRuleTableHeadExact :
  (machine : Local.ConcreteTapeMachine) →
  (rule : Local.TapeRule (Local.State machine) (Local.Symbol machine)) →
  (rest : List (Local.TapeRule (Local.State machine) (Local.Symbol machine))) →
  scanRuleTable machine
    (Local.sourceState rule)
    (Local.readSymbol rule)
    (rule ∷ rest)
  ≡ just
      (matched-rule
        rule
        Local.ruleHere
        (Local.decideEqualSound
          (Local.finiteState machine)
          (Local.decideEqualRefl
            (Local.finiteState machine)
            (Local.sourceState rule)))
        (Local.decideEqualSound
          (Local.finiteSymbol machine)
          (Local.decideEqualRefl
            (Local.finiteSymbol machine)
            (Local.readSymbol rule))))
scanRuleTableHeadExact machine rule rest =
  scanRuleHeadTrue
    machine
    (Local.sourceState rule)
    (Local.readSymbol rule)
    rule rest
    (Local.decideEqual (Local.finiteState machine)
      (Local.sourceState rule) (Local.sourceState rule))
    (Local.decideEqual (Local.finiteSymbol machine)
      (Local.readSymbol rule) (Local.readSymbol rule))
    refl
    refl
    (Local.decideEqualRefl (Local.finiteState machine)
      (Local.sourceState rule))
    (Local.decideEqualRefl (Local.finiteSymbol machine)
      (Local.readSymbol rule))

scanRuleTableHeadTrue :
  (machine : Local.ConcreteTapeMachine) →
  (q : Local.State machine) →
  (a : Local.Symbol machine) →
  (rule : Local.TapeRule (Local.State machine) (Local.Symbol machine)) →
  (rest : List (Local.TapeRule (Local.State machine) (Local.Symbol machine))) →
  (stateTrue : Local.decideEqual (Local.finiteState machine)
    (Local.sourceState rule) q ≡ true) →
  (symbolTrue : Local.decideEqual (Local.finiteSymbol machine)
    (Local.readSymbol rule) a ≡ true) →
  scanRuleTable machine q a (rule ∷ rest) ≡ just
    (matched-rule rule Local.ruleHere
      (Local.decideEqualSound (Local.finiteState machine) stateTrue)
      (Local.decideEqualSound (Local.finiteSymbol machine) symbolTrue))
scanRuleTableHeadTrue machine q a rule rest stateTrue symbolTrue =
  scanRuleHeadTrue
    machine q a rule rest
    (Local.decideEqual (Local.finiteState machine)
      (Local.sourceState rule) q)
    (Local.decideEqual (Local.finiteSymbol machine)
      (Local.readSymbol rule) a)
    refl refl stateTrue symbolTrue

scanRuleHeadTailStateFalse :
  (machine : Local.ConcreteTapeMachine) →
  (q : Local.State machine) →
  (a : Local.Symbol machine) →
  (rule : Local.TapeRule (Local.State machine) (Local.Symbol machine)) →
  (rest : List (Local.TapeRule (Local.State machine) (Local.Symbol machine))) →
  (stateBit symbolBit : Bool) →
  (stateSelf : Local.decideEqual (Local.finiteState machine)
    (Local.sourceState rule) q ≡ stateBit) →
  (symbolSelf : Local.decideEqual (Local.finiteSymbol machine)
    (Local.readSymbol rule) a ≡ symbolBit) →
  stateBit ≡ false →
  {matched : MatchedRule machine q a rest} →
  scanRuleTable machine q a rest ≡ just matched →
  scanRuleHead machine q a rule rest stateBit symbolBit stateSelf symbolSelf
    ≡ just (liftMatchedRule matched)
scanRuleHeadTailStateFalse machine q a rule rest false true stateSelf symbolSelf refl scanEq
  rewrite scanEq = refl
scanRuleHeadTailStateFalse machine q a rule rest false false stateSelf symbolSelf refl scanEq
  rewrite scanEq = refl
scanRuleHeadTailStateFalse machine q a rule rest true symbolBit stateSelf symbolSelf () scanEq

scanRuleTableTailStateFalse :
  (machine : Local.ConcreteTapeMachine) →
  (q : Local.State machine) →
  (a : Local.Symbol machine) →
  (rule : Local.TapeRule (Local.State machine) (Local.Symbol machine)) →
  (rest : List (Local.TapeRule (Local.State machine) (Local.Symbol machine))) →
  {matched : MatchedRule machine q a rest} →
  Local.decideEqual (Local.finiteState machine)
    (Local.sourceState rule) q ≡ false →
  scanRuleTable machine q a rest ≡ just matched →
  scanRuleTable machine q a (rule ∷ rest) ≡ just (liftMatchedRule matched)
scanRuleTableTailStateFalse machine q a rule rest {matched} stateFalse scanEq
  = scanRuleHeadTailStateFalse
      machine q a rule rest
      (Local.decideEqual (Local.finiteState machine)
        (Local.sourceState rule) q)
      (Local.decideEqual (Local.finiteSymbol machine)
        (Local.readSymbol rule) a)
      refl refl stateFalse scanEq

scanRuleHeadTailSymbolFalse :
  (machine : Local.ConcreteTapeMachine) →
  (q : Local.State machine) →
  (a : Local.Symbol machine) →
  (rule : Local.TapeRule (Local.State machine) (Local.Symbol machine)) →
  (rest : List (Local.TapeRule (Local.State machine) (Local.Symbol machine))) →
  (stateBit symbolBit : Bool) →
  (stateSelf : Local.decideEqual (Local.finiteState machine)
    (Local.sourceState rule) q ≡ stateBit) →
  (symbolSelf : Local.decideEqual (Local.finiteSymbol machine)
    (Local.readSymbol rule) a ≡ symbolBit) →
  stateBit ≡ true →
  symbolBit ≡ false →
  {matched : MatchedRule machine q a rest} →
  scanRuleTable machine q a rest ≡ just matched →
  scanRuleHead machine q a rule rest stateBit symbolBit stateSelf symbolSelf
    ≡ just (liftMatchedRule matched)
scanRuleHeadTailSymbolFalse machine q a rule rest true false stateSelf symbolSelf refl refl scanEq
  rewrite scanEq = refl
scanRuleHeadTailSymbolFalse machine q a rule rest true true stateSelf symbolSelf refl () scanEq

scanRuleTableTailSymbolFalse :
  (machine : Local.ConcreteTapeMachine) →
  (q : Local.State machine) →
  (a : Local.Symbol machine) →
  (rule : Local.TapeRule (Local.State machine) (Local.Symbol machine)) →
  (rest : List (Local.TapeRule (Local.State machine) (Local.Symbol machine))) →
  {matched : MatchedRule machine q a rest} →
  Local.decideEqual (Local.finiteState machine)
    (Local.sourceState rule) q ≡ true →
  Local.decideEqual (Local.finiteSymbol machine)
    (Local.readSymbol rule) a ≡ false →
  scanRuleTable machine q a rest ≡ just matched →
  scanRuleTable machine q a (rule ∷ rest) ≡ just (liftMatchedRule matched)
scanRuleTableTailSymbolFalse machine q a rule rest {matched} stateTrue symbolFalse scanEq
  = scanRuleHeadTailSymbolFalse
      machine q a rule rest
      (Local.decideEqual (Local.finiteState machine)
        (Local.sourceState rule) q)
      (Local.decideEqual (Local.finiteSymbol machine)
        (Local.readSymbol rule) a)
      refl refl stateTrue symbolFalse scanEq


------------------------------------------------------------------------
-- Work counter: exactly one table-entry inspection per recursive layer.
------------------------------------------------------------------------

scanRuleWork :
  (machine : Local.ConcreteTapeMachine) →
  (q : Local.State machine) →
  (a : Local.Symbol machine) →
  (rules :
    List
      (Local.TapeRule
        (Local.State machine)
        (Local.Symbol machine))) →
  Nat
scanRuleWork machine q a [] =
  zero
scanRuleWork machine q a (rule ∷ rest)
    with
      Local.decideEqual (Local.finiteState machine)
        (Local.sourceState rule) q
       |
      Local.decideEqual (Local.finiteSymbol machine)
        (Local.readSymbol rule) a
... | true | true = suc zero
... | true | false =
  suc (scanRuleWork machine q a rest)
... | false | true =
  suc (scanRuleWork machine q a rest)
... | false | false =
  suc (scanRuleWork machine q a rest)

scanRuleWorkBound :
  (machine : Local.ConcreteTapeMachine) →
  (q : Local.State machine) →
  (a : Local.Symbol machine) →
  (rules :
    List
      (Local.TapeRule
        (Local.State machine)
        (Local.Symbol machine))) →
  scanRuleWork machine q a rules
  ≤ Canonical.listLength rules
scanRuleWorkBound machine q a [] =
  z≤n
scanRuleWorkBound machine q a (rule ∷ rest)
    with
      Local.decideEqual (Local.finiteState machine)
        (Local.sourceState rule) q
       |
      Local.decideEqual (Local.finiteSymbol machine)
        (Local.readSymbol rule) a
... | true | true =
  s≤s z≤n
... | true | false =
  s≤s (scanRuleWorkBound machine q a rest)
... | false | true =
  s≤s (scanRuleWorkBound machine q a rest)
... | false | false =
  s≤s (scanRuleWorkBound machine q a rest)

------------------------------------------------------------------------
-- Specialize to the ACTUAL machine rule list.
------------------------------------------------------------------------

fetchConcreteRule :
  (machine : Local.ConcreteTapeMachine) →
  (q : Local.State machine) →
  (a : Local.Symbol machine) →
  Maybe
    (MatchedRule
      machine q a
      (Local.rules machine))
fetchConcreteRule machine q a =
  scanRuleTable machine q a (Local.rules machine)

fetchConcreteRuleWork :
  (machine : Local.ConcreteTapeMachine) →
  (q : Local.State machine) →
  (a : Local.Symbol machine) →
  Nat
fetchConcreteRuleWork machine q a =
  scanRuleWork machine q a (Local.rules machine)

fetchConcreteRuleWorkBound :
  (machine : Local.ConcreteTapeMachine) →
  (q : Local.State machine) →
  (a : Local.Symbol machine) →
  fetchConcreteRuleWork machine q a
  ≤ Canonical.listLength (Local.rules machine)
fetchConcreteRuleWorkBound machine q a =
  scanRuleWorkBound machine q a (Local.rules machine)

------------------------------------------------------------------------
-- MAX-CUT STATUS
--
-- PAID:
--   finite table is the existing ConcreteTapeMachine.rules;
--   successful fetch identifies an actual listed rule;
--   source/read matching is proved from the machine equality deciders;
--   sequential table-fetch work <= |rules|.
--
-- STILL OPEN:
--   turn the selected rule into an executable whole-tape step;
--   prove iteration agrees with Local.MachineStep witnesses;
--   encode arbitrary standard polynomial-time machines into this model with
--   polynomial overhead, and conversely;
--   discover an algorithm-independent SAT lower-bound obstruction.
------------------------------------------------------------------------
