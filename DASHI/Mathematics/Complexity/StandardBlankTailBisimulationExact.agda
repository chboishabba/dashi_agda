module DASHI.Mathematics.Complexity.StandardBlankTailBisimulationExact where

------------------------------------------------------------------------
-- IMPLICIT / EXPLICIT BLANK-TAIL BISIMULATION
--
-- Conventional split-tape semantics uses `[]` to denote an infinite blank tail.
-- Cook--Levin guarded rows materialise a finite number of those same blanks.
-- This owner quotients that representation choice without changing machine
-- control, scanned symbols, transitions or run length.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_; _,_; Σ)
open import Relation.Binary.PropositionalEquality using (sym; trans)

import Data.List.Base as L
import DASHI.Mathematics.Complexity.ConcreteTapeMachineLocalityExact as Local
import DASHI.Mathematics.Complexity.StandardSingleTapeMachineExact as Standard
import DASHI.Mathematics.Complexity.ConcreteTapeStandardRunExact as Run

------------------------------------------------------------------------
-- 1. Semantic equality of finite list representatives of an infinite blank tail.
------------------------------------------------------------------------

listAtBlankDefault :
  ∀ {Symbol : Set} →
  Symbol → Nat → List Symbol → Symbol
listAtBlankDefault blank zero [] = blank
listAtBlankDefault blank zero (x ∷ xs) = x
listAtBlankDefault blank (suc n) [] = blank
listAtBlankDefault blank (suc n) (x ∷ xs) =
  listAtBlankDefault blank n xs

ListBlankTailEq :
  ∀ {Symbol : Set} →
  Symbol → List Symbol → List Symbol → Set
ListBlankTailEq blank left right =
  (n : Nat) →
  listAtBlankDefault blank n left
  ≡ listAtBlankDefault blank n right

listBlankTailEqRefl :
  ∀ {Symbol : Set}
    (blank : Symbol)
    (xs : List Symbol) →
  ListBlankTailEq blank xs xs
listBlankTailEqRefl blank xs n = refl

listBlankTailEqSym :
  ∀ {Symbol : Set} {blank : Symbol} {xs ys : List Symbol} →
  ListBlankTailEq blank xs ys →
  ListBlankTailEq blank ys xs
listBlankTailEqSym eq n = sym (eq n)

consPreservesBlankTailEq :
  ∀ {Symbol : Set} {blank x : Symbol} {xs ys : List Symbol} →
  ListBlankTailEq blank xs ys →
  ListBlankTailEq blank (x ∷ xs) (x ∷ ys)
consPreservesBlankTailEq eq zero = refl
consPreservesBlankTailEq eq (suc n) = eq n

headsEqualFromBlankTailEq :
  ∀ {Symbol : Set} {blank x y : Symbol} {xs ys : List Symbol} →
  ListBlankTailEq blank (x ∷ xs) (y ∷ ys) →
  x ≡ y
headsEqualFromBlankTailEq eq = eq zero

tailsEqualFromBlankTailEq :
  ∀ {Symbol : Set} {blank x y : Symbol} {xs ys : List Symbol} →
  ListBlankTailEq blank (x ∷ xs) (y ∷ ys) →
  ListBlankTailEq blank xs ys
tailsEqualFromBlankTailEq eq n = eq (suc n)

emptyHeadEqual :
  ∀ {Symbol : Set} {blank y : Symbol} {ys : List Symbol} →
  ListBlankTailEq blank [] (y ∷ ys) →
  blank ≡ y
emptyHeadEqual eq = eq zero

emptyTailEqual :
  ∀ {Symbol : Set} {blank y : Symbol} {ys : List Symbol} →
  ListBlankTailEq blank [] (y ∷ ys) →
  ListBlankTailEq blank [] ys
emptyTailEqual eq n = eq (suc n)

headEmptyEqual :
  ∀ {Symbol : Set} {blank x : Symbol} {xs : List Symbol} →
  ListBlankTailEq blank (x ∷ xs) [] →
  x ≡ blank
headEmptyEqual eq = eq zero

tailEmptyEqual :
  ∀ {Symbol : Set} {blank x : Symbol} {xs : List Symbol} →
  ListBlankTailEq blank (x ∷ xs) [] →
  ListBlankTailEq blank xs []
tailEmptyEqual eq n = eq (suc n)

------------------------------------------------------------------------
-- 2. Configuration equivalence modulo explicit far-tail blanks.
------------------------------------------------------------------------

record ConfigurationBlankTailEq
    {State Symbol : Set}
    {machine : Standard.StandardSingleTapeMachine State Symbol}
    (left right : Standard.StandardConfiguration machine) : Set where
  field
    stateEq : Standard.state left ≡ Standard.state right
    scannedEq : Standard.scanned left ≡ Standard.scanned right
    leftEq :
      ListBlankTailEq
        (Standard.blank machine)
        (Standard.left left)
        (Standard.left right)
    rightEq :
      ListBlankTailEq
        (Standard.blank machine)
        (Standard.right left)
        (Standard.right right)

open ConfigurationBlankTailEq public

configurationBlankTailEqRefl :
  ∀ {State Symbol : Set}
    {machine : Standard.StandardSingleTapeMachine State Symbol}
    (configuration : Standard.StandardConfiguration machine) →
  ConfigurationBlankTailEq configuration configuration
configurationBlankTailEqRefl {machine = machine} configuration = record
  { stateEq = refl
  ; scannedEq = refl
  ; leftEq = listBlankTailEqRefl (Standard.blank machine) (Standard.left configuration)
  ; rightEq = listBlankTailEqRefl (Standard.blank machine) (Standard.right configuration)
  }

------------------------------------------------------------------------
-- 3. A selected transition preserves blank-tail equivalence.
------------------------------------------------------------------------

standardApplyTransitionPreservesBlankTailEq :
  ∀ {State Symbol : Set}
    (machine : Standard.StandardSingleTapeMachine State Symbol)
    {left right : Standard.StandardConfiguration machine} →
  ConfigurationBlankTailEq left right →
  (selected : Standard.StandardTransition State Symbol) →
  ConfigurationBlankTailEq
    (Standard.standardApplyTransition machine left selected)
    (Standard.standardApplyTransition machine right selected)
standardApplyTransitionPreservesBlankTailEq machine
    {left = Standard.standard-configuration leftTape leftState leftScanned leftRight}
    {right = Standard.standard-configuration rightTape rightState rightScanned rightRight}
    eq
    (Standard.standard-transition target write Local.stayPut) = record
  { stateEq = refl
  ; scannedEq = refl
  ; leftEq = leftEq eq
  ; rightEq = rightEq eq
  }
standardApplyTransitionPreservesBlankTailEq machine
    {left = Standard.standard-configuration [] leftState leftScanned leftRight}
    {right = Standard.standard-configuration [] rightState rightScanned rightRight}
    eq
    (Standard.standard-transition target write Local.moveLeft) = record
  { stateEq = refl
  ; scannedEq = refl
  ; leftEq = listBlankTailEqRefl (Standard.blank machine) []
  ; rightEq = consPreservesBlankTailEq (rightEq eq)
  }
standardApplyTransitionPreservesBlankTailEq machine
    {left = Standard.standard-configuration [] leftState leftScanned leftRight}
    {right = Standard.standard-configuration (r ∷ rs) rightState rightScanned rightRight}
    eq
    (Standard.standard-transition target write Local.moveLeft)
    rewrite sym (emptyHeadEqual (leftEq eq)) = record
  { stateEq = refl
  ; scannedEq = refl
  ; leftEq = emptyTailEqual (leftEq eq)
  ; rightEq = consPreservesBlankTailEq (rightEq eq)
  }
standardApplyTransitionPreservesBlankTailEq machine
    {left = Standard.standard-configuration (l ∷ ls) leftState leftScanned leftRight}
    {right = Standard.standard-configuration [] rightState rightScanned rightRight}
    eq
    (Standard.standard-transition target write Local.moveLeft)
    rewrite headEmptyEqual (leftEq eq) = record
  { stateEq = refl
  ; scannedEq = refl
  ; leftEq = tailEmptyEqual (leftEq eq)
  ; rightEq = consPreservesBlankTailEq (rightEq eq)
  }
standardApplyTransitionPreservesBlankTailEq machine
    {left = Standard.standard-configuration (l ∷ ls) leftState leftScanned leftRight}
    {right = Standard.standard-configuration (r ∷ rs) rightState rightScanned rightRight}
    eq
    (Standard.standard-transition target write Local.moveLeft)
    rewrite headsEqualFromBlankTailEq (leftEq eq) = record
  { stateEq = refl
  ; scannedEq = refl
  ; leftEq = tailsEqualFromBlankTailEq (leftEq eq)
  ; rightEq = consPreservesBlankTailEq (rightEq eq)
  }
standardApplyTransitionPreservesBlankTailEq machine
    {left = Standard.standard-configuration leftTape leftState leftScanned []}
    {right = Standard.standard-configuration rightTape rightState rightScanned []}
    eq
    (Standard.standard-transition target write Local.moveRight) = record
  { stateEq = refl
  ; scannedEq = refl
  ; leftEq = consPreservesBlankTailEq (leftEq eq)
  ; rightEq = listBlankTailEqRefl (Standard.blank machine) []
  }
standardApplyTransitionPreservesBlankTailEq machine
    {left = Standard.standard-configuration leftTape leftState leftScanned []}
    {right = Standard.standard-configuration rightTape rightState rightScanned (r ∷ rs)}
    eq
    (Standard.standard-transition target write Local.moveRight)
    rewrite sym (emptyHeadEqual (rightEq eq)) = record
  { stateEq = refl
  ; scannedEq = refl
  ; leftEq = consPreservesBlankTailEq (leftEq eq)
  ; rightEq = emptyTailEqual (rightEq eq)
  }
standardApplyTransitionPreservesBlankTailEq machine
    {left = Standard.standard-configuration leftTape leftState leftScanned (l ∷ ls)}
    {right = Standard.standard-configuration rightTape rightState rightScanned []}
    eq
    (Standard.standard-transition target write Local.moveRight)
    rewrite headEmptyEqual (rightEq eq) = record
  { stateEq = refl
  ; scannedEq = refl
  ; leftEq = consPreservesBlankTailEq (leftEq eq)
  ; rightEq = tailEmptyEqual (rightEq eq)
  }
standardApplyTransitionPreservesBlankTailEq machine
    {left = Standard.standard-configuration leftTape leftState leftScanned (l ∷ ls)}
    {right = Standard.standard-configuration rightTape rightState rightScanned (r ∷ rs)}
    eq
    (Standard.standard-transition target write Local.moveRight)
    rewrite headsEqualFromBlankTailEq (rightEq eq) = record
  { stateEq = refl
  ; scannedEq = refl
  ; leftEq = consPreservesBlankTailEq (leftEq eq)
  ; rightEq = tailsEqualFromBlankTailEq (rightEq eq)
  }

------------------------------------------------------------------------
-- 4. `standardNext` is a bisimulation on the quotient.
------------------------------------------------------------------------

justInjective : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
justInjective refl = refl

standardNextPreservesBlankTailEq :
  ∀ {State Symbol : Set}
    (machine : Standard.StandardSingleTapeMachine State Symbol)
    {left right nextLeft : Standard.StandardConfiguration machine} →
  ConfigurationBlankTailEq left right →
  Standard.standardNext machine left ≡ just nextLeft →
  Σ (Standard.StandardConfiguration machine) λ nextRight →
    (Standard.standardNext machine right ≡ just nextRight)
    × ConfigurationBlankTailEq nextLeft nextRight
standardNextPreservesBlankTailEq machine
    {left = left} {right = right} {nextLeft = nextLeft}
    eq edge
  with stateEq eq | scannedEq eq
... | refl | refl
  with Standard.transition machine (Standard.state left) (Standard.scanned left)
... | nothing with edge
... | ()
... | just selected
  with justInjective edge
... | refl =
  Standard.standardApplyTransition machine right selected
  , refl
  , standardApplyTransitionPreservesBlankTailEq machine eq selected

------------------------------------------------------------------------
-- 5. Exact-run transport preserves the literal number of steps.
------------------------------------------------------------------------

transportExactRunAcrossBlankTailEq :
  ∀ {State Symbol : Set}
    {machine : Standard.StandardSingleTapeMachine State Symbol}
    {steps : Nat}
    {leftStart rightStart leftFinish : Standard.StandardConfiguration machine} →
  ConfigurationBlankTailEq leftStart rightStart →
  Run.StandardExactRun machine steps leftStart leftFinish →
  Σ (Standard.StandardConfiguration machine) λ rightFinish →
    Run.StandardExactRun machine steps rightStart rightFinish
    × ConfigurationBlankTailEq leftFinish rightFinish
transportExactRunAcrossBlankTailEq startEq Run.standardRunDone =
  _ , Run.standardRunDone , startEq
transportExactRunAcrossBlankTailEq startEq
    (Run.standardRunStep edge rest)
  with standardNextPreservesBlankTailEq _ startEq edge
... | nextRight , rightEdge , nextEq
  with transportExactRunAcrossBlankTailEq nextEq rest
... | finishRight , rightRest , finishEq =
  finishRight
  , Run.standardRunStep rightEdge rightRest
  , finishEq

------------------------------------------------------------------------
-- 6. Source-level boundary receipt.
------------------------------------------------------------------------

record BlankTailBisimulationBoundary : Set where
  constructor blank-tail-bisimulation-boundary
  field
    implicitAndExplicitBlankTailsIdentified : Bool
    selectedTransitionPreservesEquivalence : Bool
    standardNextPreservesEquivalence : Bool
    exactRunLengthPreserved : Bool
    machineStatePreserved : Bool
    cookPaddingChoosesRuntime : Bool

blankTailBisimulationBoundary : BlankTailBisimulationBoundary
blankTailBisimulationBoundary =
  blank-tail-bisimulation-boundary
    true true true true true false

------------------------------------------------------------------------
-- CONSEQUENCE
--
-- A finite explicit blank margin is now a representation refinement of the
-- ordinary split-tape semantics with implicit blank tails.  Transport preserves
-- the exact number of machine steps and control state.  The remaining guarded
-- receipt payment is therefore only the concrete theorem that the canonical
-- input and `guardedStandardStart(input,T)` are related by this equivalence.
------------------------------------------------------------------------


------------------------------------------------------------------------
-- §48: exact read-only scan/rewind tape geometry on the actual split
-- tape. Changing finite control is explicit; a scan across implicit
-- blank may materialize one blank, which is not a different tape.
------------------------------------------------------------------------

restate :
  ∀ {State Symbol : Set}
    {m : Standard.StandardSingleTapeMachine State Symbol} →
  State → Standard.StandardConfiguration m →
  Standard.StandardConfiguration m
restate q (Standard.standard-configuration ls _ a rs) =
  Standard.standard-configuration ls q a rs

readOnlyRight :
  ∀ {State Symbol : Set}
    (m : Standard.StandardSingleTapeMachine State Symbol) →
  State → Standard.StandardConfiguration m →
  Standard.StandardConfiguration m
readOnlyRight m q c = Standard.standardApplyTransition m c
  (Standard.standard-transition q (Standard.scanned c) Local.moveRight)

readOnlyLeft :
  ∀ {State Symbol : Set}
    (m : Standard.StandardSingleTapeMachine State Symbol) →
  State → Standard.StandardConfiguration m →
  Standard.StandardConfiguration m
readOnlyLeft m q c = Standard.standardApplyTransition m c
  (Standard.standard-transition q (Standard.scanned c) Local.moveLeft)

readRightLeft :
  ∀ {State Symbol : Set}
    (m : Standard.StandardSingleTapeMachine State Symbol)
    (q r : State) (c : Standard.StandardConfiguration m) →
  ConfigurationBlankTailEq
    (readOnlyLeft m r (readOnlyRight m q c)) (restate r c)
readRightLeft m q r (Standard.standard-configuration ls s a []) = record
  { stateEq = refl ; scannedEq = refl
  ; leftEq = listBlankTailEqRefl (Standard.blank m) ls
  ; rightEq = blankSingleton
  }
  where
    blankSingleton : ListBlankTailEq (Standard.blank m)
      (Standard.blank m ∷ []) []
    blankSingleton zero = refl
    blankSingleton (suc i) = refl
readRightLeft m q r (Standard.standard-configuration ls s a (b ∷ bs)) =
  configurationBlankTailEqRefl (Standard.standard-configuration ls r a (b ∷ bs))

readLeftRight :
  ∀ {State Symbol : Set}
    (m : Standard.StandardSingleTapeMachine State Symbol)
    (q r : State) (c : Standard.StandardConfiguration m) →
  ConfigurationBlankTailEq
    (readOnlyRight m r (readOnlyLeft m q c)) (restate r c)
readLeftRight m q r (Standard.standard-configuration [] s a rs) = record
  { stateEq = refl ; scannedEq = refl
  ; leftEq = blankSingleton
  ; rightEq = listBlankTailEqRefl (Standard.blank m) rs
  }
  where
    blankSingleton : ListBlankTailEq (Standard.blank m)
      (Standard.blank m ∷ []) []
    blankSingleton zero = refl
    blankSingleton (suc i) = refl
readLeftRight m q r (Standard.standard-configuration (b ∷ bs) s a rs) =
  configurationBlankTailEqRefl (Standard.standard-configuration (b ∷ bs) r a rs)

-- Same literal move and tape observation when represented by different
-- explicit blank tails.
readOnlyLeftCongruence :
  ∀ {State Symbol : Set}
    (m : Standard.StandardSingleTapeMachine State Symbol)
    (q : State) {c d : Standard.StandardConfiguration m} →
  ConfigurationBlankTailEq c d →
  ConfigurationBlankTailEq (readOnlyLeft m q c) (readOnlyLeft m q d)
readOnlyLeftCongruence m q {c} {d} eq
  with scannedEq eq
... | refl = standardApplyTransitionPreservesBlankTailEq m eq
  (Standard.standard-transition q (Standard.scanned c) Local.moveLeft)

readOnlyRightCongruence :
  ∀ {State Symbol : Set}
    (m : Standard.StandardSingleTapeMachine State Symbol)
    (q : State) {c d : Standard.StandardConfiguration m} →
  ConfigurationBlankTailEq c d →
  ConfigurationBlankTailEq (readOnlyRight m q c) (readOnlyRight m q d)
readOnlyRightCongruence m q {c} {d} eq
  with scannedEq eq
... | refl = standardApplyTransitionPreservesBlankTailEq m eq
  (Standard.standard-transition q (Standard.scanned c) Local.moveRight)


------------------------------------------------------------------------
-- §49: arbitrary-length read-only scan and reverse scan. This is the
-- physical tape weld for patch compare/reset; the actual finite
-- controller still has to supply its phase transition receipts.
------------------------------------------------------------------------

configurationBlankTailEqTrans :
  ∀ {State Symbol : Set}
    {m : Standard.StandardSingleTapeMachine State Symbol}
    {a b c : Standard.StandardConfiguration m} →
  ConfigurationBlankTailEq a b →
  ConfigurationBlankTailEq b c →
  ConfigurationBlankTailEq a c
configurationBlankTailEqTrans e f = record
  { stateEq = trans (stateEq e) (stateEq f)
  ; scannedEq = trans (scannedEq e) (scannedEq f)
  ; leftEq = λ i → trans (leftEq e i) (leftEq f i)
  ; rightEq = λ i → trans (rightEq e i) (rightEq f i)
  }

readOnlyLeftRestate :
  ∀ {State Symbol : Set}
    (m : Standard.StandardSingleTapeMachine State Symbol)
    (q r : State) (c : Standard.StandardConfiguration m) →
  readOnlyLeft m r (restate q c) ≡ readOnlyLeft m r c
readOnlyLeftRestate m q r (Standard.standard-configuration [] s a rs) = refl
readOnlyLeftRestate m q r (Standard.standard-configuration (b ∷ bs) s a rs) = refl

scanRight :
  ∀ {State Symbol : Set}
    (m : Standard.StandardSingleTapeMachine State Symbol) →
  State → Nat → Standard.StandardConfiguration m →
  Standard.StandardConfiguration m
scanRight m q zero c = restate q c
scanRight m q (suc k) c = scanRight m q k (readOnlyRight m q c)

rewindLeft :
  ∀ {State Symbol : Set}
    (m : Standard.StandardSingleTapeMachine State Symbol) →
  State → Nat → Standard.StandardConfiguration m →
  Standard.StandardConfiguration m
rewindLeft m r zero c = restate r c
rewindLeft m r (suc k) c = readOnlyLeft m r (rewindLeft m r k c)

scanRewindPhysical :
  ∀ {State Symbol : Set}
    (m : Standard.StandardSingleTapeMachine State Symbol)
    (q r : State) (k : Nat) (c : Standard.StandardConfiguration m) →
  ConfigurationBlankTailEq
    (rewindLeft m r k (scanRight m q k c)) (restate r c)
scanRewindPhysical m q r zero (Standard.standard-configuration ls s a rs) =
  configurationBlankTailEqRefl (Standard.standard-configuration ls r a rs)
scanRewindPhysical m q r (suc k) c =
  configurationBlankTailEqTrans
    (readOnlyLeftCongruence m r
      (scanRewindPhysical m q r k (readOnlyRight m q c)))
    restore
  where
    restore : ConfigurationBlankTailEq
      (readOnlyLeft m r (restate r (readOnlyRight m q c))) (restate r c)
    restore rewrite readOnlyLeftRestate m r r (readOnlyRight m q c) =
      readRightLeft m q r c


------------------------------------------------------------------------
-- §50: the physical write-right, delimiter-write, rewind geometry.
-- Unlike read-only scan/rewind, this changes precisely the output prefix.
-- The actual finite controller supplies its varying phase-state labels;
-- the tape geometry here uses only the selected standard transitions.
------------------------------------------------------------------------

dropWritten : ∀ {Symbol : Set} → List Symbol → List Symbol → List Symbol
dropWritten [] rs = rs
dropWritten (b ∷ bs) [] = dropWritten bs []
dropWritten (b ∷ bs) (r ∷ rs) = dropWritten bs rs

writeRewind :
  ∀ {State Symbol : Set}
    (m : Standard.StandardSingleTapeMachine State Symbol) →
  State → State → List Symbol → Standard.StandardConfiguration m →
  Standard.StandardConfiguration m
writeRewind m q r [] c =
  Standard.standardApplyTransition m c
    (Standard.standard-transition r (Standard.blank m) Local.stayPut)
writeRewind m q r (b ∷ bs) c =
  readOnlyLeft m r
    (writeRewind m q r bs
      (Standard.standardApplyTransition m c
        (Standard.standard-transition q b Local.moveRight)))

writtenConfig :
  ∀ {State Symbol : Set}
    (m : Standard.StandardSingleTapeMachine State Symbol) →
  State → List Symbol → Standard.StandardConfiguration m →
  Standard.StandardConfiguration m
writtenConfig m r [] (Standard.standard-configuration ls s a rs) =
  Standard.standard-configuration ls r (Standard.blank m) rs
writtenConfig m r (b ∷ bs) (Standard.standard-configuration ls s a rs) =
  Standard.standard-configuration ls r b
    (L._++_ bs (Standard.blank m ∷ dropWritten (b ∷ bs) rs))

writeRewindPhysical :
  ∀ {State Symbol : Set}
    (m : Standard.StandardSingleTapeMachine State Symbol)
    (q r : State) (bs : List Symbol) (c : Standard.StandardConfiguration m) →
  writeRewind m q r bs c ≡ writtenConfig m r bs c
writeRewindPhysical m q r [] (Standard.standard-configuration ls s a rs) = refl
writeRewindPhysical m q r (b ∷ []) (Standard.standard-configuration ls s a []) = refl
writeRewindPhysical m q r (b ∷ []) (Standard.standard-configuration ls s a (x ∷ xs)) = refl
writeRewindPhysical m q r (b ∷ d ∷ ds) (Standard.standard-configuration ls s a [])
  rewrite writeRewindPhysical m q r (d ∷ ds)
    (Standard.standard-configuration (b ∷ ls) q (Standard.blank m) []) = refl
writeRewindPhysical m q r (b ∷ d ∷ ds) (Standard.standard-configuration ls s a (x ∷ xs))
  rewrite writeRewindPhysical m q r (d ∷ ds)
    (Standard.standard-configuration (b ∷ ls) q x xs) = refl

-- Exact geometry of the finite output, including a stale suffix.
writtenPrefix :
  ∀ {State Symbol : Set}
    (m : Standard.StandardSingleTapeMachine State Symbol)
    (r : State) (bs : List Symbol) (c : Standard.StandardConfiguration m) →
  (Standard.scanned (writtenConfig m r bs c) ∷
    Standard.right (writtenConfig m r bs c)) ≡
  L._++_ bs (Standard.blank m ∷ dropWritten bs (Standard.right c))
writtenPrefix m r [] (Standard.standard-configuration ls s a rs) = refl
writtenPrefix m r (b ∷ bs) (Standard.standard-configuration ls s a rs) = refl
