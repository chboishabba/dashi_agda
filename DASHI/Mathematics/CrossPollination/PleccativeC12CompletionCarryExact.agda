module DASHI.Mathematics.CrossPollination.PleccativeC12CompletionCarryExact where

-- Johl Brown / DASHI: reuse the actual C12 CRT chart and 5x2
-- completion codec. Classical CRT and permutation square obstruction
-- remain prior art. This is a finite label chart, not a Monster action.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; trans)
open import Data.Product using (_×_; _,_)
import DASHI.Biology.NonaryCompletionPhaseQuotientExact as C
import DASHI.Music.MusicalFifthAtomicChargeTransportExact as M
import DASHI.Foundations.P13UnitGroupC12Witness as P
import DASHI.Physics.Chemistry.AtomicPeriodicTable369MagneticC3PhysicalRealizationExact as A

-- high bit is the existing complement orientation; low bit is the
-- retained quarter-turn carry. Unlike reduction mod 2, the high bit
-- detects the half-turn but is not a group homomorphism.
splitQuarter : M.Quarter → C.BinaryPhase × C.BinaryPhase
splitQuarter M.q0 = C.directPhase , C.directPhase
splitQuarter M.q1 = C.directPhase , C.counterPhase
splitQuarter M.q2 = C.counterPhase , C.directPhase
splitQuarter M.q3 = C.counterPhase , C.counterPhase

joinQuarter : C.BinaryPhase × C.BinaryPhase → M.Quarter
joinQuarter (C.directPhase , C.directPhase) = M.q0
joinQuarter (C.directPhase , C.counterPhase) = M.q1
joinQuarter (C.counterPhase , C.directPhase) = M.q2
joinQuarter (C.counterPhase , C.counterPhase) = M.q3

joinSplitQuarter : ∀ q → joinQuarter (splitQuarter q) ≡ q
joinSplitQuarter M.q0 = refl
joinSplitQuarter M.q1 = refl
joinSplitQuarter M.q2 = refl
joinSplitQuarter M.q3 = refl

splitJoinQuarter : ∀ p → splitQuarter (joinQuarter p) ≡ p
splitJoinQuarter (C.directPhase , C.directPhase) = refl
splitJoinQuarter (C.directPhase , C.counterPhase) = refl
splitJoinQuarter (C.counterPhase , C.directPhase) = refl
splitJoinQuarter (C.counterPhase , C.counterPhase) = refl

packQuarter : M.Quarter × C.ComplementMode5 →
  C.DecimalCompletionState × C.BinaryPhase
packQuarter (q , m) with splitQuarter q
... | (h , l) = C.decodeModePhase (m , h) , l

unpackQuarter : C.DecimalCompletionState × C.BinaryPhase →
  M.Quarter × C.ComplementMode5
unpackQuarter (d , l) with C.encodeModePhase d
... | (m , h) = joinQuarter (h , l) , m

unpackPackQuarter : ∀ x → unpackQuarter (packQuarter x) ≡ x
unpackPackQuarter (M.q0 , C.mode09) = refl
unpackPackQuarter (M.q0 , C.mode18) = refl
unpackPackQuarter (M.q0 , C.mode27) = refl
unpackPackQuarter (M.q0 , C.mode36) = refl
unpackPackQuarter (M.q0 , C.mode45) = refl
unpackPackQuarter (M.q1 , C.mode09) = refl
unpackPackQuarter (M.q1 , C.mode18) = refl
unpackPackQuarter (M.q1 , C.mode27) = refl
unpackPackQuarter (M.q1 , C.mode36) = refl
unpackPackQuarter (M.q1 , C.mode45) = refl
unpackPackQuarter (M.q2 , C.mode09) = refl
unpackPackQuarter (M.q2 , C.mode18) = refl
unpackPackQuarter (M.q2 , C.mode27) = refl
unpackPackQuarter (M.q2 , C.mode36) = refl
unpackPackQuarter (M.q2 , C.mode45) = refl
unpackPackQuarter (M.q3 , C.mode09) = refl
unpackPackQuarter (M.q3 , C.mode18) = refl
unpackPackQuarter (M.q3 , C.mode27) = refl
unpackPackQuarter (M.q3 , C.mode36) = refl
unpackPackQuarter (M.q3 , C.mode45) = refl

packUnpackQuarter : ∀ x → packQuarter (unpackQuarter x) ≡ x
packUnpackQuarter (C.d0 , C.directPhase) = refl
packUnpackQuarter (C.d0 , C.counterPhase) = refl
packUnpackQuarter (C.d1 , C.directPhase) = refl
packUnpackQuarter (C.d1 , C.counterPhase) = refl
packUnpackQuarter (C.d2 , C.directPhase) = refl
packUnpackQuarter (C.d2 , C.counterPhase) = refl
packUnpackQuarter (C.d3 , C.directPhase) = refl
packUnpackQuarter (C.d3 , C.counterPhase) = refl
packUnpackQuarter (C.d4 , C.directPhase) = refl
packUnpackQuarter (C.d4 , C.counterPhase) = refl
packUnpackQuarter (C.d5 , C.directPhase) = refl
packUnpackQuarter (C.d5 , C.counterPhase) = refl
packUnpackQuarter (C.d6 , C.directPhase) = refl
packUnpackQuarter (C.d6 , C.counterPhase) = refl
packUnpackQuarter (C.d7 , C.directPhase) = refl
packUnpackQuarter (C.d7 , C.counterPhase) = refl
packUnpackQuarter (C.d8 , C.directPhase) = refl
packUnpackQuarter (C.d8 , C.counterPhase) = refl
packUnpackQuarter (C.j9 , C.directPhase) = refl
packUnpackQuarter (C.j9 , C.counterPhase) = refl

-- Exact carry rule for the original inverse-quarter step.
borrowStep : C.BinaryPhase × C.BinaryPhase →
  C.BinaryPhase × C.BinaryPhase
borrowStep (h , C.directPhase) = C.flipBinaryPhase h , C.counterPhase
borrowStep (h , C.counterPhase) = h , C.directPhase

quarterBorrow : ∀ q →
  splitQuarter (M.quarterPrev q) ≡ borrowStep (splitQuarter q)
quarterBorrow M.q0 = refl
quarterBorrow M.q1 = refl
quarterBorrow M.q2 = refl
quarterBorrow M.q3 = refl

halfTurnComplement : ∀ q m →
  packQuarter (M.quarterPrev (M.quarterPrev q) , m) ≡
  let (d , l) = packQuarter (q , m)
  in C.complementState d , l
halfTurnComplement M.q0 C.mode09 = refl
halfTurnComplement M.q0 C.mode18 = refl
halfTurnComplement M.q0 C.mode27 = refl
halfTurnComplement M.q0 C.mode36 = refl
halfTurnComplement M.q0 C.mode45 = refl
halfTurnComplement M.q1 C.mode09 = refl
halfTurnComplement M.q1 C.mode18 = refl
halfTurnComplement M.q1 C.mode27 = refl
halfTurnComplement M.q1 C.mode36 = refl
halfTurnComplement M.q1 C.mode45 = refl
halfTurnComplement M.q2 C.mode09 = refl
halfTurnComplement M.q2 C.mode18 = refl
halfTurnComplement M.q2 C.mode27 = refl
halfTurnComplement M.q2 C.mode36 = refl
halfTurnComplement M.q2 C.mode45 = refl
halfTurnComplement M.q3 C.mode09 = refl
halfTurnComplement M.q3 C.mode18 = refl
halfTurnComplement M.q3 C.mode27 = refl
halfTurnComplement M.q3 C.mode36 = refl
halfTurnComplement M.q3 C.mode45 = refl

-- Reallocate C12 x 5 into C3 x (10 x 2) using the ORIGINAL pitch
-- CRT and quarter/completion equivalence.
reallocate : M.Pitch × C.ComplementMode5 →
  A.MagneticState × (C.DecimalCompletionState × C.BinaryPhase)
reallocate (p , m) with M.crt p
... | (a , q) = a , packQuarter (q , m)

reopen : A.MagneticState × (C.DecimalCompletionState × C.BinaryPhase) →
  M.Pitch × C.ComplementMode5
reopen (a , x) with unpackQuarter x
... | (q , m) = M.uncrt (a , q) , m

-- Explicit finite proofs, reducing the actual source tables.
reopenReallocate : ∀ x → reopen (reallocate x) ≡ x
reopenReallocate (P.p13-unit0 , C.mode09) = refl
reopenReallocate (P.p13-unit0 , C.mode18) = refl
reopenReallocate (P.p13-unit0 , C.mode27) = refl
reopenReallocate (P.p13-unit0 , C.mode36) = refl
reopenReallocate (P.p13-unit0 , C.mode45) = refl
reopenReallocate (P.p13-unit1 , C.mode09) = refl
reopenReallocate (P.p13-unit1 , C.mode18) = refl
reopenReallocate (P.p13-unit1 , C.mode27) = refl
reopenReallocate (P.p13-unit1 , C.mode36) = refl
reopenReallocate (P.p13-unit1 , C.mode45) = refl
reopenReallocate (P.p13-unit2 , C.mode09) = refl
reopenReallocate (P.p13-unit2 , C.mode18) = refl
reopenReallocate (P.p13-unit2 , C.mode27) = refl
reopenReallocate (P.p13-unit2 , C.mode36) = refl
reopenReallocate (P.p13-unit2 , C.mode45) = refl
reopenReallocate (P.p13-unit3 , C.mode09) = refl
reopenReallocate (P.p13-unit3 , C.mode18) = refl
reopenReallocate (P.p13-unit3 , C.mode27) = refl
reopenReallocate (P.p13-unit3 , C.mode36) = refl
reopenReallocate (P.p13-unit3 , C.mode45) = refl
reopenReallocate (P.p13-unit4 , C.mode09) = refl
reopenReallocate (P.p13-unit4 , C.mode18) = refl
reopenReallocate (P.p13-unit4 , C.mode27) = refl
reopenReallocate (P.p13-unit4 , C.mode36) = refl
reopenReallocate (P.p13-unit4 , C.mode45) = refl
reopenReallocate (P.p13-unit5 , C.mode09) = refl
reopenReallocate (P.p13-unit5 , C.mode18) = refl
reopenReallocate (P.p13-unit5 , C.mode27) = refl
reopenReallocate (P.p13-unit5 , C.mode36) = refl
reopenReallocate (P.p13-unit5 , C.mode45) = refl
reopenReallocate (P.p13-unit6 , C.mode09) = refl
reopenReallocate (P.p13-unit6 , C.mode18) = refl
reopenReallocate (P.p13-unit6 , C.mode27) = refl
reopenReallocate (P.p13-unit6 , C.mode36) = refl
reopenReallocate (P.p13-unit6 , C.mode45) = refl
reopenReallocate (P.p13-unit7 , C.mode09) = refl
reopenReallocate (P.p13-unit7 , C.mode18) = refl
reopenReallocate (P.p13-unit7 , C.mode27) = refl
reopenReallocate (P.p13-unit7 , C.mode36) = refl
reopenReallocate (P.p13-unit7 , C.mode45) = refl
reopenReallocate (P.p13-unit8 , C.mode09) = refl
reopenReallocate (P.p13-unit8 , C.mode18) = refl
reopenReallocate (P.p13-unit8 , C.mode27) = refl
reopenReallocate (P.p13-unit8 , C.mode36) = refl
reopenReallocate (P.p13-unit8 , C.mode45) = refl
reopenReallocate (P.p13-unit9 , C.mode09) = refl
reopenReallocate (P.p13-unit9 , C.mode18) = refl
reopenReallocate (P.p13-unit9 , C.mode27) = refl
reopenReallocate (P.p13-unit9 , C.mode36) = refl
reopenReallocate (P.p13-unit9 , C.mode45) = refl
reopenReallocate (P.p13-unit10 , C.mode09) = refl
reopenReallocate (P.p13-unit10 , C.mode18) = refl
reopenReallocate (P.p13-unit10 , C.mode27) = refl
reopenReallocate (P.p13-unit10 , C.mode36) = refl
reopenReallocate (P.p13-unit10 , C.mode45) = refl
reopenReallocate (P.p13-unit11 , C.mode09) = refl
reopenReallocate (P.p13-unit11 , C.mode18) = refl
reopenReallocate (P.p13-unit11 , C.mode27) = refl
reopenReallocate (P.p13-unit11 , C.mode36) = refl
reopenReallocate (P.p13-unit11 , C.mode45) = refl

reallocateReopen : ∀ x → reallocate (reopen x) ≡ x
reallocateReopen (A.mZero , (C.d0 , C.directPhase)) = refl
reallocateReopen (A.mZero , (C.d0 , C.counterPhase)) = refl
reallocateReopen (A.mZero , (C.d1 , C.directPhase)) = refl
reallocateReopen (A.mZero , (C.d1 , C.counterPhase)) = refl
reallocateReopen (A.mZero , (C.d2 , C.directPhase)) = refl
reallocateReopen (A.mZero , (C.d2 , C.counterPhase)) = refl
reallocateReopen (A.mZero , (C.d3 , C.directPhase)) = refl
reallocateReopen (A.mZero , (C.d3 , C.counterPhase)) = refl
reallocateReopen (A.mZero , (C.d4 , C.directPhase)) = refl
reallocateReopen (A.mZero , (C.d4 , C.counterPhase)) = refl
reallocateReopen (A.mZero , (C.d5 , C.directPhase)) = refl
reallocateReopen (A.mZero , (C.d5 , C.counterPhase)) = refl
reallocateReopen (A.mZero , (C.d6 , C.directPhase)) = refl
reallocateReopen (A.mZero , (C.d6 , C.counterPhase)) = refl
reallocateReopen (A.mZero , (C.d7 , C.directPhase)) = refl
reallocateReopen (A.mZero , (C.d7 , C.counterPhase)) = refl
reallocateReopen (A.mZero , (C.d8 , C.directPhase)) = refl
reallocateReopen (A.mZero , (C.d8 , C.counterPhase)) = refl
reallocateReopen (A.mZero , (C.j9 , C.directPhase)) = refl
reallocateReopen (A.mZero , (C.j9 , C.counterPhase)) = refl
reallocateReopen (A.mPosOne , (C.d0 , C.directPhase)) = refl
reallocateReopen (A.mPosOne , (C.d0 , C.counterPhase)) = refl
reallocateReopen (A.mPosOne , (C.d1 , C.directPhase)) = refl
reallocateReopen (A.mPosOne , (C.d1 , C.counterPhase)) = refl
reallocateReopen (A.mPosOne , (C.d2 , C.directPhase)) = refl
reallocateReopen (A.mPosOne , (C.d2 , C.counterPhase)) = refl
reallocateReopen (A.mPosOne , (C.d3 , C.directPhase)) = refl
reallocateReopen (A.mPosOne , (C.d3 , C.counterPhase)) = refl
reallocateReopen (A.mPosOne , (C.d4 , C.directPhase)) = refl
reallocateReopen (A.mPosOne , (C.d4 , C.counterPhase)) = refl
reallocateReopen (A.mPosOne , (C.d5 , C.directPhase)) = refl
reallocateReopen (A.mPosOne , (C.d5 , C.counterPhase)) = refl
reallocateReopen (A.mPosOne , (C.d6 , C.directPhase)) = refl
reallocateReopen (A.mPosOne , (C.d6 , C.counterPhase)) = refl
reallocateReopen (A.mPosOne , (C.d7 , C.directPhase)) = refl
reallocateReopen (A.mPosOne , (C.d7 , C.counterPhase)) = refl
reallocateReopen (A.mPosOne , (C.d8 , C.directPhase)) = refl
reallocateReopen (A.mPosOne , (C.d8 , C.counterPhase)) = refl
reallocateReopen (A.mPosOne , (C.j9 , C.directPhase)) = refl
reallocateReopen (A.mPosOne , (C.j9 , C.counterPhase)) = refl
reallocateReopen (A.mNegOne , (C.d0 , C.directPhase)) = refl
reallocateReopen (A.mNegOne , (C.d0 , C.counterPhase)) = refl
reallocateReopen (A.mNegOne , (C.d1 , C.directPhase)) = refl
reallocateReopen (A.mNegOne , (C.d1 , C.counterPhase)) = refl
reallocateReopen (A.mNegOne , (C.d2 , C.directPhase)) = refl
reallocateReopen (A.mNegOne , (C.d2 , C.counterPhase)) = refl
reallocateReopen (A.mNegOne , (C.d3 , C.directPhase)) = refl
reallocateReopen (A.mNegOne , (C.d3 , C.counterPhase)) = refl
reallocateReopen (A.mNegOne , (C.d4 , C.directPhase)) = refl
reallocateReopen (A.mNegOne , (C.d4 , C.counterPhase)) = refl
reallocateReopen (A.mNegOne , (C.d5 , C.directPhase)) = refl
reallocateReopen (A.mNegOne , (C.d5 , C.counterPhase)) = refl
reallocateReopen (A.mNegOne , (C.d6 , C.directPhase)) = refl
reallocateReopen (A.mNegOne , (C.d6 , C.counterPhase)) = refl
reallocateReopen (A.mNegOne , (C.d7 , C.directPhase)) = refl
reallocateReopen (A.mNegOne , (C.d7 , C.counterPhase)) = refl
reallocateReopen (A.mNegOne , (C.d8 , C.directPhase)) = refl
reallocateReopen (A.mNegOne , (C.d8 , C.counterPhase)) = refl
reallocateReopen (A.mNegOne , (C.j9 , C.directPhase)) = refl
reallocateReopen (A.mNegOne , (C.j9 , C.counterPhase)) = refl
