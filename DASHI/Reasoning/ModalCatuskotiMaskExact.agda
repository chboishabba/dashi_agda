module DASHI.Reasoning.ModalCatuskotiMaskExact where

-- Finite sufficient statistic for the fixed-valuation modal consumer.
-- Retain source evidence and world witnesses separately; not a full history codec.
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Empty using (⊥)
import DASHI.Algebra.TetralemmaBridge as T
import DASHI.Algebra.DisagreementFourViewBoundary as Four
import DASHI.Algebra.ClaimIndexedEvidencePolarityExact as Evidence
import DASHI.Core.IntersectionalNonFactorability as INF

infixr 5 _or_
_or_ : Bool → Bool → Bool
true or _ = true
false or b = b

infixr 6 _and_
_and_ : Bool → Bool → Bool
true and b = b
false and _ = false

notB : Bool → Bool
notB true = false
notB false = true

record Mask : Set where
  constructor mask
  field
    t f b n : Bool

empty : Mask
empty = mask false false false false

mark : T.TetralemmaPosition → Mask → Mask
mark T.affirmation (mask a b c d) = mask true b c d
mark T.negation (mask a b c d) = mask a true c d
mark T.both (mask a b c d) = mask a b true d
mark T.neither (mask a b c d) = mask a b c true

has : T.TetralemmaPosition → Mask → Bool
has T.affirmation (mask a b c d) = a
has T.negation (mask a b c d) = b
has T.both (mask a b c d) = c
has T.neither (mask a b c d) = d

eqPosition : T.TetralemmaPosition → T.TetralemmaPosition → Bool
eqPosition T.affirmation T.affirmation = true
eqPosition T.affirmation T.negation = false
eqPosition T.affirmation T.both = false
eqPosition T.affirmation T.neither = false
eqPosition T.negation T.affirmation = false
eqPosition T.negation T.negation = true
eqPosition T.negation T.both = false
eqPosition T.negation T.neither = false
eqPosition T.both T.affirmation = false
eqPosition T.both T.negation = false
eqPosition T.both T.both = true
eqPosition T.both T.neither = false
eqPosition T.neither T.affirmation = false
eqPosition T.neither T.negation = false
eqPosition T.neither T.both = false
eqPosition T.neither T.neither = true

summarize : List T.TetralemmaPosition → Mask
summarize [] = empty
summarize (x ∷ xs) = mark x (summarize xs)

occurs : T.TetralemmaPosition → List T.TetralemmaPosition → Bool
occurs x [] = false
occurs x (y ∷ ys) = eqPosition x y or occurs x ys

hasMark : (x y : T.TetralemmaPosition) (m : Mask) →
  has x (mark y m) ≡ (eqPosition x y or has x m)
hasMark T.affirmation T.affirmation (mask a b c d) = refl
hasMark T.affirmation T.negation (mask a b c d) = refl
hasMark T.affirmation T.both (mask a b c d) = refl
hasMark T.affirmation T.neither (mask a b c d) = refl
hasMark T.negation T.affirmation (mask a b c d) = refl
hasMark T.negation T.negation (mask a b c d) = refl
hasMark T.negation T.both (mask a b c d) = refl
hasMark T.negation T.neither (mask a b c d) = refl
hasMark T.both T.affirmation (mask a b c d) = refl
hasMark T.both T.negation (mask a b c d) = refl
hasMark T.both T.both (mask a b c d) = refl
hasMark T.both T.neither (mask a b c d) = refl
hasMark T.neither T.affirmation (mask a b c d) = refl
hasMark T.neither T.negation (mask a b c d) = refl
hasMark T.neither T.both (mask a b c d) = refl
hasMark T.neither T.neither (mask a b c d) = refl

lookupExact : (x : T.TetralemmaPosition) (xs : List T.TetralemmaPosition) →
  has x (summarize xs) ≡ occurs x xs
lookupExact T.affirmation [] = refl
lookupExact T.negation [] = refl
lookupExact T.both [] = refl
lookupExact T.neither [] = refl
lookupExact x (y ∷ ys) rewrite hasMark x y (summarize ys) | lookupExact x ys = refl

other : T.TetralemmaPosition → Mask → Bool
other T.affirmation (mask a b c d) = b or c or d
other T.negation (mask a b c d) = a or c or d
other T.both (mask a b c d) = a or b or d
other T.neither (mask a b c d) = a or b or c

otherList : T.TetralemmaPosition → List T.TetralemmaPosition → Bool
otherList x [] = false
otherList x (y ∷ ys) = notB (eqPosition x y) or otherList x ys

otherAfterMark : (x y : T.TetralemmaPosition) (m : Mask) →
  other x (mark y m) ≡ (notB (eqPosition x y) or other x m)
otherAfterMark T.affirmation T.affirmation (mask a b c d) = refl
otherAfterMark T.affirmation T.negation (mask a b c d) = refl
otherAfterMark T.affirmation T.both (mask a false c d) = refl
otherAfterMark T.affirmation T.both (mask a true c d) = refl
otherAfterMark T.affirmation T.neither (mask a false false d) = refl
otherAfterMark T.affirmation T.neither (mask a true false d) = refl
otherAfterMark T.affirmation T.neither (mask a false true d) = refl
otherAfterMark T.affirmation T.neither (mask a true true d) = refl
otherAfterMark T.negation T.affirmation (mask a b c d) = refl
otherAfterMark T.negation T.negation (mask a b c d) = refl
otherAfterMark T.negation T.both (mask false b c d) = refl
otherAfterMark T.negation T.both (mask true b c d) = refl
otherAfterMark T.negation T.neither (mask false b false d) = refl
otherAfterMark T.negation T.neither (mask true b false d) = refl
otherAfterMark T.negation T.neither (mask false b true d) = refl
otherAfterMark T.negation T.neither (mask true b true d) = refl
otherAfterMark T.both T.affirmation (mask a b c d) = refl
otherAfterMark T.both T.negation (mask false b c d) = refl
otherAfterMark T.both T.negation (mask true b c d) = refl
otherAfterMark T.both T.both (mask a b c d) = refl
otherAfterMark T.both T.neither (mask false false c d) = refl
otherAfterMark T.both T.neither (mask true false c d) = refl
otherAfterMark T.both T.neither (mask false true c d) = refl
otherAfterMark T.both T.neither (mask true true c d) = refl
otherAfterMark T.neither T.affirmation (mask a b c d) = refl
otherAfterMark T.neither T.negation (mask false b c d) = refl
otherAfterMark T.neither T.negation (mask true b c d) = refl
otherAfterMark T.neither T.both (mask false false c d) = refl
otherAfterMark T.neither T.both (mask true false c d) = refl
otherAfterMark T.neither T.both (mask false true c d) = refl
otherAfterMark T.neither T.both (mask true true c d) = refl
otherAfterMark T.neither T.neither (mask a b c d) = refl

otherExact : (x : T.TetralemmaPosition) (xs : List T.TetralemmaPosition) →
  other x (summarize xs) ≡ otherList x xs
otherExact T.affirmation [] = refl
otherExact T.negation [] = refl
otherExact T.both [] = refl
otherExact T.neither [] = refl
otherExact x (y ∷ ys)
  rewrite otherAfterMark x y (summarize ys) | otherExact x ys = refl

-- Literal four negated boxes, evaluated over the complete finite list.
modalList : List T.TetralemmaPosition → Bool
modalList xs = otherList T.affirmation xs and otherList T.negation xs and otherList T.both xs and otherList T.neither xs

modalMask : Mask → Bool
modalMask m = other T.affirmation m and other T.negation m and other T.both m and other T.neither m

literalMaskExact : (xs : List T.TetralemmaPosition) →
  modalMask (summarize xs) ≡ modalList xs
literalMaskExact xs
  rewrite otherExact T.affirmation xs
        | otherExact T.negation xs
        | otherExact T.both xs
        | otherExact T.neither xs = refl

diverseMask : Mask → Bool
diverseMask (mask a b c d) =
  (a and b) or (a and c) or (a and d) or
  (b and c) or (b and d) or (c and d)

maskDiversityExact : (m : Mask) → modalMask m ≡ diverseMask m
maskDiversityExact (mask false false false false) = refl
maskDiversityExact (mask true false false false) = refl
maskDiversityExact (mask false true false false) = refl
maskDiversityExact (mask true true false false) = refl
maskDiversityExact (mask false false true false) = refl
maskDiversityExact (mask true false true false) = refl
maskDiversityExact (mask false true true false) = refl
maskDiversityExact (mask true true true false) = refl
maskDiversityExact (mask false false false true) = refl
maskDiversityExact (mask true false false true) = refl
maskDiversityExact (mask false true false true) = refl
maskDiversityExact (mask true true false true) = refl
maskDiversityExact (mask false false true true) = refl
maskDiversityExact (mask true false true true) = refl
maskDiversityExact (mask false true true true) = refl
maskDiversityExact (mask true true true true) = refl

-- Same pooled information, different modal variability.
data Fixture : Set where
  split conflictEverywhere : Fixture

pool : Fixture → Four.PolarAssessment
pool split = Evidence.mergePolarity (Four.assess true false) (Four.assess false true)
pool conflictEverywhere = Evidence.mergePolarity (Four.assess true true) (Four.assess true true)

values : Fixture → List T.TetralemmaPosition
values split = T.affirmation ∷ T.negation ∷ []
values conflictEverywhere = T.both ∷ T.both ∷ []

modalConsumer : Fixture → Bool
modalConsumer f = diverseMask (summarize (values f))

poolErasesModalVariation : INF.NonFactorabilityWitness pool modalConsumer
poolErasesModalVariation = INF.nonFactorabilityWitness
  split conflictEverywhere refl (λ ())

poolCannotDetermineModal : INF.FactorsThrough pool modalConsumer → ⊥
poolCannotDetermineModal = INF.witnessRulesOutEveryFlatFactorisation poolErasesModalVariation
