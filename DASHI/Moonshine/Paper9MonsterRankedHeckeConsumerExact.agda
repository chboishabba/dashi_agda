module DASHI.Moonshine.Paper9MonsterRankedHeckeConsumerExact where

-- SOURCE-WRITTEN / KERNEL PENDING.
-- Literal arithmetic observations from Lean companion c4dd4f70.
-- Canonical Ogg rank and existing consumer/FRACDASH proof interfaces reused.
-- Direct target action on observed images (no source decoding in the step).
-- The chosen action is prime-to-characteristic, NOT a ternary shift,
-- not full FRACTRAN execution, and not curve/moduli recognition.
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (ℤ; +_; -_; _+_; _*_)
import Agda.Builtin.List as List
open import Data.Vec using (Vec; []; _∷_; head; tail)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import Data.Integer.Tactic.RingSolver as IntRS
import Tactic.RingSolver.NonReflective as NR
import DASHI.Moonshine.OggSSP15CanonicalRankThreeByFiveExact as Rank
import DASHI.Core.CoarseFineRelativeFibreExact as Fibre
import DASHI.Core.ConsumerIndexedResidualRefinementExact as Repair
import DASHI.Programmes.FRACDASHCompilerCorrectionExact as Compiler
module RingZ = NR IntRS.ring
open RingZ using (Κ; _⊕_; _⊗_)

fineDim : Rank.Rank15 → Nat
fineDim Rank.r00 = 0
fineDim Rank.r01 = 0
fineDim Rank.r02 = 0
fineDim Rank.r03 = 0
fineDim Rank.r04 = 1
fineDim Rank.r05 = 0
fineDim Rank.r06 = 1
fineDim Rank.r07 = 1
fineDim Rank.r08 = 2
fineDim Rank.r09 = 2
fineDim Rank.r10 = 2
fineDim Rank.r11 = 3
fineDim Rank.r12 = 4
fineDim Rank.r13 = 5
fineDim Rank.r14 = 6

observationTail : Rank.Rank15 → Nat
observationTail Rank.r00 = 0
observationTail Rank.r01 = 0
observationTail Rank.r02 = 0
observationTail Rank.r03 = 0
observationTail Rank.r04 = 2
observationTail Rank.r05 = 0
observationTail Rank.r06 = 2
observationTail Rank.r07 = 2
observationTail Rank.r08 = 3
observationTail Rank.r09 = 3
observationTail Rank.r10 = 3
observationTail Rank.r11 = 4
observationTail Rank.r12 = 5
observationTail Rank.r13 = 6
observationTail Rank.r14 = 14

Source Target : Rank.Rank15 → Set
Source r = Vec ℤ (suc (fineDim r))
Target r = Vec ℤ (suc (observationTail r))

-- Source identities remain Rank.rankToPrime r and the ordered j list.
jLabels : (r : Rank.Rank15) → Vec Nat (suc (fineDim r))
jLabels Rank.r00 = (0 ∷ [])
jLabels Rank.r01 = (0 ∷ [])
jLabels Rank.r02 = (0 ∷ [])
jLabels Rank.r03 = (6 ∷ [])
jLabels Rank.r04 = (0 ∷ 1 ∷ [])
jLabels Rank.r05 = (5 ∷ [])
jLabels Rank.r06 = (0 ∷ 8 ∷ [])
jLabels Rank.r07 = (7 ∷ 18 ∷ [])
jLabels Rank.r08 = (0 ∷ 3 ∷ 19 ∷ [])
jLabels Rank.r09 = (0 ∷ 2 ∷ 25 ∷ [])
jLabels Rank.r10 = (2 ∷ 4 ∷ 23 ∷ [])
jLabels Rank.r11 = (0 ∷ 3 ∷ 28 ∷ 32 ∷ [])
jLabels Rank.r12 = (0 ∷ 9 ∷ 10 ∷ 36 ∷ 44 ∷ [])
jLabels Rank.r13 = (0 ∷ 15 ∷ 17 ∷ 28 ∷ 47 ∷ 48 ∷ [])
jLabels Rank.r14 = (0 ∷ 17 ∷ 24 ∷ 40 ∷ 41 ∷ 48 ∷ 66 ∷ [])

selectedLevel : Rank.Rank15 → Nat
selectedLevel Rank.r00 = 3
selectedLevel Rank.r01 = 2
selectedLevel Rank.r02 = 2
selectedLevel Rank.r03 = 2
selectedLevel Rank.r04 = 3
selectedLevel Rank.r05 = 2
selectedLevel Rank.r06 = 2
selectedLevel Rank.r07 = 7
selectedLevel Rank.r08 = 2
selectedLevel Rank.r09 = 2
selectedLevel Rank.r10 = 2
selectedLevel Rank.r11 = 2
selectedLevel Rank.r12 = 2
selectedLevel Rank.r13 = 3
selectedLevel Rank.r14 = 2

encode : (r : Rank.Rank15) → Source r → Target r
encode Rank.r00 (x0 ∷ []) = (x0 ∷ [])
encode Rank.r01 (x0 ∷ []) = (x0 ∷ [])
encode Rank.r02 (x0 ∷ []) = (x0 ∷ [])
encode Rank.r03 (x0 ∷ []) = (x0 ∷ [])
encode Rank.r04 (x0 ∷ x1 ∷ []) = ((x0 +  x1) ∷ (x0 +  ((+ 2) * x1)) ∷ (((+ 3) * x0) +  ((+ 2) * x1)) ∷ [])
encode Rank.r05 (x0 ∷ []) = (x0 ∷ [])
encode Rank.r06 (x0 ∷ x1 ∷ []) = ((x0 +  x1) ∷ x1 ∷ (((+ 3) * x0) +  ((+ 2) * x1)) ∷ [])
encode Rank.r07 (x0 ∷ x1 ∷ []) = ((x0 +  x1) ∷ (((+ 5) * x0) +  ((+ 6) * x1)) ∷ (((+ 3) * x0) +  ((+ 2) * x1)) ∷ [])
encode Rank.r08 (x0 ∷ x1 ∷ x2 ∷ []) = (((x0 +  x1) +  x2) ∷ x2 ∷ (x1 +  x2) ∷ ((((+ 3) * x0) +  ((+ 2) * x1)) +  x2) ∷ [])
encode Rank.r09 (x0 ∷ x1 ∷ x2 ∷ []) = (((x0 +  x1) +  x2) ∷ x1 ∷ (((+ 3) * x0) +  ((+ 2) * x2)) ∷ (((+ 2) * x1) +  x2) ∷ [])
encode Rank.r10 (x0 ∷ x1 ∷ x2 ∷ []) = (((x0 +  x1) +  x2) ∷ ((x0 +  x1) +  ((+ 2) * x2)) ∷ (x0 +  ((+ 2) * x1)) ∷ (x0 +  x2) ∷ [])
encode Rank.r11 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ []) = ((((x0 +  x1) +  x2) +  x3) ∷ x1 ∷ (((+ 3) * x0) +  ((+ 2) * x3)) ∷ (((+ 2) * x2) +  x3) ∷ (((+ 2) * x1) +  x2) ∷ [])
encode Rank.r12 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ []) = (((((x0 +  x1) +  x2) +  x3) +  x4) ∷ x4 ∷ (((+ 2) * x1) +  x2) ∷ ((x1 +  x2) +  x4) ∷ (x3 +  x4) ∷ ((((+ 3) * x0) +  x2) +  ((+ 2) * x3)) ∷ [])
encode Rank.r13 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ []) = ((((((x0 +  x1) +  x2) +  x3) +  x4) +  x5) ∷ (x0 +  x5) ∷ ((x1 +  ((+ 2) * x2)) +  ((+ 2) * x3)) ∷ (x1 +  x4) ∷ ((((+ 2) * x1) +  x4) +  x5) ∷ ((((+ 2) * x2) +  x3) +  ((+ 2) * x5)) ∷ ((((+ 3) * x0) +  x3) +  ((+ 2) * x4)) ∷ [])
encode Rank.r14 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ []) = (((((((x0 +  x1) +  x2) +  x3) +  x4) +  x5) +  x6) ∷ x3 ∷ ((((+ 2) * x2) +  x3) +  x4) ∷ (x1 +  x2) ∷ ((((+ 3) * x0) +  x1) +  x5) ∷ (x1 +  ((+ 2) * x6)) ∷ ((x3 +  x5) +  x6) ∷ (((+ 2) * x4) +  x5) ∷ (((+ 2) * x2) +  x6) ∷ ((((+ 3) * x1) +  ((+ 2) * x3)) +  x5) ∷ ((((+ 3) * x0) +  ((+ 2) * x2)) +  x3) ∷ (((((+ 2) * x1) +  ((+ 2) * x2)) +  ((+ 2) * x4)) +  x5) ∷ (((((+ 2) * x3) +  x4) +  ((+ 2) * x5)) +  x6) ∷ (((x1 +  x3) +  ((+ 2) * x4)) +  ((+ 2) * x6)) ∷ (((((+ 3) * x0) +  x4) +  ((+ 2) * x5)) +  ((+ 2) * x6)) ∷ [])

decode : (r : Rank.Rank15) → Target r → Source r
decode Rank.r00 (x0 ∷ []) = (x0 ∷ [])
decode Rank.r01 (x0 ∷ []) = (x0 ∷ [])
decode Rank.r02 (x0 ∷ []) = (x0 ∷ [])
decode Rank.r03 (x0 ∷ []) = (x0 ∷ [])
decode Rank.r04 (x0 ∷ x1 ∷ x2 ∷ []) = ((((- (+ 2)) * x0) +  x2) ∷ (((+ 3) * x0) +  ((- (+ 1)) * x2)) ∷ [])
decode Rank.r05 (x0 ∷ []) = (x0 ∷ [])
decode Rank.r06 (x0 ∷ x1 ∷ x2 ∷ []) = ((((- (+ 2)) * x0) +  x2) ∷ (((+ 3) * x0) +  ((- (+ 1)) * x2)) ∷ [])
decode Rank.r07 (x0 ∷ x1 ∷ x2 ∷ []) = ((((- (+ 2)) * x0) +  x2) ∷ (((+ 3) * x0) +  ((- (+ 1)) * x2)) ∷ [])
decode Rank.r08 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ []) = ((x0 +  ((- (+ 1)) * x2)) ∷ ((((- (+ 3)) * x0) +  ((+ 2) * x2)) +  x3) ∷ ((((+ 3) * x0) +  ((- (+ 1)) * x2)) +  ((- (+ 1)) * x3)) ∷ [])
decode Rank.r09 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ []) = (((((+ 4) * x0) +  ((- (+ 1)) * x2)) +  ((- (+ 2)) * x3)) ∷ ((((+ 3) * x0) +  ((- (+ 1)) * x2)) +  ((- (+ 1)) * x3)) ∷ ((((- (+ 6)) * x0) +  ((+ 2) * x2)) +  ((+ 3) * x3)) ∷ [])
decode Rank.r10 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ []) = (((((- (+ 2)) * x0) +  x2) +  ((+ 2) * x3)) ∷ (x0 +  ((- (+ 1)) * x3)) ∷ ((((+ 2) * x0) +  ((- (+ 1)) * x2)) +  ((- (+ 1)) * x3)) ∷ [])
decode Rank.r11 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ []) = ((((((- (+ 8)) * x0) +  ((+ 3) * x2)) +  ((+ 2) * x3)) +  ((+ 4) * x4)) ∷ (((((+ 3) * x0) +  ((- (+ 1)) * x2)) +  ((- (+ 1)) * x3)) +  ((- (+ 1)) * x4)) ∷ (((((- (+ 6)) * x0) +  ((+ 2) * x2)) +  ((+ 2) * x3)) +  ((+ 3) * x4)) ∷ (((((+ 12) * x0) +  ((- (+ 4)) * x2)) +  ((- (+ 3)) * x3)) +  ((- (+ 6)) * x4)) ∷ [])
decode Rank.r12 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ []) = (((((((+ 4) * x0) +  ((- (+ 1)) * x2)) +  ((- (+ 2)) * x3)) +  ((- (+ 2)) * x4)) +  ((- (+ 1)) * x5)) ∷ (((((+ 3) * x0) +  ((- (+ 2)) * x3)) +  ((- (+ 1)) * x4)) +  ((- (+ 1)) * x5)) ∷ ((((((- (+ 6)) * x0) +  x2) +  ((+ 4) * x3)) +  ((+ 2) * x4)) +  ((+ 2) * x5)) ∷ ((((((- (+ 3)) * x0) +  x2) +  x3) +  ((+ 2) * x4)) +  x5) ∷ ((((((+ 3) * x0) +  ((- (+ 1)) * x2)) +  ((- (+ 1)) * x3)) +  ((- (+ 1)) * x4)) +  ((- (+ 1)) * x5)) ∷ [])
decode Rank.r13 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ []) = (((((((+ 10) * x0) +  ((- (+ 2)) * x2)) +  ((- (+ 4)) * x4)) +  ((- (+ 3)) * x5)) +  ((- (+ 3)) * x6)) ∷ ((((((+ 6) * x0) +  ((- (+ 1)) * x2)) +  ((- (+ 2)) * x4)) +  ((- (+ 2)) * x5)) +  ((- (+ 2)) * x6)) ∷ (((((((+ 15) * x0) +  ((- (+ 3)) * x2)) +  ((+ 2) * x3)) +  ((- (+ 7)) * x4)) +  ((- (+ 4)) * x5)) +  ((- (+ 5)) * x6)) ∷ (((((((- (+ 18)) * x0) +  ((+ 4) * x2)) +  ((- (+ 2)) * x3)) +  ((+ 8) * x4)) +  ((+ 5) * x5)) +  ((+ 6) * x6)) ∷ (((((((- (+ 6)) * x0) +  x2) +  x3) +  ((+ 2) * x4)) +  ((+ 2) * x5)) +  ((+ 2) * x6)) ∷ (((((((- (+ 6)) * x0) +  x2) +  ((- (+ 1)) * x3)) +  ((+ 3) * x4)) +  ((+ 2) * x5)) +  ((+ 2) * x6)) ∷ [])
decode Rank.r14 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ x10 ∷ x11 ∷ x12 ∷ x13 ∷ x14 ∷ []) = ((((((((((+ 160) * x0) +  ((- (+ 78)) * x2)) +  ((- (+ 4)) * x3)) +  ((- (+ 53)) * x4)) +  ((- (+ 55)) * x5)) +  ((- (+ 50)) * x6)) +  ((- (+ 41)) * x7)) +  ((- (+ 16)) * x9)) ∷ (((((((((- (+ 438)) * x0) +  ((+ 214) * x2)) +  ((+ 10) * x3)) +  ((+ 146) * x4)) +  ((+ 151) * x5)) +  ((+ 136) * x6)) +  ((+ 112) * x7)) +  ((+ 44) * x9)) ∷ (((((((((+ 438) * x0) +  ((- (+ 214)) * x2)) +  ((- (+ 9)) * x3)) +  ((- (+ 146)) * x4)) +  ((- (+ 151)) * x5)) +  ((- (+ 136)) * x6)) +  ((- (+ 112)) * x7)) +  ((- (+ 44)) * x9)) ∷ ((((((((+ 3) * x0) +  ((- (+ 1)) * x2)) +  ((- (+ 1)) * x3)) +  ((- (+ 1)) * x4)) +  ((- (+ 1)) * x5)) +  ((- (+ 1)) * x6)) +  ((- (+ 1)) * x7)) ∷ (((((((((- (+ 159)) * x0) +  ((+ 78) * x2)) +  ((+ 3) * x3)) +  ((+ 53) * x4)) +  ((+ 55) * x5)) +  ((+ 49) * x6)) +  ((+ 41) * x7)) +  ((+ 16) * x9)) ∷ (((((((((- (+ 42)) * x0) +  ((+ 20) * x2)) +  ((+ 2) * x3)) +  ((+ 14) * x4)) +  ((+ 14) * x5)) +  ((+ 14) * x6)) +  ((+ 11) * x7)) +  ((+ 4) * x9)) ∷ (((((((((+ 39) * x0) +  ((- (+ 19)) * x2)) +  ((- (+ 1)) * x3)) +  ((- (+ 13)) * x4)) +  ((- (+ 13)) * x5)) +  ((- (+ 12)) * x6)) +  ((- (+ 10)) * x7)) +  ((- (+ 4)) * x9)) ∷ [])

readback : ∀ r (x : Source r) → decode r (encode r x) ≡ x
readback Rank.r00 (x0 ∷ [])
  rewrite RingZ.solve 1 (λ x0 → (x0 , x0)) refl x0
  = refl
readback Rank.r01 (x0 ∷ [])
  rewrite RingZ.solve 1 (λ x0 → (x0 , x0)) refl x0
  = refl
readback Rank.r02 (x0 ∷ [])
  rewrite RingZ.solve 1 (λ x0 → (x0 , x0)) refl x0
  = refl
readback Rank.r03 (x0 ∷ [])
  rewrite RingZ.solve 1 (λ x0 → (x0 , x0)) refl x0
  = refl
readback Rank.r04 (x0 ∷ x1 ∷ [])
  rewrite RingZ.solve 2 (λ x0 x1 → (((Κ (- (+ 2)) ⊗ (x0 ⊕ x1)) ⊕ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1))) , x0)) refl x0 x1
  |   RingZ.solve 2 (λ x0 x1 → (((Κ (+ 3) ⊗ (x0 ⊕ x1)) ⊕ (Κ (- (+ 1)) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)))) , x1)) refl x0 x1
  = refl
readback Rank.r05 (x0 ∷ [])
  rewrite RingZ.solve 1 (λ x0 → (x0 , x0)) refl x0
  = refl
readback Rank.r06 (x0 ∷ x1 ∷ [])
  rewrite RingZ.solve 2 (λ x0 x1 → (((Κ (- (+ 2)) ⊗ (x0 ⊕ x1)) ⊕ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1))) , x0)) refl x0 x1
  |   RingZ.solve 2 (λ x0 x1 → (((Κ (+ 3) ⊗ (x0 ⊕ x1)) ⊕ (Κ (- (+ 1)) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)))) , x1)) refl x0 x1
  = refl
readback Rank.r07 (x0 ∷ x1 ∷ [])
  rewrite RingZ.solve 2 (λ x0 x1 → (((Κ (- (+ 2)) ⊗ (x0 ⊕ x1)) ⊕ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1))) , x0)) refl x0 x1
  |   RingZ.solve 2 (λ x0 x1 → (((Κ (+ 3) ⊗ (x0 ⊕ x1)) ⊕ (Κ (- (+ 1)) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)))) , x1)) refl x0 x1
  = refl
readback Rank.r08 (x0 ∷ x1 ∷ x2 ∷ [])
  rewrite RingZ.solve 3 (λ x0 x1 x2 → ((((x0 ⊕ x1) ⊕ x2) ⊕ (Κ (- (+ 1)) ⊗ (x1 ⊕ x2))) , x0)) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → ((((Κ (- (+ 3)) ⊗ ((x0 ⊕ x1) ⊕ x2)) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ x2))) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)) ⊕ x2)) , x1)) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → ((((Κ (+ 3) ⊗ ((x0 ⊕ x1) ⊕ x2)) ⊕ (Κ (- (+ 1)) ⊗ (x1 ⊕ x2))) ⊕ (Κ (- (+ 1)) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)) ⊕ x2))) , x2)) refl x0 x1 x2
  = refl
readback Rank.r09 (x0 ∷ x1 ∷ x2 ∷ [])
  rewrite RingZ.solve 3 (λ x0 x1 x2 → ((((Κ (+ 4) ⊗ ((x0 ⊕ x1) ⊕ x2)) ⊕ (Κ (- (+ 1)) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)))) ⊕ (Κ (- (+ 2)) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2))) , x0)) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → ((((Κ (+ 3) ⊗ ((x0 ⊕ x1) ⊕ x2)) ⊕ (Κ (- (+ 1)) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)))) ⊕ (Κ (- (+ 1)) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2))) , x1)) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → ((((Κ (- (+ 6)) ⊗ ((x0 ⊕ x1) ⊕ x2)) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)))) ⊕ (Κ (+ 3) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2))) , x2)) refl x0 x1 x2
  = refl
readback Rank.r10 (x0 ∷ x1 ∷ x2 ∷ [])
  rewrite RingZ.solve 3 (λ x0 x1 x2 → ((((Κ (- (+ 2)) ⊗ ((x0 ⊕ x1) ⊕ x2)) ⊕ (x0 ⊕ (Κ (+ 2) ⊗ x1))) ⊕ (Κ (+ 2) ⊗ (x0 ⊕ x2))) , x0)) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → ((((x0 ⊕ x1) ⊕ x2) ⊕ (Κ (- (+ 1)) ⊗ (x0 ⊕ x2))) , x1)) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → ((((Κ (+ 2) ⊗ ((x0 ⊕ x1) ⊕ x2)) ⊕ (Κ (- (+ 1)) ⊗ (x0 ⊕ (Κ (+ 2) ⊗ x1)))) ⊕ (Κ (- (+ 1)) ⊗ (x0 ⊕ x2))) , x2)) refl x0 x1 x2
  = refl
readback Rank.r11 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ [])
  rewrite RingZ.solve 4 (λ x0 x1 x2 x3 → (((((Κ (- (+ 8)) ⊗ (((x0 ⊕ x1) ⊕ x2) ⊕ x3)) ⊕ (Κ (+ 3) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x3)))) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x2) ⊕ x3))) ⊕ (Κ (+ 4) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2))) , x0)) refl x0 x1 x2 x3
  |   RingZ.solve 4 (λ x0 x1 x2 x3 → (((((Κ (+ 3) ⊗ (((x0 ⊕ x1) ⊕ x2) ⊕ x3)) ⊕ (Κ (- (+ 1)) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x3)))) ⊕ (Κ (- (+ 1)) ⊗ ((Κ (+ 2) ⊗ x2) ⊕ x3))) ⊕ (Κ (- (+ 1)) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2))) , x1)) refl x0 x1 x2 x3
  |   RingZ.solve 4 (λ x0 x1 x2 x3 → (((((Κ (- (+ 6)) ⊗ (((x0 ⊕ x1) ⊕ x2) ⊕ x3)) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x3)))) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x2) ⊕ x3))) ⊕ (Κ (+ 3) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2))) , x2)) refl x0 x1 x2 x3
  |   RingZ.solve 4 (λ x0 x1 x2 x3 → (((((Κ (+ 12) ⊗ (((x0 ⊕ x1) ⊕ x2) ⊕ x3)) ⊕ (Κ (- (+ 4)) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x3)))) ⊕ (Κ (- (+ 3)) ⊗ ((Κ (+ 2) ⊗ x2) ⊕ x3))) ⊕ (Κ (- (+ 6)) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2))) , x3)) refl x0 x1 x2 x3
  = refl
readback Rank.r12 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ [])
  rewrite RingZ.solve 5 (λ x0 x1 x2 x3 x4 → ((((((Κ (+ 4) ⊗ ((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4)) ⊕ (Κ (- (+ 1)) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2))) ⊕ (Κ (- (+ 2)) ⊗ ((x1 ⊕ x2) ⊕ x4))) ⊕ (Κ (- (+ 2)) ⊗ (x3 ⊕ x4))) ⊕ (Κ (- (+ 1)) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x2) ⊕ (Κ (+ 2) ⊗ x3)))) , x0)) refl x0 x1 x2 x3 x4
  |   RingZ.solve 5 (λ x0 x1 x2 x3 x4 → (((((Κ (+ 3) ⊗ ((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4)) ⊕ (Κ (- (+ 2)) ⊗ ((x1 ⊕ x2) ⊕ x4))) ⊕ (Κ (- (+ 1)) ⊗ (x3 ⊕ x4))) ⊕ (Κ (- (+ 1)) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x2) ⊕ (Κ (+ 2) ⊗ x3)))) , x1)) refl x0 x1 x2 x3 x4
  |   RingZ.solve 5 (λ x0 x1 x2 x3 x4 → ((((((Κ (- (+ 6)) ⊗ ((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4)) ⊕ ((Κ (+ 2) ⊗ x1) ⊕ x2)) ⊕ (Κ (+ 4) ⊗ ((x1 ⊕ x2) ⊕ x4))) ⊕ (Κ (+ 2) ⊗ (x3 ⊕ x4))) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x2) ⊕ (Κ (+ 2) ⊗ x3)))) , x2)) refl x0 x1 x2 x3 x4
  |   RingZ.solve 5 (λ x0 x1 x2 x3 x4 → ((((((Κ (- (+ 3)) ⊗ ((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4)) ⊕ ((Κ (+ 2) ⊗ x1) ⊕ x2)) ⊕ ((x1 ⊕ x2) ⊕ x4)) ⊕ (Κ (+ 2) ⊗ (x3 ⊕ x4))) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x2) ⊕ (Κ (+ 2) ⊗ x3))) , x3)) refl x0 x1 x2 x3 x4
  |   RingZ.solve 5 (λ x0 x1 x2 x3 x4 → ((((((Κ (+ 3) ⊗ ((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4)) ⊕ (Κ (- (+ 1)) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2))) ⊕ (Κ (- (+ 1)) ⊗ ((x1 ⊕ x2) ⊕ x4))) ⊕ (Κ (- (+ 1)) ⊗ (x3 ⊕ x4))) ⊕ (Κ (- (+ 1)) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x2) ⊕ (Κ (+ 2) ⊗ x3)))) , x4)) refl x0 x1 x2 x3 x4
  = refl
readback Rank.r13 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ [])
  rewrite RingZ.solve 6 (λ x0 x1 x2 x3 x4 x5 → ((((((Κ (+ 10) ⊗ (((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5)) ⊕ (Κ (- (+ 2)) ⊗ ((x1 ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x3)))) ⊕ (Κ (- (+ 4)) ⊗ (((Κ (+ 2) ⊗ x1) ⊕ x4) ⊕ x5))) ⊕ (Κ (- (+ 3)) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x5)))) ⊕ (Κ (- (+ 3)) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)))) , x0)) refl x0 x1 x2 x3 x4 x5
  |   RingZ.solve 6 (λ x0 x1 x2 x3 x4 x5 → ((((((Κ (+ 6) ⊗ (((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5)) ⊕ (Κ (- (+ 1)) ⊗ ((x1 ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x3)))) ⊕ (Κ (- (+ 2)) ⊗ (((Κ (+ 2) ⊗ x1) ⊕ x4) ⊕ x5))) ⊕ (Κ (- (+ 2)) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x5)))) ⊕ (Κ (- (+ 2)) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)))) , x1)) refl x0 x1 x2 x3 x4 x5
  |   RingZ.solve 6 (λ x0 x1 x2 x3 x4 x5 → (((((((Κ (+ 15) ⊗ (((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5)) ⊕ (Κ (- (+ 3)) ⊗ ((x1 ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x3)))) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ x4))) ⊕ (Κ (- (+ 7)) ⊗ (((Κ (+ 2) ⊗ x1) ⊕ x4) ⊕ x5))) ⊕ (Κ (- (+ 4)) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x5)))) ⊕ (Κ (- (+ 5)) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)))) , x2)) refl x0 x1 x2 x3 x4 x5
  |   RingZ.solve 6 (λ x0 x1 x2 x3 x4 x5 → (((((((Κ (- (+ 18)) ⊗ (((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5)) ⊕ (Κ (+ 4) ⊗ ((x1 ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x3)))) ⊕ (Κ (- (+ 2)) ⊗ (x1 ⊕ x4))) ⊕ (Κ (+ 8) ⊗ (((Κ (+ 2) ⊗ x1) ⊕ x4) ⊕ x5))) ⊕ (Κ (+ 5) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x5)))) ⊕ (Κ (+ 6) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)))) , x3)) refl x0 x1 x2 x3 x4 x5
  |   RingZ.solve 6 (λ x0 x1 x2 x3 x4 x5 → (((((((Κ (- (+ 6)) ⊗ (((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5)) ⊕ ((x1 ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x3))) ⊕ (x1 ⊕ x4)) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 2) ⊗ x1) ⊕ x4) ⊕ x5))) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x5)))) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)))) , x4)) refl x0 x1 x2 x3 x4 x5
  |   RingZ.solve 6 (λ x0 x1 x2 x3 x4 x5 → (((((((Κ (- (+ 6)) ⊗ (((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5)) ⊕ ((x1 ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x3))) ⊕ (Κ (- (+ 1)) ⊗ (x1 ⊕ x4))) ⊕ (Κ (+ 3) ⊗ (((Κ (+ 2) ⊗ x1) ⊕ x4) ⊕ x5))) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x5)))) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)))) , x5)) refl x0 x1 x2 x3 x4 x5
  = refl
readback Rank.r14 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ [])
  rewrite RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((((((Κ (+ 160) ⊗ ((((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5) ⊕ x6)) ⊕ (Κ (- (+ 78)) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4))) ⊕ (Κ (- (+ 4)) ⊗ (x1 ⊕ x2))) ⊕ (Κ (- (+ 53)) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5))) ⊕ (Κ (- (+ 55)) ⊗ (x1 ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ (Κ (- (+ 50)) ⊗ ((x3 ⊕ x5) ⊕ x6))) ⊕ (Κ (- (+ 41)) ⊗ ((Κ (+ 2) ⊗ x4) ⊕ x5))) ⊕ (Κ (- (+ 16)) ⊗ (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5))) , x0)) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((((((Κ (- (+ 438)) ⊗ ((((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5) ⊕ x6)) ⊕ (Κ (+ 214) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4))) ⊕ (Κ (+ 10) ⊗ (x1 ⊕ x2))) ⊕ (Κ (+ 146) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5))) ⊕ (Κ (+ 151) ⊗ (x1 ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ (Κ (+ 136) ⊗ ((x3 ⊕ x5) ⊕ x6))) ⊕ (Κ (+ 112) ⊗ ((Κ (+ 2) ⊗ x4) ⊕ x5))) ⊕ (Κ (+ 44) ⊗ (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5))) , x1)) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((((((Κ (+ 438) ⊗ ((((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5) ⊕ x6)) ⊕ (Κ (- (+ 214)) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4))) ⊕ (Κ (- (+ 9)) ⊗ (x1 ⊕ x2))) ⊕ (Κ (- (+ 146)) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5))) ⊕ (Κ (- (+ 151)) ⊗ (x1 ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ (Κ (- (+ 136)) ⊗ ((x3 ⊕ x5) ⊕ x6))) ⊕ (Κ (- (+ 112)) ⊗ ((Κ (+ 2) ⊗ x4) ⊕ x5))) ⊕ (Κ (- (+ 44)) ⊗ (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5))) , x2)) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → ((((((((Κ (+ 3) ⊗ ((((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5) ⊕ x6)) ⊕ (Κ (- (+ 1)) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4))) ⊕ (Κ (- (+ 1)) ⊗ (x1 ⊕ x2))) ⊕ (Κ (- (+ 1)) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5))) ⊕ (Κ (- (+ 1)) ⊗ (x1 ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ (Κ (- (+ 1)) ⊗ ((x3 ⊕ x5) ⊕ x6))) ⊕ (Κ (- (+ 1)) ⊗ ((Κ (+ 2) ⊗ x4) ⊕ x5))) , x3)) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((((((Κ (- (+ 159)) ⊗ ((((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5) ⊕ x6)) ⊕ (Κ (+ 78) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4))) ⊕ (Κ (+ 3) ⊗ (x1 ⊕ x2))) ⊕ (Κ (+ 53) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5))) ⊕ (Κ (+ 55) ⊗ (x1 ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ (Κ (+ 49) ⊗ ((x3 ⊕ x5) ⊕ x6))) ⊕ (Κ (+ 41) ⊗ ((Κ (+ 2) ⊗ x4) ⊕ x5))) ⊕ (Κ (+ 16) ⊗ (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5))) , x4)) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((((((Κ (- (+ 42)) ⊗ ((((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5) ⊕ x6)) ⊕ (Κ (+ 20) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4))) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ x2))) ⊕ (Κ (+ 14) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5))) ⊕ (Κ (+ 14) ⊗ (x1 ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ (Κ (+ 14) ⊗ ((x3 ⊕ x5) ⊕ x6))) ⊕ (Κ (+ 11) ⊗ ((Κ (+ 2) ⊗ x4) ⊕ x5))) ⊕ (Κ (+ 4) ⊗ (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5))) , x5)) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((((((Κ (+ 39) ⊗ ((((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5) ⊕ x6)) ⊕ (Κ (- (+ 19)) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4))) ⊕ (Κ (- (+ 1)) ⊗ (x1 ⊕ x2))) ⊕ (Κ (- (+ 13)) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5))) ⊕ (Κ (- (+ 13)) ⊗ (x1 ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ (Κ (- (+ 12)) ⊗ ((x3 ⊕ x5) ⊕ x6))) ⊕ (Κ (- (+ 10)) ⊗ ((Κ (+ 2) ⊗ x4) ⊕ x5))) ⊕ (Κ (- (+ 4)) ⊗ (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5))) , x6)) refl x0 x1 x2 x3 x4 x5 x6
  = refl

sourceStep : (r : Rank.Rank15) → Source r → Source r
sourceStep Rank.r00 (x0 ∷ []) = (((+ 4) * x0) ∷ [])
sourceStep Rank.r01 (x0 ∷ []) = (((+ 3) * x0) ∷ [])
sourceStep Rank.r02 (x0 ∷ []) = (((+ 3) * x0) ∷ [])
sourceStep Rank.r03 (x0 ∷ []) = (((+ 3) * x0) ∷ [])
sourceStep Rank.r04 (x0 ∷ x1 ∷ []) = ((x0 +  ((+ 2) * x1)) ∷ (((+ 3) * x0) +  ((+ 2) * x1)) ∷ [])
sourceStep Rank.r05 (x0 ∷ []) = (((+ 3) * x0) ∷ [])
sourceStep Rank.r06 (x0 ∷ x1 ∷ []) = (x1 ∷ (((+ 3) * x0) +  ((+ 2) * x1)) ∷ [])
sourceStep Rank.r07 (x0 ∷ x1 ∷ []) = ((((+ 5) * x0) +  ((+ 6) * x1)) ∷ (((+ 3) * x0) +  ((+ 2) * x1)) ∷ [])
sourceStep Rank.r08 (x0 ∷ x1 ∷ x2 ∷ []) = (x2 ∷ (x1 +  x2) ∷ ((((+ 3) * x0) +  ((+ 2) * x1)) +  x2) ∷ [])
sourceStep Rank.r09 (x0 ∷ x1 ∷ x2 ∷ []) = (x1 ∷ (((+ 3) * x0) +  ((+ 2) * x2)) ∷ (((+ 2) * x1) +  x2) ∷ [])
sourceStep Rank.r10 (x0 ∷ x1 ∷ x2 ∷ []) = (((x0 +  x1) +  ((+ 2) * x2)) ∷ (x0 +  ((+ 2) * x1)) ∷ (x0 +  x2) ∷ [])
sourceStep Rank.r11 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ []) = (x1 ∷ (((+ 3) * x0) +  ((+ 2) * x3)) ∷ (((+ 2) * x2) +  x3) ∷ (((+ 2) * x1) +  x2) ∷ [])
sourceStep Rank.r12 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ []) = (x4 ∷ (((+ 2) * x1) +  x2) ∷ ((x1 +  x2) +  x4) ∷ (x3 +  x4) ∷ ((((+ 3) * x0) +  x2) +  ((+ 2) * x3)) ∷ [])
sourceStep Rank.r13 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ []) = ((x0 +  x5) ∷ ((x1 +  ((+ 2) * x2)) +  ((+ 2) * x3)) ∷ (x1 +  x4) ∷ ((((+ 2) * x1) +  x4) +  x5) ∷ ((((+ 2) * x2) +  x3) +  ((+ 2) * x5)) ∷ ((((+ 3) * x0) +  x3) +  ((+ 2) * x4)) ∷ [])
sourceStep Rank.r14 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ []) = (x3 ∷ ((((+ 2) * x2) +  x3) +  x4) ∷ (x1 +  x2) ∷ ((((+ 3) * x0) +  x1) +  x5) ∷ (x1 +  ((+ 2) * x6)) ∷ ((x3 +  x5) +  x6) ∷ (((+ 2) * x4) +  x5) ∷ [])

targetStep : (r : Rank.Rank15) → Target r → Target r
targetStep Rank.r00 (x0 ∷ []) = (((+ 4) * x0) ∷ [])
targetStep Rank.r01 (x0 ∷ []) = (((+ 3) * x0) ∷ [])
targetStep Rank.r02 (x0 ∷ []) = (((+ 3) * x0) ∷ [])
targetStep Rank.r03 (x0 ∷ []) = (((+ 3) * x0) ∷ [])
targetStep Rank.r04 (x0 ∷ x1 ∷ x2 ∷ []) = (((+ 4) * x0) ∷ (x1 +  ((+ 2) * x2)) ∷ (((+ 3) * x1) +  ((+ 2) * x2)) ∷ [])
targetStep Rank.r05 (x0 ∷ []) = (((+ 3) * x0) ∷ [])
targetStep Rank.r06 (x0 ∷ x1 ∷ x2 ∷ []) = (((+ 3) * x0) ∷ x2 ∷ (((+ 3) * x1) +  ((+ 2) * x2)) ∷ [])
targetStep Rank.r07 (x0 ∷ x1 ∷ x2 ∷ []) = (((+ 8) * x0) ∷ (((+ 5) * x1) +  ((+ 6) * x2)) ∷ (((+ 3) * x1) +  ((+ 2) * x2)) ∷ [])
targetStep Rank.r08 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ []) = (((+ 3) * x0) ∷ x3 ∷ (x2 +  x3) ∷ ((((+ 3) * x1) +  ((+ 2) * x2)) +  x3) ∷ [])
targetStep Rank.r09 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ []) = (((+ 3) * x0) ∷ x2 ∷ (((+ 3) * x1) +  ((+ 2) * x3)) ∷ (((+ 2) * x2) +  x3) ∷ [])
targetStep Rank.r10 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ []) = (((+ 3) * x0) ∷ ((x1 +  x2) +  ((+ 2) * x3)) ∷ (x1 +  ((+ 2) * x2)) ∷ (x1 +  x3) ∷ [])
targetStep Rank.r11 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ []) = (((+ 3) * x0) ∷ x2 ∷ (((+ 3) * x1) +  ((+ 2) * x4)) ∷ (((+ 2) * x3) +  x4) ∷ (((+ 2) * x2) +  x3) ∷ [])
targetStep Rank.r12 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ []) = (((+ 3) * x0) ∷ x5 ∷ (((+ 2) * x2) +  x3) ∷ ((x2 +  x3) +  x5) ∷ (x4 +  x5) ∷ ((((+ 3) * x1) +  x3) +  ((+ 2) * x4)) ∷ [])
targetStep Rank.r13 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ []) = (((+ 4) * x0) ∷ (x1 +  x6) ∷ ((x2 +  ((+ 2) * x3)) +  ((+ 2) * x4)) ∷ (x2 +  x5) ∷ ((((+ 2) * x2) +  x5) +  x6) ∷ ((((+ 2) * x3) +  x4) +  ((+ 2) * x6)) ∷ ((((+ 3) * x1) +  x4) +  ((+ 2) * x5)) ∷ [])
targetStep Rank.r14 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ x10 ∷ x11 ∷ x12 ∷ x13 ∷ x14 ∷ []) = (((+ 3) * x0) ∷ x4 ∷ ((((+ 2) * x3) +  x4) +  x5) ∷ (x2 +  x3) ∷ ((((+ 3) * x1) +  x2) +  x6) ∷ (x2 +  ((+ 2) * x7)) ∷ ((x4 +  x6) +  x7) ∷ (((+ 2) * x5) +  x6) ∷ x11 ∷ ((((+ 2) * x10) +  x11) +  x12) ∷ (x9 +  x10) ∷ ((((+ 3) * x8) +  x9) +  x13) ∷ (x9 +  ((+ 2) * x14)) ∷ ((x11 +  x13) +  x14) ∷ (((+ 2) * x12) +  x13) ∷ [])

stepCommutes : ∀ r (x : Source r) → encode r (sourceStep r x) ≡ targetStep r (encode r x)
stepCommutes Rank.r00 (x0 ∷ [])
  rewrite RingZ.solve 1 (λ x0 → ((Κ (+ 4) ⊗ x0) , (Κ (+ 4) ⊗ x0))) refl x0
  = refl
stepCommutes Rank.r01 (x0 ∷ [])
  rewrite RingZ.solve 1 (λ x0 → ((Κ (+ 3) ⊗ x0) , (Κ (+ 3) ⊗ x0))) refl x0
  = refl
stepCommutes Rank.r02 (x0 ∷ [])
  rewrite RingZ.solve 1 (λ x0 → ((Κ (+ 3) ⊗ x0) , (Κ (+ 3) ⊗ x0))) refl x0
  = refl
stepCommutes Rank.r03 (x0 ∷ [])
  rewrite RingZ.solve 1 (λ x0 → ((Κ (+ 3) ⊗ x0) , (Κ (+ 3) ⊗ x0))) refl x0
  = refl
stepCommutes Rank.r04 (x0 ∷ x1 ∷ [])
  rewrite RingZ.solve 2 (λ x0 x1 → (((x0 ⊕ (Κ (+ 2) ⊗ x1)) ⊕ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1))) , (Κ (+ 4) ⊗ (x0 ⊕ x1)))) refl x0 x1
  |   RingZ.solve 2 (λ x0 x1 → (((x0 ⊕ (Κ (+ 2) ⊗ x1)) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)))) , ((x0 ⊕ (Κ (+ 2) ⊗ x1)) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)))))) refl x0 x1
  |   RingZ.solve 2 (λ x0 x1 → (((Κ (+ 3) ⊗ (x0 ⊕ (Κ (+ 2) ⊗ x1))) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)))) , ((Κ (+ 3) ⊗ (x0 ⊕ (Κ (+ 2) ⊗ x1))) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)))))) refl x0 x1
  = refl
stepCommutes Rank.r05 (x0 ∷ [])
  rewrite RingZ.solve 1 (λ x0 → ((Κ (+ 3) ⊗ x0) , (Κ (+ 3) ⊗ x0))) refl x0
  = refl
stepCommutes Rank.r06 (x0 ∷ x1 ∷ [])
  rewrite RingZ.solve 2 (λ x0 x1 → ((x1 ⊕ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1))) , (Κ (+ 3) ⊗ (x0 ⊕ x1)))) refl x0 x1
  |   RingZ.solve 2 (λ x0 x1 → (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)) , ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)))) refl x0 x1
  |   RingZ.solve 2 (λ x0 x1 → (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)))) , ((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)))))) refl x0 x1
  = refl
stepCommutes Rank.r07 (x0 ∷ x1 ∷ [])
  rewrite RingZ.solve 2 (λ x0 x1 → ((((Κ (+ 5) ⊗ x0) ⊕ (Κ (+ 6) ⊗ x1)) ⊕ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1))) , (Κ (+ 8) ⊗ (x0 ⊕ x1)))) refl x0 x1
  |   RingZ.solve 2 (λ x0 x1 → (((Κ (+ 5) ⊗ ((Κ (+ 5) ⊗ x0) ⊕ (Κ (+ 6) ⊗ x1))) ⊕ (Κ (+ 6) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)))) , ((Κ (+ 5) ⊗ ((Κ (+ 5) ⊗ x0) ⊕ (Κ (+ 6) ⊗ x1))) ⊕ (Κ (+ 6) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)))))) refl x0 x1
  |   RingZ.solve 2 (λ x0 x1 → (((Κ (+ 3) ⊗ ((Κ (+ 5) ⊗ x0) ⊕ (Κ (+ 6) ⊗ x1))) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)))) , ((Κ (+ 3) ⊗ ((Κ (+ 5) ⊗ x0) ⊕ (Κ (+ 6) ⊗ x1))) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)))))) refl x0 x1
  = refl
stepCommutes Rank.r08 (x0 ∷ x1 ∷ x2 ∷ [])
  rewrite RingZ.solve 3 (λ x0 x1 x2 → (((x2 ⊕ (x1 ⊕ x2)) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)) ⊕ x2)) , (Κ (+ 3) ⊗ ((x0 ⊕ x1) ⊕ x2)))) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → ((((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)) ⊕ x2) , (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)) ⊕ x2))) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → (((x1 ⊕ x2) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)) ⊕ x2)) , ((x1 ⊕ x2) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)) ⊕ x2)))) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → ((((Κ (+ 3) ⊗ x2) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ x2))) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)) ⊕ x2)) , (((Κ (+ 3) ⊗ x2) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ x2))) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x1)) ⊕ x2)))) refl x0 x1 x2
  = refl
stepCommutes Rank.r09 (x0 ∷ x1 ∷ x2 ∷ [])
  rewrite RingZ.solve 3 (λ x0 x1 x2 → (((x1 ⊕ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2))) ⊕ ((Κ (+ 2) ⊗ x1) ⊕ x2)) , (Κ (+ 3) ⊗ ((x0 ⊕ x1) ⊕ x2)))) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)) , ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)))) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2))) , ((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2))))) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → (((Κ (+ 2) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2))) ⊕ ((Κ (+ 2) ⊗ x1) ⊕ x2)) , ((Κ (+ 2) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2))) ⊕ ((Κ (+ 2) ⊗ x1) ⊕ x2)))) refl x0 x1 x2
  = refl
stepCommutes Rank.r10 (x0 ∷ x1 ∷ x2 ∷ [])
  rewrite RingZ.solve 3 (λ x0 x1 x2 → (((((x0 ⊕ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (x0 ⊕ (Κ (+ 2) ⊗ x1))) ⊕ (x0 ⊕ x2)) , (Κ (+ 3) ⊗ ((x0 ⊕ x1) ⊕ x2)))) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → (((((x0 ⊕ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (x0 ⊕ (Κ (+ 2) ⊗ x1))) ⊕ (Κ (+ 2) ⊗ (x0 ⊕ x2))) , ((((x0 ⊕ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (x0 ⊕ (Κ (+ 2) ⊗ x1))) ⊕ (Κ (+ 2) ⊗ (x0 ⊕ x2))))) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → ((((x0 ⊕ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ (x0 ⊕ (Κ (+ 2) ⊗ x1)))) , (((x0 ⊕ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ (x0 ⊕ (Κ (+ 2) ⊗ x1)))))) refl x0 x1 x2
  |   RingZ.solve 3 (λ x0 x1 x2 → ((((x0 ⊕ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (x0 ⊕ x2)) , (((x0 ⊕ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (x0 ⊕ x2)))) refl x0 x1 x2
  = refl
stepCommutes Rank.r11 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ [])
  rewrite RingZ.solve 4 (λ x0 x1 x2 x3 → ((((x1 ⊕ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x3))) ⊕ ((Κ (+ 2) ⊗ x2) ⊕ x3)) ⊕ ((Κ (+ 2) ⊗ x1) ⊕ x2)) , (Κ (+ 3) ⊗ (((x0 ⊕ x1) ⊕ x2) ⊕ x3)))) refl x0 x1 x2 x3
  |   RingZ.solve 4 (λ x0 x1 x2 x3 → (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x3)) , ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x3)))) refl x0 x1 x2 x3
  |   RingZ.solve 4 (λ x0 x1 x2 x3 → (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2))) , ((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2))))) refl x0 x1 x2 x3
  |   RingZ.solve 4 (λ x0 x1 x2 x3 → (((Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x2) ⊕ x3)) ⊕ ((Κ (+ 2) ⊗ x1) ⊕ x2)) , ((Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x2) ⊕ x3)) ⊕ ((Κ (+ 2) ⊗ x1) ⊕ x2)))) refl x0 x1 x2 x3
  |   RingZ.solve 4 (λ x0 x1 x2 x3 → (((Κ (+ 2) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x3))) ⊕ ((Κ (+ 2) ⊗ x2) ⊕ x3)) , ((Κ (+ 2) ⊗ ((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x3))) ⊕ ((Κ (+ 2) ⊗ x2) ⊕ x3)))) refl x0 x1 x2 x3
  = refl
stepCommutes Rank.r12 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ [])
  rewrite RingZ.solve 5 (λ x0 x1 x2 x3 x4 → (((((x4 ⊕ ((Κ (+ 2) ⊗ x1) ⊕ x2)) ⊕ ((x1 ⊕ x2) ⊕ x4)) ⊕ (x3 ⊕ x4)) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x2) ⊕ (Κ (+ 2) ⊗ x3))) , (Κ (+ 3) ⊗ ((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4)))) refl x0 x1 x2 x3 x4
  |   RingZ.solve 5 (λ x0 x1 x2 x3 x4 → ((((Κ (+ 3) ⊗ x0) ⊕ x2) ⊕ (Κ (+ 2) ⊗ x3)) , (((Κ (+ 3) ⊗ x0) ⊕ x2) ⊕ (Κ (+ 2) ⊗ x3)))) refl x0 x1 x2 x3 x4
  |   RingZ.solve 5 (λ x0 x1 x2 x3 x4 → (((Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2)) ⊕ ((x1 ⊕ x2) ⊕ x4)) , ((Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x1) ⊕ x2)) ⊕ ((x1 ⊕ x2) ⊕ x4)))) refl x0 x1 x2 x3 x4
  |   RingZ.solve 5 (λ x0 x1 x2 x3 x4 → (((((Κ (+ 2) ⊗ x1) ⊕ x2) ⊕ ((x1 ⊕ x2) ⊕ x4)) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x2) ⊕ (Κ (+ 2) ⊗ x3))) , ((((Κ (+ 2) ⊗ x1) ⊕ x2) ⊕ ((x1 ⊕ x2) ⊕ x4)) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x2) ⊕ (Κ (+ 2) ⊗ x3))))) refl x0 x1 x2 x3 x4
  |   RingZ.solve 5 (λ x0 x1 x2 x3 x4 → (((x3 ⊕ x4) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x2) ⊕ (Κ (+ 2) ⊗ x3))) , ((x3 ⊕ x4) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x2) ⊕ (Κ (+ 2) ⊗ x3))))) refl x0 x1 x2 x3 x4
  |   RingZ.solve 5 (λ x0 x1 x2 x3 x4 → ((((Κ (+ 3) ⊗ x4) ⊕ ((x1 ⊕ x2) ⊕ x4)) ⊕ (Κ (+ 2) ⊗ (x3 ⊕ x4))) , (((Κ (+ 3) ⊗ x4) ⊕ ((x1 ⊕ x2) ⊕ x4)) ⊕ (Κ (+ 2) ⊗ (x3 ⊕ x4))))) refl x0 x1 x2 x3 x4
  = refl
stepCommutes Rank.r13 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ [])
  rewrite RingZ.solve 6 (λ x0 x1 x2 x3 x4 x5 → (((((((x0 ⊕ x5) ⊕ ((x1 ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x3))) ⊕ (x1 ⊕ x4)) ⊕ (((Κ (+ 2) ⊗ x1) ⊕ x4) ⊕ x5)) ⊕ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x5))) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4))) , (Κ (+ 4) ⊗ (((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5)))) refl x0 x1 x2 x3 x4 x5
  |   RingZ.solve 6 (λ x0 x1 x2 x3 x4 x5 → (((x0 ⊕ x5) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4))) , ((x0 ⊕ x5) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4))))) refl x0 x1 x2 x3 x4 x5
  |   RingZ.solve 6 (λ x0 x1 x2 x3 x4 x5 → (((((x1 ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ x4))) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 2) ⊗ x1) ⊕ x4) ⊕ x5))) , ((((x1 ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ x4))) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 2) ⊗ x1) ⊕ x4) ⊕ x5))))) refl x0 x1 x2 x3 x4 x5
  |   RingZ.solve 6 (λ x0 x1 x2 x3 x4 x5 → ((((x1 ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x5))) , (((x1 ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x5))))) refl x0 x1 x2 x3 x4 x5
  |   RingZ.solve 6 (λ x0 x1 x2 x3 x4 x5 → ((((Κ (+ 2) ⊗ ((x1 ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x3))) ⊕ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x5))) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4))) , (((Κ (+ 2) ⊗ ((x1 ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x3))) ⊕ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x5))) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4))))) refl x0 x1 x2 x3 x4 x5
  |   RingZ.solve 6 (λ x0 x1 x2 x3 x4 x5 → ((((Κ (+ 2) ⊗ (x1 ⊕ x4)) ⊕ (((Κ (+ 2) ⊗ x1) ⊕ x4) ⊕ x5)) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)))) , (((Κ (+ 2) ⊗ (x1 ⊕ x4)) ⊕ (((Κ (+ 2) ⊗ x1) ⊕ x4) ⊕ x5)) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)))))) refl x0 x1 x2 x3 x4 x5
  |   RingZ.solve 6 (λ x0 x1 x2 x3 x4 x5 → ((((Κ (+ 3) ⊗ (x0 ⊕ x5)) ⊕ (((Κ (+ 2) ⊗ x1) ⊕ x4) ⊕ x5)) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x5)))) , (((Κ (+ 3) ⊗ (x0 ⊕ x5)) ⊕ (((Κ (+ 2) ⊗ x1) ⊕ x4) ⊕ x5)) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ (Κ (+ 2) ⊗ x5)))))) refl x0 x1 x2 x3 x4 x5
  = refl
stepCommutes Rank.r14 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ [])
  rewrite RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((((x3 ⊕ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4)) ⊕ (x1 ⊕ x2)) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5)) ⊕ (x1 ⊕ (Κ (+ 2) ⊗ x6))) ⊕ ((x3 ⊕ x5) ⊕ x6)) ⊕ ((Κ (+ 2) ⊗ x4) ⊕ x5)) , (Κ (+ 3) ⊗ ((((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5) ⊕ x6)))) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → ((((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5) , (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5))) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → ((((Κ (+ 2) ⊗ (x1 ⊕ x2)) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5)) ⊕ (x1 ⊕ (Κ (+ 2) ⊗ x6))) , (((Κ (+ 2) ⊗ (x1 ⊕ x2)) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5)) ⊕ (x1 ⊕ (Κ (+ 2) ⊗ x6))))) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4) ⊕ (x1 ⊕ x2)) , ((((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4) ⊕ (x1 ⊕ x2)))) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → ((((Κ (+ 3) ⊗ x3) ⊕ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4)) ⊕ ((x3 ⊕ x5) ⊕ x6)) , (((Κ (+ 3) ⊗ x3) ⊕ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4)) ⊕ ((x3 ⊕ x5) ⊕ x6)))) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x4) ⊕ x5))) , ((((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x4) ⊕ x5))))) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → ((((((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5) ⊕ ((x3 ⊕ x5) ⊕ x6)) ⊕ ((Κ (+ 2) ⊗ x4) ⊕ x5)) , (((((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5) ⊕ ((x3 ⊕ x5) ⊕ x6)) ⊕ ((Κ (+ 2) ⊗ x4) ⊕ x5)))) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((Κ (+ 2) ⊗ (x1 ⊕ (Κ (+ 2) ⊗ x6))) ⊕ ((x3 ⊕ x5) ⊕ x6)) , ((Κ (+ 2) ⊗ (x1 ⊕ (Κ (+ 2) ⊗ x6))) ⊕ ((x3 ⊕ x5) ⊕ x6)))) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((Κ (+ 2) ⊗ (x1 ⊕ x2)) ⊕ ((Κ (+ 2) ⊗ x4) ⊕ x5)) , ((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5))) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → ((((Κ (+ 3) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4)) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5))) ⊕ ((x3 ⊕ x5) ⊕ x6)) , (((Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ x3)) ⊕ ((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5)) ⊕ ((((Κ (+ 2) ⊗ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ x6)))) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → ((((Κ (+ 3) ⊗ x3) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ x2))) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5)) , ((((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ x3)))) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((Κ (+ 2) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4)) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ x2))) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ ((x3 ⊕ x5) ⊕ x6)) , (((Κ (+ 3) ⊗ ((Κ (+ 2) ⊗ x2) ⊕ x6)) ⊕ (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5)) ⊕ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6))))) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5)) ⊕ (x1 ⊕ (Κ (+ 2) ⊗ x6))) ⊕ (Κ (+ 2) ⊗ ((x3 ⊕ x5) ⊕ x6))) ⊕ ((Κ (+ 2) ⊗ x4) ⊕ x5)) , ((((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5) ⊕ (Κ (+ 2) ⊗ ((((Κ (+ 3) ⊗ x0) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ (Κ (+ 2) ⊗ x6)))))) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5)) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x4) ⊕ x5))) , ((((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5) ⊕ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6))) ⊕ ((((Κ (+ 3) ⊗ x0) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ (Κ (+ 2) ⊗ x6))))) refl x0 x1 x2 x3 x4 x5 x6
  |   RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((Κ (+ 3) ⊗ x3) ⊕ (x1 ⊕ (Κ (+ 2) ⊗ x6))) ⊕ (Κ (+ 2) ⊗ ((x3 ⊕ x5) ⊕ x6))) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x4) ⊕ x5))) , ((Κ (+ 2) ⊗ ((((Κ (+ 2) ⊗ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ x6)) ⊕ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6))))) refl x0 x1 x2 x3 x4 x5 x6
  = refl

-- Mass plus marked Hecke observations forms an actual reopening.
headTail : ∀ {n} (v : Vec ℤ (suc n)) → head v ∷ tail v ≡ v
headTail (x ∷ xs) = refl

geometry : ∀ r → Fibre.CoarseFineReopening (Source r)
geometry r = record
  { Coarse = ℤ
  ; RelativeFine = Vec ℤ (observationTail r)
  ; coarse = λ x → head (encode r x)
  ; relativeFine = λ x → tail (encode r x)
  ; reopen = λ m ys → decode r (m ∷ ys)
  ; reopenExact = λ x → trans (cong (decode r) (headTail (encode r x))) (readback r x)
  }

sufficient : ∀ r {Outcome : Set} (consumer : Source r → Outcome) →
  Repair.ResidualRepair (Fibre.coarse (geometry r)) (Fibre.relativeFine (geometry r)) consumer
sufficient r consumer = record
  { jointSufficient = Repair.separatingObserverIsSufficientForEveryConsumer
      (Fibre.coarseFineObserverSeparating (geometry r)) consumer }

compiler : ∀ r → Compiler.OneStepCompiler (Source r) (Target r) (sourceStep r) (targetStep r)
compiler r = record { compile = encode r ; oneStepCommutes = stepCommutes r }

observable : ∀ r → Compiler.ObservableCompiler (Source r) (Target r) (Source r) (sourceStep r) (targetStep r)
observable r = record
  { stepCompiler = compiler r ; decode = decode r ; sourceReadout = λ x → x ; readoutCommutes = readback r }

traceReadback : ∀ r n (x : Source r) →
  decode r (Compiler.iterate n (targetStep r) (encode r x))
  ≡ Compiler.iterate n (sourceStep r) x
traceReadback r = Compiler.finiteTraceReadoutCorrect (observable r)

-- Exact image predicate; decoding an arbitrary inconsistent observation
-- is NOT acceptance. Require encode(decode y) = y.
Image : ∀ r → Target r → Set
Image r y = encode r (decode r y) ≡ y

encodedImage : ∀ r (x : Source r) → Image r (encode r x)
encodedImage r x = cong (encode r) (readback r x)

imageStep : ∀ r (y : Target r) → Image r y → Image r (targetStep r y)
imageStep r y h =
  trans (cong (encode r) (cong (decode r) (cong (targetStep r) (sym h))))
    (trans (cong (encode r) (trans
      (cong (decode r) (sym (stepCommutes r (decode r y))))
      (readback r (sourceStep r (decode r y)))))
      (trans (stepCommutes r (decode r y)) (cong (targetStep r) h)))

-- The p=71 minimal family includes a second action T5. Both image
-- blocks are transported directly, with the original T2/T5 commutator.
sourceStep5 : Source Rank.r14 → Source Rank.r14
sourceStep5 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ []) = ((((+ 2) * x2) + x6) ∷ ((((+ 3) * x1) + ((+ 2) * x3)) + x5) ∷ ((((+ 3) * x0) + ((+ 2) * x2)) + x3) ∷ (((((+ 2) * x1) + ((+ 2) * x2)) + ((+ 2) * x4)) + x5) ∷ (((((+ 2) * x3) + x4) + ((+ 2) * x5)) + x6) ∷ (((x1 + x3) + ((+ 2) * x4)) + ((+ 2) * x6)) ∷ (((((+ 3) * x0) + x4) + ((+ 2) * x5)) + ((+ 2) * x6)) ∷ [])

targetStep5 : Target Rank.r14 → Target Rank.r14
targetStep5 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ x10 ∷ x11 ∷ x12 ∷ x13 ∷ x14 ∷ []) = (((+ 6) * x0) ∷ (((+ 2) * x3) + x7) ∷ ((((+ 3) * x2) + ((+ 2) * x4)) + x6) ∷ ((((+ 3) * x1) + ((+ 2) * x3)) + x4) ∷ (((((+ 2) * x2) + ((+ 2) * x3)) + ((+ 2) * x5)) + x6) ∷ (((((+ 2) * x4) + x5) + ((+ 2) * x6)) + x7) ∷ (((x2 + x4) + ((+ 2) * x5)) + ((+ 2) * x7)) ∷ (((((+ 3) * x1) + x5) + ((+ 2) * x6)) + ((+ 2) * x7)) ∷ (((+ 2) * x10) + x14) ∷ ((((+ 3) * x9) + ((+ 2) * x11)) + x13) ∷ ((((+ 3) * x8) + ((+ 2) * x10)) + x11) ∷ (((((+ 2) * x9) + ((+ 2) * x10)) + ((+ 2) * x12)) + x13) ∷ (((((+ 2) * x11) + x12) + ((+ 2) * x13)) + x14) ∷ (((x9 + x11) + ((+ 2) * x12)) + ((+ 2) * x14)) ∷ (((((+ 3) * x8) + x12) + ((+ 2) * x13)) + ((+ 2) * x14)) ∷ [])

stepCommutes5 : ∀ (x : Source Rank.r14) →
  encode Rank.r14 (sourceStep5 x) ≡ targetStep5 (encode Rank.r14 x)
stepCommutes5 (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ [])
  rewrite RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((((((Κ (+ 2) ⊗ x2) ⊕ x6) ⊕ (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5)) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ x3)) ⊕ ((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5)) ⊕ ((((Κ (+ 2) ⊗ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ x6)) ⊕ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6))) ⊕ ((((Κ (+ 3) ⊗ x0) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ (Κ (+ 2) ⊗ x6))) , (Κ (+ 6) ⊗ ((((((x0 ⊕ x1) ⊕ x2) ⊕ x3) ⊕ x4) ⊕ x5) ⊕ x6)))) refl x0 x1 x2 x3 x4 x5 x6
  | RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5) , ((Κ (+ 2) ⊗ (x1 ⊕ x2)) ⊕ ((Κ (+ 2) ⊗ x4) ⊕ x5)))) refl x0 x1 x2 x3 x4 x5 x6
  | RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → ((((Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ x3)) ⊕ ((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5)) ⊕ ((((Κ (+ 2) ⊗ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ x6)) , (((Κ (+ 3) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4)) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5))) ⊕ ((x3 ⊕ x5) ⊕ x6)))) refl x0 x1 x2 x3 x4 x5 x6
  | RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ x3)) , (((Κ (+ 3) ⊗ x3) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ x2))) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5)))) refl x0 x1 x2 x3 x4 x5 x6
  | RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → ((((Κ (+ 3) ⊗ ((Κ (+ 2) ⊗ x2) ⊕ x6)) ⊕ (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5)) ⊕ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6))) , ((((Κ (+ 2) ⊗ (((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4)) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ x2))) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ ((x3 ⊕ x5) ⊕ x6)))) refl x0 x1 x2 x3 x4 x5 x6
  | RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5) ⊕ (Κ (+ 2) ⊗ ((((Κ (+ 3) ⊗ x0) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ (Κ (+ 2) ⊗ x6)))) , ((((Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5)) ⊕ (x1 ⊕ (Κ (+ 2) ⊗ x6))) ⊕ (Κ (+ 2) ⊗ ((x3 ⊕ x5) ⊕ x6))) ⊕ ((Κ (+ 2) ⊗ x4) ⊕ x5)))) refl x0 x1 x2 x3 x4 x5 x6
  | RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5) ⊕ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6))) ⊕ ((((Κ (+ 3) ⊗ x0) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ (Κ (+ 2) ⊗ x6))) , ((((((Κ (+ 2) ⊗ x2) ⊕ x3) ⊕ x4) ⊕ (((Κ (+ 3) ⊗ x0) ⊕ x1) ⊕ x5)) ⊕ (Κ (+ 2) ⊗ (x1 ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x4) ⊕ x5))))) refl x0 x1 x2 x3 x4 x5 x6
  | RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((Κ (+ 2) ⊗ ((((Κ (+ 2) ⊗ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ x6)) ⊕ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6))) , ((((Κ (+ 3) ⊗ x3) ⊕ (x1 ⊕ (Κ (+ 2) ⊗ x6))) ⊕ (Κ (+ 2) ⊗ ((x3 ⊕ x5) ⊕ x6))) ⊕ (Κ (+ 2) ⊗ ((Κ (+ 2) ⊗ x4) ⊕ x5))))) refl x0 x1 x2 x3 x4 x5 x6
  | RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ x3)) ⊕ ((((Κ (+ 3) ⊗ x0) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ (Κ (+ 2) ⊗ x6))) , ((Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ x3)) ⊕ ((((Κ (+ 3) ⊗ x0) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ (Κ (+ 2) ⊗ x6))))) refl x0 x1 x2 x3 x4 x5 x6
  | RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → ((((Κ (+ 3) ⊗ (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5)) ⊕ (Κ (+ 2) ⊗ ((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5))) ⊕ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6))) , (((Κ (+ 3) ⊗ (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5)) ⊕ (Κ (+ 2) ⊗ ((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5))) ⊕ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6))))) refl x0 x1 x2 x3 x4 x5 x6
  | RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → ((((Κ (+ 3) ⊗ ((Κ (+ 2) ⊗ x2) ⊕ x6)) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ x3))) ⊕ ((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5)) , (((Κ (+ 3) ⊗ ((Κ (+ 2) ⊗ x2) ⊕ x6)) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ x3))) ⊕ ((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5)))) refl x0 x1 x2 x3 x4 x5 x6
  | RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5)) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ x3))) ⊕ (Κ (+ 2) ⊗ ((((Κ (+ 2) ⊗ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ x6))) ⊕ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6))) , ((((Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5)) ⊕ (Κ (+ 2) ⊗ (((Κ (+ 3) ⊗ x0) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ x3))) ⊕ (Κ (+ 2) ⊗ ((((Κ (+ 2) ⊗ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ x6))) ⊕ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6))))) refl x0 x1 x2 x3 x4 x5 x6
  | RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((Κ (+ 2) ⊗ ((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5)) ⊕ ((((Κ (+ 2) ⊗ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ x6)) ⊕ (Κ (+ 2) ⊗ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ ((((Κ (+ 3) ⊗ x0) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ (Κ (+ 2) ⊗ x6))) , ((((Κ (+ 2) ⊗ ((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5)) ⊕ ((((Κ (+ 2) ⊗ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ x6)) ⊕ (Κ (+ 2) ⊗ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ ((((Κ (+ 3) ⊗ x0) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ (Κ (+ 2) ⊗ x6))))) refl x0 x1 x2 x3 x4 x5 x6
  | RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5) ⊕ ((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5)) ⊕ (Κ (+ 2) ⊗ ((((Κ (+ 2) ⊗ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ x6))) ⊕ (Κ (+ 2) ⊗ ((((Κ (+ 3) ⊗ x0) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ (Κ (+ 2) ⊗ x6)))) , ((((((Κ (+ 3) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x3)) ⊕ x5) ⊕ ((((Κ (+ 2) ⊗ x1) ⊕ (Κ (+ 2) ⊗ x2)) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ x5)) ⊕ (Κ (+ 2) ⊗ ((((Κ (+ 2) ⊗ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ x6))) ⊕ (Κ (+ 2) ⊗ ((((Κ (+ 3) ⊗ x0) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ (Κ (+ 2) ⊗ x6)))))) refl x0 x1 x2 x3 x4 x5 x6
  | RingZ.solve 7 (λ x0 x1 x2 x3 x4 x5 x6 → (((((Κ (+ 3) ⊗ ((Κ (+ 2) ⊗ x2) ⊕ x6)) ⊕ ((((Κ (+ 2) ⊗ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ x6)) ⊕ (Κ (+ 2) ⊗ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ (Κ (+ 2) ⊗ ((((Κ (+ 3) ⊗ x0) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ (Κ (+ 2) ⊗ x6)))) , ((((Κ (+ 3) ⊗ ((Κ (+ 2) ⊗ x2) ⊕ x6)) ⊕ ((((Κ (+ 2) ⊗ x3) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ x6)) ⊕ (Κ (+ 2) ⊗ (((x1 ⊕ x3) ⊕ (Κ (+ 2) ⊗ x4)) ⊕ (Κ (+ 2) ⊗ x6)))) ⊕ (Κ (+ 2) ⊗ ((((Κ (+ 3) ⊗ x0) ⊕ x4) ⊕ (Κ (+ 2) ⊗ x5)) ⊕ (Κ (+ 2) ⊗ x6)))))) refl x0 x1 x2 x3 x4 x5 x6
  = refl

data Mark71 : Set where
  degree2 degree5 : Mark71

sourceMarked : Mark71 → Source Rank.r14 → Source Rank.r14
sourceMarked degree2 = sourceStep Rank.r14
sourceMarked degree5 = sourceStep5

targetMarked : Mark71 → Target Rank.r14 → Target Rank.r14
targetMarked degree2 = targetStep Rank.r14
targetMarked degree5 = targetStep5

markedStepCommutes : ∀ l x → encode Rank.r14 (sourceMarked l x)
  ≡ targetMarked l (encode Rank.r14 x)
markedStepCommutes degree2 = stepCommutes Rank.r14
markedStepCommutes degree5 = stepCommutes5

-- Arbitrary alternating finite words, not just repeated powers.
runSource : List.List Mark71 → Source Rank.r14 → Source Rank.r14
runSource List.[] x = x
runSource (l List.∷ ls) x = runSource ls (sourceMarked l x)

runTarget : List.List Mark71 → Target Rank.r14 → Target Rank.r14
runTarget List.[] y = y
runTarget (l List.∷ ls) y = runTarget ls (targetMarked l y)

wordCommutes : ∀ ls x → encode Rank.r14 (runSource ls x)
  ≡ runTarget ls (encode Rank.r14 x)
wordCommutes List.[] x = refl
wordCommutes (l List.∷ ls) x = trans (wordCommutes ls (sourceMarked l x))
  (cong (runTarget ls) (markedStepCommutes l x))

wordReadback : ∀ ls x → decode Rank.r14 (runTarget ls (encode Rank.r14 x))
  ≡ runSource ls x
wordReadback ls x = trans (cong (decode Rank.r14) (sym (wordCommutes ls x)))
  (readback Rank.r14 (runSource ls x))
