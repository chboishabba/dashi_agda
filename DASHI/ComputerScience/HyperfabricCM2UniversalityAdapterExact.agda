module DASHI.ComputerScience.HyperfabricCM2UniversalityAdapterExact where

-- Exact instruction-set adapter for Andrej Dudenhefner,
-- Certified Decision Procedures for Two-Counter Machines, FSCD 2022,
-- Definition 2 and Theorem 6, DOI 10.4230/LIPIcs.FSCD.2022.16.
-- CM2 increments fall through; positive decrements jump, zero falls
-- through. Out-of-range control has no step. Do not conflate this with
-- weaker two-counter instruction sets that have decidable halting.
-- The external universality theorem is attributed, not imported as an
-- Agda proof. The actual local compiler and simulation are constructed.

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as C
import DASHI.ComputerScience.HyperfabricGuardedStalkComputationExact as G

data CM2Instruction : Set where
  inc0 inc1 : CM2Instruction
  dec0 dec1 : Nat → CM2Instruction

CM2Program : Set
CM2Program = List CM2Instruction

lookup : CM2Program → Nat → Maybe CM2Instruction
lookup [] q = nothing
lookup (i ∷ is) zero = just i
lookup (i ∷ is) (suc q) = lookup is q

translate : Nat → CM2Instruction → C.Instruction
translate pc inc0 = C.incA (suc pc)
translate pc inc1 = C.incB (suc pc)
translate pc (dec0 q) = C.decA q (suc pc)
translate pc (dec1 q) = C.decB q (suc pc)

translateMaybe : Nat → Maybe CM2Instruction → C.Instruction
translateMaybe pc nothing = C.stop
translateMaybe pc (just i) = translate pc i

compileFrom : Nat → CM2Program → C.Program
compileFrom pc [] = []
compileFrom pc (i ∷ is) = translate pc i ∷ compileFrom (suc pc) is

compile : CM2Program → C.Program
compile = compileFrom zero

fetchCorrect : (offset : Nat) (p : CM2Program) (k : Nat) →
  C.fetch (compileFrom offset p) k ≡ translateMaybe (offset + k) (lookup p k)
fetchCorrect offset [] k = refl
fetchCorrect offset (i ∷ is) zero rewrite +-identityʳ offset = refl
fetchCorrect offset (i ∷ is) (suc k)
  rewrite fetchCorrect (suc offset) is k | +-suc offset k = refl

-- Independent CM2 transition, with absence of instruction as halt.
execute : Maybe CM2Instruction → C.Config → Maybe C.Config
execute nothing s = nothing
execute (just inc0) (C.cfg p a b) = just (C.cfg (suc p) (suc a) b)
execute (just inc1) (C.cfg p a b) = just (C.cfg (suc p) a (suc b))
execute (just (dec0 q)) (C.cfg p zero b) = just (C.cfg (suc p) zero b)
execute (just (dec0 q)) (C.cfg p (suc a) b) = just (C.cfg q a b)
execute (just (dec1 q)) (C.cfg p a zero) = just (C.cfg (suc p) a zero)
execute (just (dec1 q)) (C.cfg p a (suc b)) = just (C.cfg q a b)

cm2Step : CM2Program → C.Config → Maybe C.Config
cm2Step p s = execute (lookup p (C.control s)) s

translationCorrect : (i : Maybe CM2Instruction) (s : C.Config) →
  C.reference (translateMaybe (C.control s) i) s ≡ execute i s
translationCorrect nothing s = refl
translationCorrect (just inc0) (C.cfg p a b) = refl
translationCorrect (just inc1) (C.cfg p a b) = refl
translationCorrect (just (dec0 q)) (C.cfg p zero b) = refl
translationCorrect (just (dec0 q)) (C.cfg p (suc a) b) = refl
translationCorrect (just (dec1 q)) (C.cfg p a zero) = refl
translationCorrect (just (dec1 q)) (C.cfg p a (suc b)) = refl

referenceCorrect : (p : CM2Program) (s : C.Config) →
  C.referenceStep (compile p) s ≡ cm2Step p s
referenceCorrect p s rewrite fetchCorrect zero p (C.control s) =
  translationCorrect (lookup p (C.control s)) s

geometryCorrect : (p : CM2Program) (s : C.Config) →
  G.spatialStep (compile p) s ≡ cm2Step p s
geometryCorrect p s =
  trans (G.spatialReference (compile p) s) (referenceCorrect p s)

module WholeSimulation (p : CM2Program) where
  module Source = C.Partial C.Config (cm2Step p)
  module Target = C.Partial C.Config (G.spatialStep (compile p))

  liftCorrect : (s : Maybe C.Config) → Target.liftStep s ≡ Source.liftStep s
  liftCorrect nothing = refl
  liftCorrect (just s) = geometryCorrect p s

  allTime : (seed : C.Config) (n : Nat) → Target.at seed n ≡ Source.at seed n
  allTime seed zero = refl
  allTime seed (suc n) =
    trans (cong Target.liftStep (allTime seed n)) (liftCorrect (Source.at seed n))

  haltsForward : ∀ {seed} → Source.Halts seed → Target.Halts seed
  haltsForward {seed} (n , eq) = n , trans (allTime seed n) eq

  haltsBackward : ∀ {seed} → Target.Halts seed → Source.Halts seed
  haltsBackward {seed} (n , eq) = n , trans (sym (allTime seed n)) eq

  divergesForward : ∀ {seed} → Source.Diverges seed → Target.Diverges seed
  divergesForward {seed} live n with live n
  ... | x , eq = x , trans (allTime seed n) eq

  divergesBackward : ∀ {seed} → Target.Diverges seed → Source.Diverges seed
  divergesBackward {seed} live n with live n
  ... | x , eq = x , trans (sym (allTime seed n)) eq

  wholeAt : (seed : C.Config) (n : Nat) →
    Target.H.pointAt (Target.whole seed) n ≡ Source.at seed n
  wholeAt seed n = trans (Target.encloseAt seed n) (allTime seed n)
