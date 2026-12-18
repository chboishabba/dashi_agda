module DASHI.ArithmeticGeometry.SignedGliderReturnExact where

-- DASHI extension, 18 December 2026, following d2d391cb.
-- DASHI PR 93, TernaryLifeGame (951b0556821775e344cbba7052db9a9e2fd07c07)
-- and scripts/ternary_life_game.py (c88a4af8d55f5ac2df24f4a0ed2caaa413d059ec).
-- Conway support and coordinate order from scripts/check_ssp15_life_compiler_20261212.py.
-- See Docs/proofs/SignedGliderReturn.md for attribution and scope.
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import DASHI.Algebra.BalancedTernary using (Trit; zero; pos; neg)
import DASHI.Dynamics.TernaryLifeGame as Life
import DASHI.Core.AttributedSourceCore as A
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.ArithmeticGeometry.GliderConsumerExact as C

performance : A.AttributedSource
performance = A.mkNoDOISource "Johl Brown (self-identified) and Ryan Hendrix (displayed)"
  "Performance discussion" "image(20261218-045217).webp" "received 2026-12-18"
  "" A.communitySource "Motivation to separate state counts from runtime" A.controlledAttribution

typing : A.AttributedSource
typing = A.mkNoDOISource "KyleCurham and Ryan Hendrix (displayed)"
  "Common endomorphism space" "image(20261218-045622).webp" "received 2026-12-18"
  "" A.communitySource "Question and response only. Matrix control is DASHI work" A.controlledAttribution

-- Signs on the five occupied cells sorted by (x,y). The binary support
-- and the eight birth neighbourhoods are checked separately by Python.
data Five : Set where
  five : Bool → Bool → Bool → Bool → Bool → Five

data Code : Set where
  pair : Bool → Bool → Code

bit : Bool → Nat
bit true = 1
bit false = 0

opposite : Bool → Bool
opposite true = false
opposite false = true

positive : Trit → Bool
positive pos = true
positive neg = false
positive zero = false

birth : Bool → Bool → Bool → Bool
birth a b c = positive (Life.classicTransition
  (Life.observe zero (bit a + bit b + bit c)
    (bit (opposite a) + bit (opposite b) + bit (opposite c))))

p₀ p₁ p₂ p₃ : Five → Five
p₀ (five a b c d e) = five (birth a b c) c (birth a c e) d e
p₁ (five a b c d e) = five (birth a b c) c d e (birth b c e)
p₂ (five a b c d e) = five (birth a c d) b d e (birth c d e)
p₃ (five a b c d e) = five b (birth a c e) d e (birth c d e)

period : Five → Five
period x = p₃ (p₂ (p₁ (p₀ x)))

prefix : Five → Code
prefix (five a b c d e) = pair a b

expand : Code → Five
expand (pair a b) = five a b a b b

fixed : (c : Code) → period (expand c) ≡ expand c
fixed (pair false false) = refl
fixed (pair false true) = refl
fixed (pair true false) = refl
fixed (pair true true) = refl

code : Five → Code
code x = prefix (period x)

shape : (x : Five) → period x ≡ expand (code x)
shape (five false false false false false ) = refl
shape (five false false false false true ) = refl
shape (five false false false true false ) = refl
shape (five false false false true true ) = refl
shape (five false false true false false ) = refl
shape (five false false true false true ) = refl
shape (five false false true true false ) = refl
shape (five false false true true true ) = refl
shape (five false true false false false ) = refl
shape (five false true false false true ) = refl
shape (five false true false true false ) = refl
shape (five false true false true true ) = refl
shape (five false true true false false ) = refl
shape (five false true true false true ) = refl
shape (five false true true true false ) = refl
shape (five false true true true true ) = refl
shape (five true false false false false ) = refl
shape (five true false false false true ) = refl
shape (five true false false true false ) = refl
shape (five true false false true true ) = refl
shape (five true false true false false ) = refl
shape (five true false true false true ) = refl
shape (five true false true true false ) = refl
shape (five true false true true true ) = refl
shape (five true true false false false ) = refl
shape (five true true false false true ) = refl
shape (five true true false true false ) = refl
shape (five true true false true true ) = refl
shape (five true true true false false ) = refl
shape (five true true true false true ) = refl
shape (five true true true true false ) = refl
shape (five true true true true true ) = refl

idempotent : (x : Five) → period (period x) ≡ period x
idempotent x rewrite shape x = fixed (code x)

descent : D.FactorsThrough code period
descent = F.factorizedRefinement expand shape

module Stable = C.Weld code period descent
