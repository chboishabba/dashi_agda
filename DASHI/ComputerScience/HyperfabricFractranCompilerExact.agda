module DASHI.ComputerScience.HyperfabricFractranCompilerExact where

-- Conway FRACTRAN: ordered first fraction with integral product.
-- Classical counter machine and prime exponent encodings retain prior-art
-- attribution. DASHI source application under Johl Brown's 2026-12-01
-- universality direction; agent-assisted proof source, not kernel accepted.
-- Reuse actual FRACDASH first-applicable and guarded edge semantics.
-- A boundary/branch control tag denotes ONE prime exponent = 1; distinct
-- intermediate tags avoid cancellation of the guard on a self jump.
-- This owner proves the exponent chart. Integer prime realization is a
-- separate explicit obligation, not made true by the name of a tag.

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.ComputerScience.HyperfabricBalancedCounterExact as B
import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as C
import DASHI.ComputerScience.HyperfabricCM2UniversalityAdapterExact as CM
import DASHI.ComputerScience.HyperfabricBalancedExecutionExact as E
import DASHI.Programmes.FRACDASHNumericInterpreterTargetExact as F
import DASHI.Interop.VerifiedFractranCrankPipeline as Pipeline

data Phase : Set where
  boundary first second : Phase

data Effect : Set where
  keep growA growB takeA takeB : Effect

record State : Set where
  constructor state
  field
    pc : Nat
    phase : Phase
    a b : B.Counter
open State public

encode : C.Config → State
encode (C.cfg q x y) = state q boundary (B.encode x) (B.encode y)

decode : State → Maybe C.Config
decode (state q boundary x y) = just (C.cfg q (B.decode x) (B.decode y))
decode (state q first x y) = nothing
decode (state q second x y) = nothing

decodeEncode : (s : C.Config) → decode (encode s) ≡ just s
decodeEncode (C.cfg q a b) rewrite B.decodeEncode a | B.decodeEncode b = refl

natEq : Nat → Nat → Bool
natEq zero zero = true
natEq zero (suc y) = false
natEq (suc x) zero = false
natEq (suc x) (suc y) = natEq x y

natRefl : (n : Nat) → natEq n n ≡ true
natRefl zero = refl
natRefl (suc n) = natRefl n

eqEarlier : (n k : Nat) → natEq (suc (n + k)) n ≡ false
eqEarlier zero k = refl
eqEarlier (suc n) k = eqEarlier n k

eqBelow : ∀ {q offset} → q < offset → natEq q offset ≡ false
eqBelow {zero} {suc offset} h = refl
eqBelow {suc q} {suc offset} (s≤s h) = eqBelow h

phaseEq : Phase → Phase → Bool
phaseEq boundary boundary = true
phaseEq first first = true
phaseEq second second = true
phaseEq _ _ = false

and : Bool → Bool → Bool
and false b = false
and true b = b

guard : Effect → State → Bool
guard keep s = true
guard growA s = true
guard growB s = true
guard takeA (state q p B.empty y) = false
guard takeA (state q p (B.positive x) y) = true
guard takeB (state q p x B.empty) = false
guard takeB (state q p x (B.positive y)) = true

updateA : Effect → B.Counter → B.Counter
updateA growA = B.inc
updateA takeA = B.borrow
updateA _ = λ x → x

updateB : Effect → B.Counter → B.Counter
updateB growB = B.inc
updateB takeB = B.borrow
updateB _ = λ x → x

record Rule : Set where
  constructor rule
  field
    sourcePC : Nat
    sourcePhase : Phase
    targetPC : Nat
    targetPhase : Phase
    effect : Effect
open Rule public

enabled : State → Rule → Bool
enabled s r = and (natEq (pc s) (sourcePC r))
  (and (phaseEq (phase s) (sourcePhase r)) (guard (effect r) s))

Applies : State → Rule → Set
Applies s r = enabled s r ≡ true

apply : State → Rule → State
apply s r = state (targetPC r) (targetPhase r)
  (updateA (effect r) (a s)) (updateB (effect r) (b s))

scan : List Rule → State → Maybe State
scan [] s = nothing
scan (r ∷ rs) s with enabled s r
... | true = just (apply s r)
... | false = scan rs s

falseNotTrue : false ≡ true → ⊥
falseNotTrue ()

justInjective : ∀ {X : Set} {x y : X} → just x ≡ just y → x ≡ y
justInjective refl = refl

scanSound : (rs : List Rule) (s t : State) →
  scan rs s ≡ just t → F.FirstApplicableStep Applies apply rs s t
scanSound [] s t ()
scanSound (r ∷ rs) s t eq with enabled s r in guardEq
... | true = subst (λ u → F.FirstApplicableStep Applies apply (r ∷ rs) s u)
               (justInjective eq) (F.choose-head guardEq)
... | false = F.skip-head (λ yes → falseNotTrue (trans (sym guardEq) yes))
                (scanSound rs s t eq)

scanComplete : ∀ {rs s t} → F.FirstApplicableStep Applies apply rs s t →
  scan rs s ≡ just t
scanComplete (F.choose-head yes) rewrite yes = refl
scanComplete (F.skip-head {rule = r} {state = s} no tail)
  with enabled s r in eq
... | true = ⊥-elim (no eq)
... | false = scanComplete tail

orElse : Maybe State → Maybe State → Maybe State
orElse nothing y = y
orElse (just x) y = just x

scanAppend : (xs ys : List Rule) (s : State) →
  scan (F.append xs ys) s ≡ orElse (scan xs s) (scan ys s)
scanAppend [] ys s = refl
scanAppend (x ∷ xs) ys s with enabled s x
... | true = refl
... | false = scanAppend xs ys s

-- Positive decrement is before the unconditional fallback. No negative
-- zero-test is smuggled into fraction applicability. Each phase has a
-- distinct prime identity even if targetPC = sourcePC.
pair : Nat → Phase → Nat → Effect → List Rule
pair q m dest e =
  rule q boundary q m e ∷ rule q m dest boundary keep ∷ []

block : C.Instruction → Nat → List Rule
block (C.incA dest) q = pair q first dest growA
block (C.incB dest) q = pair q first dest growB
block (C.jump dest) q = pair q first dest keep
block (C.decA yes no) q =
  F.append (pair q first yes takeA) (pair q second no keep)
block (C.decB yes no) q =
  F.append (pair q first yes takeB) (pair q second no keep)
block C.stop q = []

compileFrom : Nat → C.Program → List Rule
compileFrom q [] = []
compileFrom q (i ∷ is) = F.append (block i q) (compileFrom (suc q) is)

compile : C.Program → List Rule
compile = compileFrom zero

pairMiss : (q : Nat) (m : Phase) (dest : Nat) (e : Effect) (s : State) →
  natEq (pc s) q ≡ false → scan (pair q m dest e) s ≡ nothing
pairMiss q m dest e s miss rewrite miss = refl

blockMiss : (i : C.Instruction) (q : Nat) (s : State) →
  natEq (pc s) q ≡ false → scan (block i q) s ≡ nothing
blockMiss (C.incA dest) q s miss = pairMiss q first dest growA s miss
blockMiss (C.incB dest) q s miss = pairMiss q first dest growB s miss
blockMiss (C.jump dest) q s miss = pairMiss q first dest keep s miss
blockMiss (C.decA yes no) q s miss
  rewrite scanAppend (pair q first yes takeA) (pair q second no keep) s
        | pairMiss q first yes takeA s miss | pairMiss q second no keep s miss = refl
blockMiss (C.decB yes no) q s miss
  rewrite scanAppend (pair q first yes takeB) (pair q second no keep) s
        | pairMiss q first yes takeB s miss | pairMiss q second no keep s miss = refl
blockMiss C.stop q s miss = refl

laterMiss : (p : C.Program) (offset : Nat) (s : State) →
  pc s < offset → scan (compileFrom offset p) s ≡ nothing
laterMiss [] offset s below = refl
laterMiss (i ∷ is) offset s below
  rewrite scanAppend (block i offset) (compileFrom (suc offset) is) s
        | blockMiss i offset s (eqBelow below) =
  laterMiss is (suc offset) s (≤-step below)

orElseNothing : (m : Maybe State) → orElse m nothing ≡ m
orElseNothing nothing = refl
orElseNothing (just x) = refl

-- Actual global scan restricts to exactly the block for the active
-- prime address. This is not an alternative per-row scheduler.
scanAt : (p : C.Program) (offset k : Nat) (ph : Phase) (x y : B.Counter) →
  scan (compileFrom offset p) (state (offset + k) ph x y)
  ≡ scan (block (C.fetch p k) (offset + k)) (state (offset + k) ph x y)
scanAt [] offset k ph x y = refl
scanAt (i ∷ is) offset zero ph x y
  rewrite +-identityʳ offset
        | scanAppend (block i offset) (compileFrom (suc offset) is) (state offset ph x y)
        | laterMiss is (suc offset) (state offset ph x y) (s≤s ≤-refl) =
  orElseNothing (scan (block i offset) (state offset ph x y))
scanAt (i ∷ is) offset (suc k) ph x y
  rewrite +-suc offset k
        | scanAppend (block i offset) (compileFrom (suc offset) is) (state (suc (offset + k)) ph x y)
        | blockMiss i offset (state (suc (offset + k)) ph x y) (eqEarlier offset k) =
  scanAt is (suc offset) k ph x y

step : C.Program → State → Maybe State
step p = scan (compile p)

stepAt : (p : C.Program) (q : Nat) (ph : Phase) (x y : B.Counter) →
  step p (state q ph x y) ≡ scan (block (C.fetch p q) q) (state q ph x y)
stepAt p q ph x y = scanAt p zero q ph x y

two : C.Program → State → Maybe State
two p s with step p s
... | nothing = nothing
... | just t = step p t

-- Compute two actual fraction applications in a single selected block.
-- The second sees the original pc but a different prime tag.
localTwo : C.Instruction → Nat → B.Counter → B.Counter → Maybe State
localTwo i q x y with scan (block i q) (state q boundary x y)
... | nothing = nothing
... | just t = scan (block i q) t

localCorrect : (i : C.Instruction) (q x y : Nat) →
  localTwo i q (B.encode x) (B.encode y) ≡ E.mapMaybe encode (C.reference i (C.cfg q x y))
localCorrect (C.incA dest) q x y rewrite natRefl q = refl
localCorrect (C.incB dest) q x y rewrite natRefl q = refl
localCorrect (C.jump dest) q x y rewrite natRefl q = refl
localCorrect (C.decA yes no) q zero y rewrite natRefl q = refl
localCorrect (C.decA yes no) q (suc x) y rewrite natRefl q | B.predInc (B.encode x) = refl
localCorrect (C.decB yes no) q x zero rewrite natRefl q = refl
localCorrect (C.decB yes no) q x (suc y) rewrite natRefl q | B.predInc (B.encode y) = refl
localCorrect C.stop q x y = refl

-- The first and second real global scans both select the same original
-- instruction row; its intermediate control prime is not the boundary.
macroAt : (p : C.Program) (i : C.Instruction) (q x y : Nat) →
  C.fetch p q ≡ i →
  two p (encode (C.cfg q x y)) ≡ E.mapMaybe encode (C.reference i (C.cfg q x y))
macroAt p (C.incA dest) q x y eq
  rewrite stepAt p q boundary (B.encode x) (B.encode y) | eq | natRefl q
        | stepAt p q first (B.inc (B.encode x)) (B.encode y) | eq | natRefl q = refl
macroAt p (C.incB dest) q x y eq
  rewrite stepAt p q boundary (B.encode x) (B.encode y) | eq | natRefl q
        | stepAt p q first (B.encode x) (B.inc (B.encode y)) | eq | natRefl q = refl
macroAt p (C.jump dest) q x y eq
  rewrite stepAt p q boundary (B.encode x) (B.encode y) | eq | natRefl q
        | stepAt p q first (B.encode x) (B.encode y) | eq | natRefl q = refl
macroAt p (C.decA yes no) q zero y eq
  rewrite stepAt p q boundary B.empty (B.encode y) | eq | natRefl q
        | stepAt p q second B.empty (B.encode y) | eq | natRefl q = refl
macroAt p (C.decA yes no) q (suc x) y eq
  rewrite stepAt p q boundary (B.encode (suc x)) (B.encode y) | eq | natRefl q | B.predInc (B.encode x)
        | stepAt p q first (B.encode x) (B.encode y) | eq | natRefl q = refl
macroAt p (C.decB yes no) q x zero eq
  rewrite stepAt p q boundary (B.encode x) B.empty | eq | natRefl q
        | stepAt p q second (B.encode x) B.empty | eq | natRefl q = refl
macroAt p (C.decB yes no) q x (suc y) eq
  rewrite stepAt p q boundary (B.encode x) (B.encode (suc y)) | eq | natRefl q | B.predInc (B.encode y)
        | stepAt p q first (B.encode x) (B.encode y) | eq | natRefl q = refl
macroAt p C.stop q x y eq
  rewrite stepAt p q boundary (B.encode x) (B.encode y) | eq = refl

macroCorrect : (p : C.Program) (s : C.Config) →
  two p (encode s) ≡ E.mapMaybe encode (C.referenceStep p s)
macroCorrect p (C.cfg q x y) = macroAt p (C.fetch p q) q x y refl

cm2MacroCorrect : (p : CM.CM2Program) (s : C.Config) →
  two (CM.compile p) (encode s) ≡ E.mapMaybe encode (CM.cm2Step p s)
cm2MacroCorrect p s = trans (macroCorrect (CM.compile p) s)
  (cong (E.mapMaybe encode) (CM.referenceCorrect p s))
