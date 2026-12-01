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


------------------------------------------------------------------------
-- Explicit exponent-vector view of the very same fractions.
------------------------------------------------------------------------

data Lane : Set where
  primeA primeB : Lane
  controlPrime : Nat → Phase → Lane

bit : Bool → Nat
bit false = zero
bit true = 1

controlExponent : Nat → Phase → Nat → Phase → Nat
controlExponent q ph k kh = bit (and (natEq q k) (phaseEq ph kh))

exponent : State → Lane → Nat
exponent s primeA = B.decode (a s)
exponent s primeB = B.decode (b s)
exponent s (controlPrime q ph) = controlExponent (pc s) (phase s) q ph

growACount : Effect → Nat
growACount growA = 1
growACount _ = zero

growBCount : Effect → Nat
growBCount growB = 1
growBCount _ = zero

takeACount : Effect → Nat
takeACount takeA = 1
takeACount _ = zero

takeBCount : Effect → Nat
takeBCount takeB = 1
takeBCount _ = zero

numerator : Rule → Lane → Nat
numerator r primeA = growACount (effect r)
numerator r primeB = growBCount (effect r)
numerator r (controlPrime q ph) =
  controlExponent (targetPC r) (targetPhase r) q ph

denominator : Rule → Lane → Nat
denominator r primeA = takeACount (effect r)
denominator r primeB = takeBCount (effect r)
denominator r (controlPrime q ph) =
  controlExponent (sourcePC r) (sourcePhase r) q ph

fractionVector : Rule → Pipeline.FractionVector Lane
fractionVector r = record { numerator = numerator r ; denominator = denominator r }

andLeft : ∀ {x y} → and x y ≡ true → x ≡ true
andLeft {false} ()
andLeft {true} eq = refl

andRight : ∀ {x y} → and x y ≡ true → y ≡ true
andRight {false} ()
andRight {true} eq = eq

natSound : ∀ {x y} → natEq x y ≡ true → x ≡ y
natSound {zero} {zero} eq = refl
natSound {zero} {suc y} ()
natSound {suc x} {zero} ()
natSound {suc x} {suc y} eq = cong suc (natSound eq)

phaseSound : ∀ {x y} → phaseEq x y ≡ true → x ≡ y
phaseSound {boundary} {boundary} eq = refl
phaseSound {boundary} {first} ()
phaseSound {boundary} {second} ()
phaseSound {first} {boundary} ()
phaseSound {first} {first} eq = refl
phaseSound {first} {second} ()
phaseSound {second} {boundary} ()
phaseSound {second} {first} ()
phaseSound {second} {second} eq = refl

sourcePCExact : (s : State) (r : Rule) → Applies s r → pc s ≡ sourcePC r
sourcePCExact s r yes = natSound (andLeft {natEq (pc s) (sourcePC r)} {and (phaseEq (phase s) (sourcePhase r)) (guard (effect r) s)} yes)

sourcePhaseExact : (s : State) (r : Rule) → Applies s r → phase s ≡ sourcePhase r
sourcePhaseExact s r yes = phaseSound
  (andLeft {phaseEq (phase s) (sourcePhase r)} {guard (effect r) s}
    (andRight {natEq (pc s) (sourcePC r)} {and (phaseEq (phase s) (sourcePhase r)) (guard (effect r) s)} yes))

guardExact : (s : State) (r : Rule) → Applies s r → guard (effect r) s ≡ true
guardExact s r yes =
  andRight {phaseEq (phase s) (sourcePhase r)} {guard (effect r) s}
    (andRight {natEq (pc s) (sourcePC r)} {and (phaseEq (phase s) (sourcePhase r)) (guard (effect r) s)} yes)

-- Counter exponent conservation is exactly the donor guarded-update law.
balanceA : (e : Effect) (s : State) → guard e s ≡ true →
  B.decode (updateA e (a s)) + takeACount e ≡ B.decode (a s) + growACount e
balanceA keep s yes = refl
balanceA growA s yes rewrite B.decodeInc (a s) | +-identityʳ (suc (B.decode (a s))) | +-suc (B.decode (a s)) zero | +-identityʳ (B.decode (a s)) = refl
balanceA growB s yes = refl
balanceA takeA (state q ph B.empty y) ()
balanceA takeA (state q ph (B.positive x) y) yes
  rewrite B.decodePredP x | +-suc (B.rankP x) zero | +-identityʳ (B.rankP x) = refl
balanceA takeB s yes = refl

balanceB : (e : Effect) (s : State) → guard e s ≡ true →
  B.decode (updateB e (b s)) + takeBCount e ≡ B.decode (b s) + growBCount e
balanceB keep s yes = refl
balanceB growA s yes = refl
balanceB growB s yes rewrite B.decodeInc (b s) | +-identityʳ (suc (B.decode (b s))) | +-suc (B.decode (b s)) zero | +-identityʳ (B.decode (b s)) = refl
balanceB takeA s yes = refl
balanceB takeB (state q ph x B.empty) ()
balanceB takeB (state q ph x (B.positive y)) yes
  rewrite B.decodePredP y | +-suc (B.rankP y) zero | +-identityʳ (B.rankP y) = refl

guardedUpdate : (s : State) (r : Rule) → Applies s r → (l : Lane) →
  exponent (apply s r) l + denominator r l ≡ exponent s l + numerator r l
guardedUpdate s r yes primeA = balanceA (effect r) s (guardExact s r yes)
guardedUpdate s r yes primeB = balanceB (effect r) s (guardExact s r yes)
guardedUpdate s r yes (controlPrime q ph)
  rewrite sourcePCExact s r yes | sourcePhaseExact s r yes =
  +-comm (numerator r (controlPrime q ph)) (denominator r (controlPrime q ph))

------------------------------------------------------------------------
-- Whole microhistory and exact macro-boundary decoding.
------------------------------------------------------------------------

module Simulation (p : CM.CM2Program) where
  module Source = C.Partial C.Config (CM.cm2Step p)
  module Micro = C.Partial State (step (CM.compile p))
  module Macro = C.Partial State (two (CM.compile p))

  liftCorrect : (s : Maybe C.Config) →
    Macro.liftStep (E.mapMaybe encode s) ≡ E.mapMaybe encode (Source.liftStep s)
  liftCorrect nothing = refl
  liftCorrect (just s) = cm2MacroCorrect p s

  allTime : (s : C.Config) (n : Nat) →
    Macro.at (encode s) n ≡ E.mapMaybe encode (Source.at s n)
  allTime s zero = refl
  allTime s (suc n) =
    trans (cong Macro.liftStep (allTime s n)) (liftCorrect (Source.at s n))

  double : Nat → Nat
  double zero = zero
  double (suc n) = suc (suc (double n))

  doubleLift : (s : Maybe State) →
    Micro.liftStep (Micro.liftStep s) ≡ Macro.liftStep s
  doubleLift nothing = refl
  doubleLift (just s) with step (CM.compile p) s
  ... | nothing = refl
  ... | just t = refl

  atEven : (s : State) (n : Nat) → Micro.at s (double n) ≡ Macro.at s n
  atEven s zero = refl
  atEven s (suc n) =
    trans (cong (λ v → Micro.liftStep (Micro.liftStep v)) (atEven s n))
          (doubleLift (Macro.at s n))

  microBoundary : (s : C.Config) (n : Nat) →
    Micro.at (encode s) (double n) ≡ E.mapMaybe encode (Source.at s n)
  microBoundary s n = trans (atEven (encode s) n) (allTime s n)

  wholeBoundary : (s : C.Config) (n : Nat) →
    Micro.H.pointAt (Micro.whole (encode s)) (double n) ≡ E.mapMaybe encode (Source.at s n)
  wholeBoundary s n = trans (Micro.encloseAt (encode s) (double n)) (microBoundary s n)

  decodeMaybe : Maybe State → Maybe C.Config
  decodeMaybe nothing = nothing
  decodeMaybe (just s) = decode s

  decodeMap : (s : Maybe C.Config) → decodeMaybe (E.mapMaybe encode s) ≡ s
  decodeMap nothing = refl
  decodeMap (just s) = decodeEncode s

  decodedBoundary : (s : C.Config) (n : Nat) →
    decodeMaybe (Micro.at (encode s) (double n)) ≡ Source.at s n
  decodedBoundary s n = trans (cong decodeMaybe (microBoundary s n)) (decodeMap (Source.at s n))

  sourceHaltToMicro : ∀ {s} → Source.Halts s → Micro.Halts (encode s)
  sourceHaltToMicro {s} (n , eq) =
    double n , trans (microBoundary s n) (cong (E.mapMaybe encode) eq)

  -- If a microhistory is halted it stays halted at every later step.
  nextNothing : (s : State) (n : Nat) →
    Micro.at s n ≡ nothing → Micro.at s (suc n) ≡ nothing
  nextNothing s n eq = cong Micro.liftStep eq

  extendNothing : (s : State) (k extra : Nat) →
    Micro.at s k ≡ nothing → Micro.at s (k + extra) ≡ nothing
  extendNothing s k zero halted rewrite +-identityʳ k = halted
  extendNothing s k (suc extra) halted rewrite +-suc k extra =
    nextNothing s (k + extra) (extendNothing s k extra halted)

  doubleIsSum : (n : Nat) → double n ≡ n + n
  doubleIsSum zero = refl
  doubleIsSum (suc n) rewrite +-suc n n | doubleIsSum n = refl

  microHaltToSource : ∀ {s} → Micro.Halts (encode s) → Source.Halts s
  microHaltToSource {s} (n , eq) =
    n , trans (sym (decodedBoundary s n))
      (cong decodeMaybe (trans (cong (Micro.at (encode s)) (doubleIsSum n))
        (extendNothing (encode s) n n eq)))

  sourceDivergesToMicro : ∀ {s} → Source.Diverges s → Micro.Diverges (encode s)
  sourceDivergesToMicro {s} live =
    Micro.noHaltImpliesDivergence {seed = encode s}
      (λ halted → Source.divergenceExcludesHalt {seed = s} live (microHaltToSource {s} halted))

  microDivergesToSource : ∀ {s} → Micro.Diverges (encode s) → Source.Diverges s
  microDivergesToSource {s} live =
    Source.noHaltImpliesDivergence {seed = s}
      (λ halted → Micro.divergenceExcludesHalt {seed = encode s} live (sourceHaltToMicro {s} halted))


  -- Terminal output is the last active boundary state, not the absorbed
  -- nothing marker. The compiler cannot halt halfway through a macro.
  refNoStep : (i : C.Instruction) (s : C.Config) →
    C.reference i s ≡ nothing → i ≡ C.stop
  refNoStep (C.incA q) (C.cfg pc a b) ()
  refNoStep (C.incB q) (C.cfg pc a b) ()
  refNoStep (C.jump q) (C.cfg pc a b) ()
  refNoStep (C.decA yes no) (C.cfg pc zero b) ()
  refNoStep (C.decA yes no) (C.cfg pc (suc a) b) ()
  refNoStep (C.decB yes no) (C.cfg pc a zero) ()
  refNoStep (C.decB yes no) (C.cfg pc a (suc b)) ()
  refNoStep C.stop s eq = refl

  haltAtBoundary : (s : C.Config) → CM.cm2Step p s ≡ nothing →
    step (CM.compile p) (encode s) ≡ nothing
  haltAtBoundary s@(C.cfg q x y) stopped
    rewrite stepAt (CM.compile p) q boundary (B.encode x) (B.encode y)
          | refNoStep (C.fetch (CM.compile p) q) s
              (trans (CM.referenceCorrect p s) stopped) = refl

  sourceOutput : C.Config → C.Config → Set
  sourceOutput seed final = Σ Nat (λ n →
    Source.at seed n ≡ just final × CM.cm2Step p final ≡ nothing)

  microOutput : C.Config → C.Config → Set
  microOutput seed final = Σ Nat (λ n →
    Micro.at (encode seed) (double n) ≡ just (encode final) ×
    step (CM.compile p) (encode final) ≡ nothing)

  outputForward : (seed final : C.Config) → sourceOutput seed final → microOutput seed final
  outputForward seed final (n , atFinal , halted) =
    n , trans (microBoundary seed n) (cong (E.mapMaybe encode) atFinal) ,
        haltAtBoundary final halted

  twoNoStep : (s : State) → step (CM.compile p) s ≡ nothing →
    two (CM.compile p) s ≡ nothing
  twoNoStep s eq rewrite eq = refl

  outputBackward : (seed final : C.Config) → microOutput seed final → sourceOutput seed final
  outputBackward seed final (n , atFinal , halted) =
    n , trans (sym (decodedBoundary seed n))
          (trans (cong decodeMaybe atFinal) (decodeEncode final)) ,
        trans (sym (decodeMap (CM.cm2Step p final)))
          (trans (cong decodeMaybe (sym (cm2MacroCorrect p final)))
                 (cong decodeMaybe (twoNoStep (encode final) halted)))

------------------------------------------------------------------------
-- Every emitted rule changes its control phase. In particular a self
-- jump of the source cannot collapse a numeric control denominator.
------------------------------------------------------------------------

DifferentPhase : Rule → Set
DifferentPhase r = sourcePhase r ≡ targetPhase r → ⊥

AllDifferent : List Rule → Set
AllDifferent [] = ⊤
AllDifferent (r ∷ rs) = DifferentPhase r × AllDifferent rs

appendDifferent : (xs ys : List Rule) →
  AllDifferent xs → AllDifferent ys → AllDifferent (F.append xs ys)
appendDifferent [] ys x y = y
appendDifferent (r ∷ rs) ys (x , xs) y = x , appendDifferent rs ys xs y

firstPairDifferent : (q dest : Nat) (e : Effect) → AllDifferent (pair q first dest e)
firstPairDifferent q dest e = (λ ()) , ((λ ()) , tt)

secondPairDifferent : (q dest : Nat) (e : Effect) → AllDifferent (pair q second dest e)
secondPairDifferent q dest e = (λ ()) , ((λ ()) , tt)

blockDifferent : (i : C.Instruction) (q : Nat) → AllDifferent (block i q)
blockDifferent (C.incA d) q = firstPairDifferent q d growA
blockDifferent (C.incB d) q = firstPairDifferent q d growB
blockDifferent (C.jump d) q = firstPairDifferent q d keep
blockDifferent (C.decA y n) q =
  appendDifferent (pair q first y takeA) (pair q second n keep)
    (firstPairDifferent q y takeA) (secondPairDifferent q n keep)
blockDifferent (C.decB y n) q =
  appendDifferent (pair q first y takeB) (pair q second n keep)
    (firstPairDifferent q y takeB) (secondPairDifferent q n keep)
blockDifferent C.stop q = tt

allCompiledDifferent : (q : Nat) (p : C.Program) → AllDifferent (compileFrom q p)
allCompiledDifferent q [] = tt
allCompiledDifferent q (i ∷ is) =
  appendDifferent (block i q) (compileFrom (suc q) is)
    (blockDifferent i q) (allCompiledDifferent (suc q) is)
