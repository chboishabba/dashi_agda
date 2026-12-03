module DASHI.Mathematics.Complexity.PNPTerminalCodedRecoveryExact where

-- Literal standard-code instantiation of terminal C/S. Reuse finite program
-- syntax, the canonical Cook bit input, split-tape execution and exact-run
-- proofs. New DASHI glue: a fixed binary output ABI, read from the final head
-- to the first blank, plus the original compact-witness verifier. This is
-- not a new universal solver. Cook 1971 doi:10.1145/800157.805047;
-- Levin 1973 Math-Net.Ru:ppi914. Existing JMD observer/geometry owners retain
-- provenance; research direction Johl Brown; agent-assisted source addition.

open import DASHI.Core.Prelude
open import Data.Maybe.Base using (Maybe; nothing; just)
import Data.Fin.Base as Fin
import DASHI.Mathematics.Complexity.CodedFiniteStandardMachineExact as Code
import DASHI.Mathematics.Complexity.StandardFiniteTapePresentationExact as Present
import DASHI.Mathematics.Complexity.StandardSingleTapeMachineExact as TM
import DASHI.Mathematics.Complexity.CodedStandardPolynomialDeciderExact as Input
import DASHI.Mathematics.Complexity.CodedStandardCanonicalInputExact as Start
import DASHI.Mathematics.Complexity.ConcreteTapeStandardRunExact as Run
import DASHI.Mathematics.Complexity.PNPTerminalConsumerLeavesExact as Leaves

record SearchCode : Set where
  field
    program : Code.CodedFiniteStandardTM
    zeroBit oneBit : Fin.Fin (Code.symbolCount program)
    distinctBits : zeroBit ≡ oneBit → ⊥
    zeroNotBlank : zeroBit ≡ Code.blank program → ⊥
    oneNotBlank : oneBit ≡ Code.blank program → ⊥

open SearchCode public

machine : (p : SearchCode) → TM.StandardSingleTapeMachine
  (Fin.Fin (Code.stateCount (program p)))
  (Fin.Fin (Code.symbolCount (program p)))
machine p = Present.finitePresentedStandardMachine
  (Code.decodeCodedStandardTM (program p))

initial : (p : SearchCode) → Leaves.Source →
  TM.StandardConfiguration (machine p)
initial p f =
  Start.canonicalStandardStart
    {machine = Present.finitePresentedStandardToConcrete
      (Code.decodeCodedStandardTM (program p))}
    (Input.formulaInput (program p) (zeroBit p) (oneBit p) f)

-- Only actual quiescence within fuel yields a receipt. Even at zero fuel
-- inspect the terminal state for quiescence; no further transition executed.
record HaltReceipt {State Symbol : Set}
    (m : TM.StandardSingleTapeMachine State Symbol)
    (fuel : Nat) (start : TM.StandardConfiguration m) : Set where
  field
    steps : Nat
    finish : TM.StandardConfiguration m
    fits : steps ≤ fuel
    execution : Run.StandardExactRun m steps start finish
    quiescent : TM.standardNext m finish ≡ nothing

open HaltReceipt public

boundedHalt : ∀ {State Symbol : Set}
  (m : TM.StandardSingleTapeMachine State Symbol)
  (fuel : Nat) (start : TM.StandardConfiguration m) →
  Maybe (HaltReceipt m fuel start)
boundedHalt m zero start with TM.standardNext m start in eq
... | nothing = just (record
  { steps = zero ; finish = start ; fits = z≤n
  ; execution = Run.standardRunDone ; quiescent = eq })
... | just _ = nothing
boundedHalt m (suc fuel) start with TM.standardNext m start in eq
... | nothing = just (record
  { steps = zero ; finish = start ; fits = z≤n
  ; execution = Run.standardRunDone ; quiescent = eq })
... | just next with boundedHalt m fuel next
...   | nothing = nothing
...   | just h = just (record
  { steps = suc (steps h)
  ; finish = finish h
  ; fits = s≤s (fits h)
  ; execution = Run.standardRunStep eq (execution h)
  ; quiescent = quiescent h })

prepend : Bool → Maybe Leaves.Word → Maybe Leaves.Word
prepend b nothing = nothing
prepend b (just bs) = just (b ∷ bs)

-- Fixed output convention. End of explicit tape is implicit blank;
-- symbols other than the two binary symbols and blank fail closed.
decode : (p : SearchCode) →
  List (Fin.Fin (Code.symbolCount (program p))) → Maybe Leaves.Word
decode p [] = just []
decode p (a ∷ as)
  with Code.finEqual a (Code.blank (program p))
... | true = just []
... | false with Code.finEqual a (zeroBit p)
...   | true = prepend false (decode p as)
...   | false with Code.finEqual a (oneBit p)
...     | true = prepend true (decode p as)
...     | false = nothing

readOutput : (p : SearchCode) →
  TM.StandardConfiguration (machine p) → Maybe Leaves.Word
readOutput p conf with Code.finEqual (TM.state conf)
  (Code.acceptingState (program p))
... | false = nothing
... | true = decode p (TM.scanned conf ∷ TM.right conf)

execute : SearchCode → Nat → Leaves.Source → Maybe Leaves.Word
execute p t f with boundedHalt (machine p) t (initial p f)
... | nothing = nothing
... | just receipt = readOutput p (finish receipt)

-- These are now concrete literal finite-code endpoints, not arbitrary
-- mathematical functions. Actual verification remains independently
-- evaluated in Leaves.Recovery. To identify the precise all-in clock
-- with textbook P, pay output extraction, verification and the existing
-- standard/canonical model transports; do not infer those from fuel.
module Terminal = Leaves.Recovery SearchCode execute

C : Set
C = Terminal.C

S : Set
S = Terminal.S

S-blocks-C : S → C → ⊥
S-blocks-C = Terminal.S-blocks-C

-- No code witness for C, no universal miss producer for S supplied.
