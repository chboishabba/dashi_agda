module DASHI.ComputerScience.HyperfabricFractranTraceExact where

-- Retain ordered rule identity and proof of every blocked preceding rule
-- on the actual signed FRACTRAN interpreter, not a second transition law.
-- Donor: FRACDASHNumericInterpreterTargetExact and
-- SignedSSPWeaveInstructionTraceExact (distinct original source owners).
-- DASHI application weld, proof bodies not kernel checked.

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.ComputerScience.HyperfabricFractranCompilerExact as F
import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as C
import DASHI.Programmes.FRACDASHNumericInterpreterTargetExact as O

data Audit (s : F.State) : List F.Rule → Set where
  exhausted : Audit s []
  chosen : ∀ {r rs} → F.Applies s r → Audit s (r ∷ rs)
  rejected : ∀ {r rs} → (F.Applies s r → ⊥) → Audit s rs → Audit s (r ∷ rs)

audit : (rs : List F.Rule) (s : F.State) → Audit s rs
audit [] s = exhausted
audit (r ∷ rs) s with F.enabled s r in eq
... | true = chosen eq
... | false = rejected (λ yes → F.falseNotTrue (trans (sym eq) yes)) (audit rs s)

after : ∀ {s rs} → Audit s rs → Maybe F.State
after exhausted = nothing
after {s} (chosen {r} yes) = just (F.apply s r)
after (rejected no rest) = after rest

selected : ∀ {s rs} → Audit s rs → Maybe F.Rule
selected exhausted = nothing
selected (chosen {r} yes) = just r
selected (rejected no rest) = selected rest

blockedPrefix : ∀ {s rs} → Audit s rs → List F.Rule
blockedPrefix exhausted = []
blockedPrefix (chosen yes) = []
blockedPrefix (rejected {r} no rest) = r ∷ blockedPrefix rest

blockedProof : ∀ {s rs} (w : Audit s rs) →
  O.PrefixBlocked F.Applies s (blockedPrefix w)
blockedProof exhausted = tt
blockedProof (chosen yes) = tt
blockedProof (rejected no rest) = no , blockedProof rest

blockedCount : ∀ {s rs} → Audit s rs → Nat
blockedCount exhausted = zero
blockedCount (chosen yes) = zero
blockedCount (rejected no rest) = suc (blockedCount rest)

afterCorrect : ∀ {s rs} (w : Audit s rs) → after w ≡ F.scan rs s
afterCorrect exhausted = refl
afterCorrect (chosen yes) rewrite yes = refl
afterCorrect {s} (rejected {r} no rest) with F.enabled s r in eq
... | true = ⊥-elim (no eq)
... | false = afterCorrect rest

selectedSound : ∀ {s rs t} (w : Audit s rs) →
  after w ≡ just t → O.FirstApplicableStep F.Applies F.apply rs s t
selectedSound {s} {rs} {t} w eq =
  F.scanSound rs s t (trans (sym (afterCorrect w)) eq)

exhaustedAll : ∀ {s rs} (w : Audit s rs) → after w ≡ nothing →
  O.PrefixBlocked F.Applies s rs
exhaustedAll exhausted eq = tt
exhaustedAll (chosen yes) ()
exhaustedAll (rejected no rest) eq = no , exhaustedAll rest eq

module MicroHistory (p : C.Program) where
  module H = C.Partial F.State (F.step p)

  record Event (s : F.State) : Set where
    constructor event
    field
      trace : Audit s (F.compile p)
      actualStep : after trace ≡ F.step p s

  eventAtState : (s : F.State) → Event s
  eventAtState s = event (audit (F.compile p) s)
    (afterCorrect (audit (F.compile p) s))

  -- The event is indexed by the literal current configuration. It
  -- preserves rule/blocked-prefix identity even when state readouts agree.
  eventAt : (seed : F.State) (n : Nat) →
    Maybe (Σ F.State Event)
  eventAt seed n with H.at seed n
  ... | nothing = nothing
  ... | just s = just (s , eventAtState s)

  eventCommutes : (seed : F.State) (n : Nat) (s : F.State) →
    H.at seed n ≡ just s →
    after (Event.trace (eventAtState s)) ≡ H.at seed (suc n)
  eventCommutes seed n s eq = trans
    (Event.actualStep (eventAtState s))
    (sym (cong H.liftStep eq))
