module DASHI.ComputerScience.HyperfabricOrderedGuardDominanceExact where

-- Logical payment for the factored word guard observer, not a new machine.
-- The source compiler must discharge each actual translated-guard
-- implication. Original ordinals remain in the retained source word.
-- Source-written; kernel acceptance pending.

open import DASHI.Core.Prelude
import DASHI.Programmes.FRACDASHNumericInterpreterTargetExact as O

module GuardDominance {State Rule : Set}
  (Applies : State → Rule → Set) where

  data Occurs (r : Rule) : List Rule → Set where
    here : ∀ {rs} → Occurs r (r ∷ rs)
    there : ∀ {h rs} → Occurs r rs → Occurs r (h ∷ rs)

  blockedAt :
    ∀ {s r rs} → Occurs r rs →
    O.PrefixBlocked Applies s rs → (Applies s r → ⊥)
  blockedAt here (no , rest) = no
  blockedAt (there at) (no , rest) = blockedAt at rest

  -- A smaller forbidden orthant (stronger guard) is redundant if its
  -- enablement implies that of an already retained, weaker guard.
  restoreDominated :
    ∀ {s redundant kept rs} →
    Occurs kept rs →
    (Applies s redundant → Applies s kept) →
    O.PrefixBlocked Applies s rs →
    O.PrefixBlocked Applies s (redundant ∷ rs)
  restoreDominated at implies blocked =
    (λ yes → blockedAt at blocked (implies yes)) , blocked

  forgetDominated :
    ∀ {s redundant rs} →
    O.PrefixBlocked Applies s (redundant ∷ rs) →
    O.PrefixBlocked Applies s rs
  forgetDominated (no , rest) = rest

  -- Reinsert the omitted proof before invoking the original ordered
  -- first-applicable relation. Never execute a renumbered rule list.
  restoreOriginalStep :
    (apply : State → Rule → State) →
    ∀ {s redundant kept rs rule suffix} →
    Occurs kept rs →
    (Applies s redundant → Applies s kept) →
    O.PrefixBlocked Applies s rs →
    Applies s rule →
    O.FirstApplicableStep Applies apply
      (redundant ∷ O.append rs (rule ∷ suffix)) s (apply s rule)
  restoreOriginalStep apply {redundant = redundant} {rs = rs}
    {rule = rule} {suffix = suffix} at implies blocked yes =
    O.blockedPrefixChoosesNext
      (redundant ∷ rs) rule suffix
      (restoreDominated at implies blocked) yes
