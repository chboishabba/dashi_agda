module DASHI.Cognition.PNF.X369SelectiveDebtCutExact where

-- Original incidence is not discarded. Each paid occurrence has
-- its own exact witness; repeated addresses in distinct consumers
-- remain distinct. Reuse the adaptive signed-debt accounting idea
-- from PR1560 GoldbachAdaptiveSignedDebtExact, independent of that
-- unmerged branch. Consumer cut proof is conditional on local
-- witnesses; no global affordable-cut claim.
open import DASHI.Core.Prelude

module Cut (Site : Set) (debt : Site → Nat) (Paid : Site → Set) where

  total : List Site → Nat
  total [] = zero
  total (s ∷ ss) = debt s + total ss

  data Plan : List Site → List Site → Set where
    done : Plan [] []
    keep : ∀ {s ss rest} → Plan ss rest → Plan (s ∷ ss) (s ∷ rest)
    pay : ∀ {s ss rest} → Paid s → Plan ss rest → Plan (s ∷ ss) rest

  gain : ∀ {ss rest} → Plan ss rest → Nat
  gain done = zero
  gain (keep p) = gain p
  gain (pay {s} witness p) = debt s + gain p

  balance : ∀ {ss rest} (p : Plan ss rest) →
    total ss ≡ total rest + gain p
  balance done = refl
  balance (keep {s} {ss} {rest} p) =
    trans (cong (debt s +_) (balance p))
      (sym (+-assoc (debt s) (total rest) (gain p)))
  balance (pay {s} {ss} {rest} witness p) =
    trans (cong (debt s +_) (balance p))
      (trans (sym (+-assoc (debt s) (total rest) (gain p)))
        (trans (cong (_+ gain p) (+-comm (debt s) (total rest)))
          (+-assoc (total rest) (debt s) (gain p))))

  remainingNonincreasing : ∀ {ss rest} (p : Plan ss rest) →
    total rest ≤ total ss
  remainingNonincreasing {ss} {rest} p =
    subst (total rest ≤_) (sym (balance p))
      (m≤m+n (total rest) (gain p))

  -- Full replay is available only if every source occurrence has
  -- its own payment witness; an unresolved interval cannot be
  -- removed by merely declaring the site inactive.
  allPaid : (ss : List Site) →
    ((s : Site) → Paid s) → Plan ss []
  allPaid [] witness = done
  allPaid (s ∷ ss) witness = pay (witness s) (allPaid ss witness)

-- The runtime debt is a nonnegative real bound, not a Nat count.
-- Ordered-real interpretation and directed native rounding are
-- separate. No optimality of the actual signed error is inferred.
