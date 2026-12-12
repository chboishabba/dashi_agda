module DASHI.Foundations.Paper9IndependentReplayReuseExact where

-- Reuse the actual signed cut and reopening owners. A factor is a
-- positive literal witness, not necessarily the greatest common divisor.
-- The result is unique for a fixed decoded plan. The byte decoder binding
-- is explicit; this module does not claim an SPIR-V/C++ compiler theorem.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.HypergeometricBSplitIntegerMergeExact as S
import DASHI.Foundations.Paper9StablePrefixGaugeLiftExact as L

data Plan : Set where
  at : Nat → Plan
  fork : Nat → Plan → Plan → Plan

data Checked : Plan → S.SplitNode → Set where
  literal : (j : Nat) → Checked (at j) (CH.sourceLeaf j)
  join : ∀ {g l r x y} → Checked l x → Checked r y →
    (cut : L.Cut (suc g) x y) → Checked (fork g l r) (L.reduced cut)

-- The same signed source and the same positive cancellation factors
-- determine the same result, even without an atlas or a maximal GCD.
unique : ∀ {p x y} → Checked p x → Checked p y → x ≡ y
unique (literal j) (literal .j) = refl
unique (join {g} l r c) (join l′ r′ c′) =
  L.scaleCancel (suc g) (s≤s z≤n) (L.reduced c) (L.reduced c′)
    (trans (sym (L.reopen c))
      (trans (cong₂ S.merge (unique l l′) (unique r r′)) (L.reopen c′)))

record Key : Set where
  constructor key
  field first past : Nat
        bytes : List Nat

module Reuse (decode : Key → Maybe Plan) where
  record Receipt (k : Key) : Set where
    constructor receipt
    field plan : Plan
          value : S.SplitNode
          decoded : decode k ≡ just plan
          checked : Checked plan value
  open Receipt public

  justInjective : ∀ {p q : Plan} → just p ≡ just q → p ≡ q
  justInjective refl = refl

  sameKey : ∀ {k} (a b : Receipt k) → value a ≡ value b
  sameKey a b =
    unique (subst (λ p → Checked p (value a))
      (justInjective (trans (sym (decoded a)) (decoded b))) (checked a))
      (checked b)

  -- A byte-equal interval is a literal substitution, not a probabilistic
  -- hash collision assumption and not a producer cache assertion.
  transport : ∀ {k k′} → k ≡ k′ → Receipt k → Receipt k′
  transport refl a = a

  reuseExact : ∀ {k k′} (eq : k ≡ k′) (a : Receipt k) (b : Receipt k′) →
    value (transport eq a) ≡ value b
  reuseExact refl a b = sameKey a b

  -- Bind this key equality to the actual interval and compact-byte parser
  -- in a future executable refinement; the signed-cut uniqueness proof
  -- above is independent of that representation-specific obligation.
