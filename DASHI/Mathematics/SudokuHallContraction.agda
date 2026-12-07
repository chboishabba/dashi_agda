module DASHI.Mathematics.SudokuHallContraction where

open import DASHI.Core.Prelude
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (<⇒notInjective)
open import Function.Definitions using (Injective)

-- The finite pigeonhole receiver uses the same stdlib theorem as
-- DASHI.Physics.ClaySupportingPolymerCounting.inj⇒≤.
-- No graph search is trusted: the selected completion gives the injection.

deficientImpossible :
  ∀ {cells digits : Nat} →
  digits < cells →
  (assign : Fin cells → Fin digits) →
  Injective _≡_ _≡_ assign → ⊥
deficientImpossible fewer assign injective =
  <⇒notInjective fewer injective

extend : ∀ {n : Nat} → (Fin n → Fin n) → Fin n → Fin (suc n) → Fin n
extend assign extra fzero = extra
extend assign extra (fsuc i) = assign i

fs-injective : ∀ {n} {i j : Fin n} → fsuc i ≡ fsuc j → i ≡ j
fs-injective refl = refl

extendInjective :
  ∀ {n} (assign : Fin n → Fin n) (extra : Fin n) →
  Injective _≡_ _≡_ assign →
  (∀ i → extra ≡ assign i → ⊥) →
  Injective _≡_ _≡_ (extend assign extra)
extendInjective assign extra inj fresh {fzero} {fzero} eq = refl
extendInjective assign extra inj fresh {fzero} {fsuc j} eq =
  ⊥-elim (fresh j eq)
extendInjective assign extra inj fresh {fsuc i} {fzero} eq =
  ⊥-elim (fresh i (sym eq))
extendInjective assign extra inj fresh {fsuc i} {fsuc j} eq =
  cong fsuc (inj eq)

-- A tight Hall set cannot share one of its digits with an outside cell.
-- The assumed outside assignment would extend an n→n injection to n+1→n.
tightExcludesOutside :
  ∀ {n} (assign : Fin n → Fin n) (extra : Fin n) →
  Injective _≡_ _≡_ assign →
  (∀ i → extra ≡ assign i → ⊥) → ⊥
tightExcludesOutside {n} assign extra inj fresh =
  deficientImpossible (s≤s (≤-refl {n})) (extend assign extra)
    (extendInjective assign extra inj fresh)

-- Explicit receiver boundary: the concrete unit adapter must provide
-- enumerations of distinct cells and distinct digits, and transport the
-- completion's all-different condition to the indexed injection above.
-- The cardinality theorem alone does not manufacture that native adapter.
