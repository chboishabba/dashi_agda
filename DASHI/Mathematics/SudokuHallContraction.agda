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

-- Concrete receiver from an all-different completion and an enumerated cut.
-- The neighbourhood membership witness is supplied for each enumerated
-- cell by the live-graph adapter. It is not a separate matching oracle.
module CutReceiver (Cell Digit : Set)
  (assign : Cell → Digit)
  (allDifferent : Injective _≡_ _≡_ assign) where

  module Enumerated {m k : Nat}
    (cellAt : Fin m → Cell)
    (cellDistinct : Injective _≡_ _≡_ cellAt)
    (digitAt : Fin k → Digit)
    (member : (i : Fin m) → Σ (Fin k) (λ d → assign (cellAt i) ≡ digitAt d))
    where

    encoded : Fin m → Fin k
    encoded i = proj₁ (member i)

    encodedInjective : Injective _≡_ _≡_ encoded
    encodedInjective {i} {j} same =
      cellDistinct (allDifferent
        (trans (proj₂ (member i))
          (trans (cong digitAt same) (sym (proj₂ (member j))))))

    deficiency : k < m → ⊥
    deficiency fewer = deficientImpossible fewer encoded encodedInjective

  module Tight {m : Nat}
    (cellAt : Fin m → Cell)
    (cellDistinct : Injective _≡_ _≡_ cellAt)
    (digitAt : Fin m → Digit)
    (member : (i : Fin m) → Σ (Fin m) (λ d → assign (cellAt i) ≡ digitAt d))
    where

    module E = Enumerated cellAt cellDistinct digitAt member

    outsideExclusion : (outside : Cell) →
      (∀ i → outside ≡ cellAt i → ⊥) →
      (d : Fin m) → assign outside ≡ digitAt d → ⊥
    outsideExclusion outside distinct d assigned =
      tightExcludesOutside E.encoded d E.encodedInjective
        (λ i equal → distinct i (allDifferent
          (trans assigned
            (trans (cong digitAt equal) (sym (proj₂ (member i)))))))
