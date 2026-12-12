module DASHI.Foundations.Paper9StablePrefixFrontierExact where

-- Pruned execution of an original ordered tree. A retained terminal
-- carries the original Checked witness, not a new leaf or a trusted hash.
-- Reuse the exact whole-tree signed gauge theorem. Kernel pending.
open import DASHI.Core.Prelude
import Data.Vec.Base as V
import DASHI.Foundations.HypergeometricBSplitIntegerMergeExact as S
import DASHI.Foundations.Paper9StablePrefixGaugeLiftExact as L
import DASHI.Foundations.Paper9StablePrefixTreeExact as T

module Source {n : Nat} (bases : V.Vec Nat n) where
  open L.Atlas bases
  open T.AtlasTree bases

  data Frontier : T.Tree Leaf → S.SplitNode → Set where
    retained : ∀ {t x} → Checked t x → Frontier t x
    freshTile : ∀ {t x} → Checked t x → Frontier t x
    upperJoin : ∀ {l r x y} → Frontier l x → Frontier r y →
      (cut : L.Cut (factor (GaugeFold.tree l) (GaugeFold.tree r)) x y) →
      Frontier (T.fork l r) (L.reduced cut)

  reopen : ∀ {t x} → Frontier t x → Checked t x
  reopen (retained checked) = checked
  reopen (freshTile checked) = checked
  reopen (upperJoin l r cut) = join (reopen l) (reopen r) cut

  exact : ∀ {l r x y} → Frontier l x → Checked r y →
    T.leaves l ≡ T.leaves r → x ≡ y
  exact l r same = exactSameLeaves (reopen l) r same

  -- Cold restoration first establishes an independent source frontier,
  -- then checks the supplied coordinates for literal equality. Equality
  -- transports the checked witness; a stored address alone cannot do so.
  admitRestored : ∀ {t x supplied} → Frontier t x →
    x ≡ supplied → Checked t supplied
  admitRestored f refl = reopen f

  restoreTerminal : ∀ {t x supplied} → Frontier t x →
    x ≡ supplied → Frontier t supplied
  restoreTerminal f equal = retained (admitRestored f equal)

  restoredExact : ∀ {l r x supplied y} →
    (f : Frontier l x) → x ≡ supplied → Checked r y →
    T.leaves l ≡ T.leaves r → supplied ≡ y
  restoredExact f equal other same =
    exact (restoreTerminal f equal) other same

  joins : T.Tree Leaf → Nat
  joins (T.atom a) = zero
  joins (T.fork l r) = suc (joins l + joins r)

  computed reused : ∀ {t x} → Frontier t x → Nat
  computed (retained _) = zero
  computed {t} (freshTile _) = joins t
  computed (upperJoin l r _) = suc (computed l + computed r)

  reused {t} (retained _) = joins t
  reused (freshTile _) = zero
  reused (upperJoin l r _) = reused l + reused r

  shuffle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  shuffle a b c d =
    trans (+-assoc a b (c + d))
      (trans (cong (a +_) (sym (+-assoc b c d)))
        (trans (cong (λ z → a + (z + d)) (+-comm b c))
          (trans (cong (a +_) (+-assoc c b d))
            (sym (+-assoc a c (b + d))))))

  occurrenceAccounting : ∀ {t x} (f : Frontier t x) →
    computed f + reused f ≡ joins t
  occurrenceAccounting (retained _) = refl
  occurrenceAccounting {t} (freshTile _) = +-identityʳ (joins t)
  occurrenceAccounting (upperJoin l r cut) =
    cong suc (trans (shuffle (computed l) (computed r) (reused l) (reused r))
      (cong₂ _+_ (occurrenceAccounting l) (occurrenceAccounting r)))

-- This is the semantic frontier cut and occurrence accounting, not a
-- proof of the concrete C++ level scheduler, physical cost, or SPIR-V.
