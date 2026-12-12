module DASHI.Mathematics.Complexity.PNPPaddingGainCensusExact where

-- Ordered padding fibres and Section99 full-pin gain localization.
-- Local constructive receivers only; asymptotic costs in Section104.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Empty using (⊥)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)

-- Exhaustive paid finite portfolio: a successful member or all misses.
scan : ∀ {X : Set} (n : Nat) (run : Fin n → Maybe X) →
  (Σ (Fin n) (λ i → Σ X (λ x → run i ≡ just x))) ⊎
  ((i : Fin n) → run i ≡ nothing)
scan zero run = inj₂ (λ ())
scan (suc n) run with run fzero in eq
... | just x = inj₁ (fzero , x , eq)
... | nothing with scan n (λ i → run (fsuc i))
...   | inj₁ (i , x , h) = inj₁ (fsuc i , x , h)
...   | inj₂ misses = inj₂ λ { fzero → eq ; (fsuc i) → misses i }

-- Distinct padding labels retained by a decoder guarantee distinct
-- localized gain parents, without assuming the gain finder is cheap.
retainedInjective : ∀ {I G : Set} (parent : I → G)
  (decode : G → I) →
  ((i : I) → decode (parent i) ≡ i) →
  ∀ i j → parent i ≡ parent j → i ≡ j
retainedInjective parent decode law i j eq =
  trans (sym (law i)) (trans (cong decode eq) (law j))

-- Recovery or an explicitly indexed, injective family of genuine gains.
-- Existence/localization and padding decoder are supplied by the
-- original-source owner; neither is assumed to be an affordable finder.
portfolioGain : ∀ {X G : Set} (n : Nat)
  (run : Fin n → Maybe X)
  (Good : G → Set) (decode : G → Fin n) →
  ((i : Fin n) → run i ≡ nothing →
    Σ G (λ g → Good g × (decode g ≡ i))) →
  (Σ (Fin n) (λ i → Σ X (λ x → run i ≡ just x))) ⊎
  (Σ (Fin n → G) (λ p →
    ((i : Fin n) → Good (p i)) ×
    (∀ i j → p i ≡ p j → i ≡ j)))
portfolioGain n run Good decode localize with scan n run
... | inj₁ hit = inj₁ hit
... | inj₂ misses = inj₂ (p , good , retainedInjective p decode law)
  where
  p : Fin n → _
  p i = proj₁ (localize i (misses i))
  good : (i : Fin n) → Good (p i)
  good i = proj₁ (proj₂ (localize i (misses i)))
  law : (i : Fin n) → decode (p i) ≡ i
  law i = proj₂ (proj₂ (localize i (misses i)))
