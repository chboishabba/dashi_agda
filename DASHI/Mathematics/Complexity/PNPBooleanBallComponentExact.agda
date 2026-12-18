module DASHI.Mathematics.Complexity.PNPBooleanBallComponentExact where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)

-- Squarefree monomial evaluation as containment of supports.
Mono : ∀ {I : Set} → (I → Set) → (I → Set) → Set
Mono A X = ∀ i → A i → X i

Union : ∀ {I : Set} → (I → Set) → (I → Set) → I → Set
Union A B i = A i ⊎ B i

mulSound : ∀ {I : Set} (A B X : I → Set) →
  Mono A X × Mono B X → Mono (Union A B) X
mulSound A B X (a , b) i (inj₁ h) = a i h
mulSound A B X (a , b) i (inj₂ h) = b i h

mulReflect : ∀ {I : Set} (A B X : I → Set) →
  Mono (Union A B) X → Mono A X × Mono B X
mulReflect A B X h = (λ i a → h i (inj₁ a)) , (λ i b → h i (inj₂ b))

-- If a monomial vanishes on every allowed point, so does every
-- product containing it. This is the semantic ideal receiver.
omitMul : ∀ {I : Set} (A B X : I → Set) →
  (Mono A X → ⊥) → Mono (Union A B) X → ⊥
omitMul A B X no h = no (proj₁ (mulReflect A B X h))

-- A decomposition of obligations may share a fixed source assignment.
-- Every original obligation is covered by some verified component.
coverSound : ∀ {C J : Set} (owns : J → C → Set) (holds : C → Set) →
  (∀ c → Data.Sum.Base._⊎_ (⊥) (Data.Product.Σ J (λ j → owns j c))) →
  (∀ j c → owns j c → holds c) → ∀ c → holds c
coverSound owns holds cover local c with cover c
... | inj₁ ()
... | inj₂ (j , h) = local j c h

updateCell : Bool → Bool → Bool → Bool
updateCell false old written = old
updateCell true old written = written

inactivePreserves : ∀ old written → updateCell false old written ≡ old
inactivePreserves old written = refl

activeWrites : ∀ old written → updateCell true old written ≡ written
activeWrites old written = refl
