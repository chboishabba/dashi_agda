module DASHI.Mathematics.Complexity.PNPConsumerAffineBackdoorExact where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_≤_; s≤s)
open import Data.Product using (_×_; _,_)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

project : ∀ {Q V : Set} → Bool → Q × V → Q × Maybe V
project false (q , v) = q , nothing
project true (q , v) = q , just v

-- The head/cursor and terminal guards are included in the projected
-- control result. Dead reads require a checked whole-table equality.
localDemand : ∀ {Q V X : Set}
  (f : Q → V → X → Q × V) (keep need : Bool)
  (q : Q) (v w : V) (x : X) →
  (need ≡ true → v ≡ w) →
  (need ≡ false → ∀ a b → project keep (f q a x) ≡ project keep (f q b x)) →
  project keep (f q v x) ≡ project keep (f q w x)
localDemand f keep false q v w x eq independent = independent refl v w
localDemand f keep true q v w x eq independent rewrite eq refl = refl

remaining : Bool → Nat
remaining true = 0
remaining false = 1

-- A partial assignment that leaves a binary residual must touch
-- a surviving ternary clause on three distinct original coordinates.
touched : ∀ a b c →
  remaining a + remaining b + remaining c ≤ 2 →
  (a ≡ true) ⊎ ((b ≡ true) ⊎ (c ≡ true))
touched true b c h = inj₁ refl
touched false true c h = inj₂ (inj₁ refl)
touched false false true h = inj₂ (inj₂ refl)
touched false false false (s≤s (s≤s ()))

-- Echelon completion only changes pivots relative to the background.
complete : ∀ {I : Set} → (I → Bool) → (I → Bool) → (I → Bool) → I → Bool
complete pivot solved background i with pivot i
... | true = solved i
... | false = background i

outside : ∀ {I : Set} (pivot solved background : I → Bool) i →
  pivot i ≡ false → complete pivot solved background i ≡ background i
outside pivot solved background i h rewrite h = refl
