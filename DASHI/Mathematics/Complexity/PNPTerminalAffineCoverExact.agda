module DASHI.Mathematics.Complexity.PNPTerminalAffineCoverExact where

-- One-sided source-authorized nonreject cover. Reuse the Section92 terminal
-- readout; no equality of complete future functions required.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.List.Base using (List; []; _∷_)
open import Data.Vec.Base using (Vec)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (sym; trans)
import DASHI.Mathematics.Complexity.PNPTerminalResidualTruncationExact as T

or : Bool → Bool → Bool
or false b = b
or true b = true

any : ∀ {n} → List (Vec Bool n → Bool) → Vec Bool n → Bool
any [] x = false
any (p ∷ ps) x = or (p x) (any ps x)

falseNotTrue : false ≡ true → ⊥
falseNotTrue ()

fromNotFalse : ∀ (b : Bool) → (b ≡ false → ⊥) → b ≡ true
fromNotFalse false f = ⊥-elim (f refl)
fromNotFalse true f = refl

-- A cover can be a strict overapproximation. Its acquisition and the
-- existence of an outside point are separate, paid obligations.
rejectOutsideCover : ∀ {n} (t : T.Tree n)
  (ps : List (Vec Bool n → Bool))
  (covers : ∀ x → T.read t x ≡ false → any ps x ≡ true)
  (x : Vec Bool n) → any ps x ≡ false → T.read t x ≡ true
rejectOutsideCover t ps covers x outside =
  fromNotFalse (T.read t x) λ nr →
    falseNotTrue (trans (sym outside) (covers x nr))
