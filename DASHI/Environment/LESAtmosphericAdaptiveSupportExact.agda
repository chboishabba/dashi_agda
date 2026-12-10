module DASHI.Environment.LESAtmosphericAdaptiveSupportExact where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as ℚRing
open import Agda.Builtin.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; trans)
import DASHI.Environment.LESAtmosphericReactivePlasmaExact as Plasma

-- The actual population-gradient proposal is zero when both donors are zero.
diffusion-zero : ∀ k → k * (0ℚ - 0ℚ) ≡ 0ℚ
diffusion-zero = ℚRing.solve-∀

-- Chronological removal of identity events preserves the entire state.
data Event (S : Set) : Set where
  skip : Event S
  apply : (S → S) → Event S

run : ∀ {S : Set} → List (Event S) → S → S
run [] x = x
run (skip ∷ es) x = run es x
run (apply f ∷ es) x = run es (f x)

compact : ∀ {S : Set} → List (Event S) → List (Event S)
compact [] = []
compact (skip ∷ es) = compact es
compact (apply f ∷ es) = apply f ∷ compact es

compact-correct : ∀ {S : Set} (es : List (Event S)) (x : S) →
  run (compact es) x ≡ run es x
compact-correct [] x = refl
compact-correct (skip ∷ es) x = compact-correct es x
compact-correct (apply f ∷ es) x = compact-correct es (f x)

-- Quadratic-over-linear convexity, with denominators cleared.
-- Positive Hodge endpoints and t in [0,1] imply the Jensen inequality;
-- ordering/division and machine rounding are separate formal obligations.
blend : ℚ → ℚ → ℚ → ℚ
blend t a b = (1ℚ - t) * a + t * b

storage-jensen : ∀ t m n d e →
  (1ℚ - t) * d * d * n * blend t m n
  + t * e * e * m * blend t m n
  - blend t d e * blend t d e * m * n
  ≡ t * (1ℚ - t) * (d * n - e * m) * (d * n - e * m)
storage-jensen = ℚRing.solve-∀

open Plasma using (transport-tail; transport-head; thermal-ledger) public
