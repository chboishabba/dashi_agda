module DASHI.Physics.YangMills.KKWilsonPeriodicCharacterCompositionExact where

-- Original P0.39 same-irrep character convolution; serial composition
-- of that very coefficient and identity-holonomy closure. This is a
-- selected serial convolution model, not the full interacting periodic
-- lattice gauge integral (which can have further intertwiner channels).
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; trans)
import DASHI.Physics.YangMills.KKWilsonCharacterFibreActionExact as W

pow : ℚ → Nat → ℚ
pow a zero = 1ℚ
pow a (suc n) = a * pow a n

-- n+1 slabs, with the first coefficient unmodified.
serial : ℚ → ℚ → Nat → ℚ
serial d c zero = c
serial d c (suc n) = W.convolve d c (serial d c n)

serialExact : (d c : ℚ) (n : Nat) →
  serial d c n ≡ pow d n * pow c (suc n)
serialExact d c zero = solve (c ∷ [])
serialExact d c (suc n) rewrite serialExact d c n =
  solve (d ∷ c ∷ pow d n ∷ pow c (suc n) ∷ [])

-- The irrep transfer eigenvalue is c/d, while the character
-- coefficient of the n+1 convolution is d times that power.
eigen : ℚ → ℚ → ℚ
eigen reciprocalDim c = reciprocalDim * c

serialEigen : (r c : ℚ) (n : Nat) →
  r * serial r c n ≡ pow (eigen r c) (suc n)
serialEigen r c zero = solve (r ∷ c ∷ [])
serialEigen r c (suc n) =
  trans (reassociate r c (serial r c n))
    (cong (λ x → eigen r c * x) (serialEigen r c n))
  where
  reassociate : (r c s : ℚ) → r * W.convolve r c s ≡ eigen r c * (r * s)
  reassociate r c s = solve (r ∷ c ∷ s ∷ [])

-- Evaluate the convolution kernel at the identity chi_R(e)=dim.
closed : ℚ → ℚ → ℚ → Nat → ℚ
closed dim r c n = dim * serial r c n

-- Cleared identity: r² times closed trace equals eigen^(n+1).
-- This is the d_R² multiplicity in the Peter-Weyl regular carrier.
closedEigen : (dim r c : ℚ) (n : Nat) → dim * r ≡ 1ℚ →
  r * r * closed dim r c n ≡ pow (eigen r c) (suc n)
closedEigen dim r c n reciprocal =
  trans (reassociate dim r (serial r c n))
    (trans (cong (λ x → x * (r * serial r c n)) reciprocal)
      (trans (solve (r ∷ serial r c n ∷ [])) (serialEigen r c n)))
  where
  reassociate : (d r s : ℚ) → r * r * (d * s) ≡ (d * r) * (r * s)
  reassociate d r s = solve (d ∷ r ∷ s ∷ [])

-- Same selected P0.39 coefficient, not an independent transfer kernel.
slabSerial : ℚ → ℚ → ℚ → Nat → ℚ
slabSerial r eta beta n = serial r (W.slab r eta beta) n

slabClosedEigen : (dim r eta beta : ℚ) (n : Nat) → dim * r ≡ 1ℚ →
  r * r * closed dim r (W.slab r eta beta) n ≡
  pow (eigen r (W.slab r eta beta)) (suc n)
slabClosedEigen dim r eta beta n = closedEigen dim r (W.slab r eta beta) n
