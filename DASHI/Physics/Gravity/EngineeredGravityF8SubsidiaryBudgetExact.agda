{-# OPTIONS --safe #-}
module DASHI.Physics.Gravity.EngineeredGravityF8SubsidiaryBudgetExact where

-- Exact scalar identities for W108. Analytic energy, tensor spline
-- enclosure and source compatibility are not asserted by these equations.
open import Agda.Builtin.Equality using (_≡_)
open import Data.List.Base using ([]; _∷_)
import Data.Integer.Base as Int
open import Data.Rational.Base using (ℚ; _/_; _+_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)

one two three half : ℚ
one = Int.+ 1 / 1
two = Int.+ 2 / 1
three = Int.+ 3 / 1
half = Int.+ 1 / 2

robinCoercivity : ∀ E u g →
  E + u * g + g * g - half * (E + g * g)
  ≡ half * (E - u * u) + half * (u + g) * (u + g)
robinCoercivity E u g = solve (E ∷ u ∷ g ∷ [])

robinWork : ∀ u ut g gt →
  (u * gt + ut * g + two * g * gt) - ut * g
  ≡ u * gt + two * g * gt
robinWork u ut g gt = solve (u ∷ ut ∷ g ∷ gt ∷ [])

bernsteinPartition : ∀ x →
  (one - x) * (one - x) * (one - x)
  + three * x * (one - x) * (one - x)
  + three * x * x * (one - x)
  + x * x * x ≡ one
bernsteinPartition x = solve (x ∷ [])

-- Preserve the signed source seam before taking the interval hull.
physicalGap : ∀ raw reduced declared actual →
  (reduced - raw + declared) + (actual - declared)
  ≡ actual + (reduced - raw)
physicalGap raw reduced declared actual =
  solve (raw ∷ reduced ∷ declared ∷ actual ∷ [])
