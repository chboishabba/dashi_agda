module DASHI.Foundations.BishopPiDecimalOrbitResidualExact where

-- Signed orbit disintegration on the literal finite empirical counts.
-- The orbit total C, orbit size k and B=10^m are retained, not projected.
open import Agda.Builtin.Nat using (Nat; _+_; _*_)
open import Data.Nat.Base using (_^_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as Normal

-- k(Bc-N)=B(kc-C)+(BC-kN), group completion without Nat subtraction.
orbitBalance : ∀ B k c C N →
  k * (B * c) + (B * C + k * N) ≡
  k * N + (B * (k * c) + B * C)
orbitBalance B k c C N =
  solve 5 (λ B k c C N → k :* (B :* c) :+ (B :* C :+ k :* N)
    := k :* N :+ (B :* (k :* c) :+ B :* C)) refl B k c C N

-- More useful cancellation of the middle orbit mass:
-- k*Bc + B*C + k*N is the rearranged equality of the two signed
-- residual pairs; use the original sample count (not independent mass).
actualOrbitBalance : ∀ p m w n k C →
  k * ((10 ^ m) * Normal.count p m w n) + ((10 ^ m) * C + k * n)
  ≡ k * n + ((10 ^ m) * (k * Normal.count p m w n) + (10 ^ m) * C)
actualOrbitBalance p m w n k C =
  orbitBalance (10 ^ m) k (Normal.count p m w n) C n
