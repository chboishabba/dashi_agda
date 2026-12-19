module DASHI.ArithmeticGeometry.TowerHornerPullExact where

-- Johl Brown / DASHI extension. See Docs/proofs/TowerHornerPull.md.
-- Original Leech-LILA: Anatolii Kornienko. Classical Chudnovsky series.
-- Reuse the native finite Horner chart, nine-valued tower, consumer and
-- paid frontier. No timing, arbitrary SAT or token generation conclusion.
open import Agda.Builtin.Nat using (Nat; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; trans)
open import Data.Fin using (Fin; toℕ)
open import Data.Product using (_×_; _,_)
open import Data.Nat.Base using (_≤_)
import Data.Nat.Properties
import Data.Integer.Base as Z
import DASHI.Biology.SelfIndexingHyperfabricTetrationExact as T
import DASHI.Foundations.BishopChudnovskyFactorialHornerSuffixExact as H
import DASHI.Mathematics.Complexity.PNPCostedFrontierClosureExact as P
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as F

-- C^2 is divisible by 9^3. Collapse the prefix using the actual source C.
radix : H.C ≡ Z._*_ (Z.+ 27) (Z.+ 9723607875584000)
radix = refl

module LastTwo (level n : Nat) (i j : T.SelfIndexedCarrier level)
  (observe : Z.ℤ → Fin 729)
  (drop : (x y : Z.ℤ) → observe (Z._+_ (Z._*_ (H.pow H.C 2) x) y) ≡ observe y)
  where
  Field : Set
  Field = T.SelfIndexedCarrier (suc level)

  read : Field → Fin 9 × Fin 9
  read f = f i , f j

  residual : Fin 9 × Fin 9 → Z.ℤ
  residual (a , b) = Z._+_ (Z._*_ H.C (Z.+ (toℕ a))) (Z.+ (toℕ b))

  tail : Fin 9 × Fin 9 → Z.ℤ
  tail z = Z._+_ (H.advance (Z.+ 0) n 2) (residual z)

  decode : Fin 9 × Fin 9 → Fin 729
  decode z = observe (tail z)

  -- Input prefix includes any earlier field corrections. The modular
  -- consumer must actually discharge drop. No unrestricted projection.
  module Input (prefix : Field → Z.ℤ) where
    answer : Field → Fin 729
    answer f = observe (Z._+_ (H.advance (prefix f) n 2) (residual (read f)))

    open import Data.Integer.Properties using (+-assoc)

    exact : (f : Field) → answer f ≡ decode (read f)
    exact f = trans (cong (λ x → observe (Z._+_ x (residual (read f))))
                          (H.affine (prefix f) n 2))
                    (trans (cong observe (+-assoc (Z._*_ (H.pow H.C 2) (prefix f))
                            (H.advance (Z.+ 0) n 2) (residual (read f))))
                           (drop (prefix f) (tail (read f))))

    factors : D.FactorsThrough read answer
    factors = F.factorizedRefinement decode exact

-- Price every attempted suffix, including failed extensions. The bound B
-- and the full trace are premises. A short successful witness cannot pay
-- for the unsuccessful work on its own.
attemptBudget : ∀ {R : Set} (B : Nat) (debt : R → Nat) {r t : R} {c : Nat} →
  P.Paid (λ x → P.rankBudget B (debt x)) r c t →
  c + P.rankBudget B (debt t) ≤ suc (debt r) * B
attemptBudget B debt {r} {t} {c} trace =
  Data.Nat.Properties.≤-trans
    (P.paidBudget (λ x → P.rankBudget B (debt x)) trace)
    (Data.Nat.Properties.≤-reflexive (P.rankBudgetExact B (debt r)))
