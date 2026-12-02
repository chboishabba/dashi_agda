module DASHI.Foundations.Paper9SPVNTTWordWeldExact where

-- Reuse the original radix Euclidean and CRT owners. These equations
-- interpret the exact word cuts, not an arbitrary machine instruction.
open import DASHI.Core.Prelude
open import Data.Nat.DivMod using (_%_; [m+kn]%n≡m%n)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.Paper9SPVIntegerFibreExact as W
import DASHI.Foundations.Paper9SPVCarryPrefixExact as C
import DASHI.Foundations.Paper9SPVNTTBlockedExact as B

-- The two extended products plus the low-word carry determine the
-- unreduced Montgomery quotient. lo+qlo = R*c is the actual low-zero cut.
montgomeryLift : (R xy qp lo hi qlo qhi c : Nat) →
  xy ≡ lo + R * hi → qp ≡ qlo + R * qhi →
  lo + qlo ≡ R * c →
  xy + qp ≡ R * (hi + qhi + c)
montgomeryLift R xy qp lo hi qlo qhi c e₀ e₁ e₂ =
  trans (cong₂ _+_ e₀ e₁)
    (trans (solve 5 (λ r l h q t →
      (l :+ r :* h) :+ (q :+ r :* t) :=
      (l :+ q) :+ r :* (h :+ t)) refl R lo hi qlo qhi)
      (trans (cong (λ v → v + R * (hi + qhi)) e₂)
        (solve 4 (λ r h q c →
          r :* c :+ r :* (h :+ q) := r :* (h :+ q :+ c))
          refl R hi qhi c)))

-- Conditional subtraction preserves exactly the scaled residue.
-- The bound t<2p and the branch's result<p are separate range witnesses.
montgomeryResidue : (p R xy q t result k : Nat) →
  xy + q * suc p ≡ R * t →
  t ≡ result + k * suc p →
  xy % suc p ≡ (R * result) % suc p
montgomeryResidue p R xy q t result k lift cut =
  trans (sym ([m+kn]%n≡m%n xy q (suc p)))
    (trans (cong (_% suc p) lift)
      (trans (cong (λ v → (R * v) % suc p) cut)
        (trans (cong (_% suc p)
          (solve 4 (λ r z k p →
            r :* (z :+ k :* p) := r :* z :+ (r :* k) :* p)
            refl R result k (suc p)))
          ([m+kn]%n≡m%n (R * result) (R * k) (suc p)))))

-- Literal butterfly slot chart: if i=q*h+j, the two slots are
-- j+(2q)h and j+(2q+1)h. This does not assume an arbitrary permutation.
butterflySecond : (q h j : Nat) →
  j + q * (2 * h) + h ≡ j + (2 * q + 1) * h
butterflySecond q h j =
  solve 3 (λ q h j →
    j :+ q :* (con 2 :* h) :+ h :=
    j :+ (con 2 :* q :+ con 1) :* h) refl q h j

-- Shifted overlap-add has the same evaluated integer after normalization.
-- The caller supplies the actual addressed coefficient list.
blockedCarry : (xs ys : List (Nat × Nat)) (cols : List Nat) →
  B.grid xs ys ≡ C.value W.basePred cols →
  B.weighted xs * B.weighted ys ≡ C.value W.basePred (C.normalize W.basePred cols zero)
blockedCarry xs ys cols addressed =
  trans (B.gridExact xs ys)
    (trans addressed (trans (sym (+-identityʳ (C.value W.basePred cols)))
      (C.reassemble W.basePred cols zero)))

-- Concrete SPIR-V u32 lowering still needs machine-word equations,
-- low-zero and range proof for the actual Montgomery inverse.
