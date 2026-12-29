/-!
Finite alphabet verification only. Classical polynomial factorisation;
no graded-rank theorem, search procedure, or cryptographic security claim.
Generalises the original F5 finite regression to integral domains.
-/
import Mathlib
namespace DASHI.Crypto.CubicAlphabet

theorem cubic_iff {R : Type*} [CommRing R] [IsDomain R] (x : R) :
    x^3 = x ↔ x = -1 ∨ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    have f : (x + 1) * x * (x - 1) = 0 := by
      calc
        (x + 1) * x * (x - 1) = x^3 - x := by ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp f with h₁ | h₁
    · rcases mul_eq_zero.mp h₁ with h₂ | h₂
      · exact Or.inl (by linear_combination h₂)
      · exact Or.inr (Or.inl h₂)
    · exact Or.inr (Or.inr (sub_eq_zero.mp h₁))
  · rintro (rfl | rfl | rfl) <;> ring

-- Composite rings do not inherit the integral-domain implication.
example : (3 : ZMod 8)^3 = 3 := by decide
example : (3 : ZMod 8) ≠ -1 ∧ (3 : ZMod 8) ≠ 0 ∧ (3 : ZMod 8) ≠ 1 := by decide

#print axioms cubic_iff
end DASHI.Crypto.CubicAlphabet
