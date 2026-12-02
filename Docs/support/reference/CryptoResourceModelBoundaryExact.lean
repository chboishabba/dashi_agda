/-!
Independent scalar accounting and polynomial-model negative controls.
No cryptographic decoder or physical resource estimate.
-/
import Mathlib
namespace DASHI.CryptoResourceModelBoundaryExact

-- A cheaper inner operation does not suffice when all other phases cost
-- more. This iff is for a single fixed, declared additive cost model.
theorem affordable_overhead (before after overhead : ℕ) :
    after + overhead ≤ before ↔
      after ≤ before ∧ overhead ≤ before - after := by omega

theorem paid_improvement (before after overhead net : ℕ)
    (h : before = after + overhead + net) :
    after + overhead ≤ before ∧ before - (after + overhead) = net := by omega

-- Model translation is a separate premise, in both directions.
-- Bounds use arbitrary already supplied comparable resource units.
theorem comparison_with_overhead (a b c d : ℕ)
    (h : a ≤ b + c) (h' : b ≤ a + d) :
    a - b ≤ c ∧ b - a ≤ d := by omega

-- Equal zero predicates do NOT identify the formal polynomial or
-- degree filtration. This is a generic algebraic negative control,
-- not a refutation or validation of the ternary decoding theorem.
open Polynomial in
theorem same_zero_different_degree :
    (∀ x : ℤ, (X : ℤ[X]).eval x = 0 ↔ ((X : ℤ[X])^2).eval x = 0) ∧
    (X : ℤ[X]).natDegree ≠ ((X : ℤ[X])^2).natDegree := by
  constructor
  · intro x
    simp [pow_two, mul_eq_zero]
  · simp

#print axioms affordable_overhead
#print axioms comparison_with_overhead
#print axioms same_zero_different_degree
end DASHI.CryptoResourceModelBoundaryExact
