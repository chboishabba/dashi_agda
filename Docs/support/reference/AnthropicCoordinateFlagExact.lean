/-!
Coordinate flag admission, not general discovery. Classical invariant
subspaces and Schur complement; consumes AnthropicProjectedFlagExact and the
original upstream filtration predicates (Anthropic, Apache-2.0,
487d55985d80f85f6b749248c513ec43eae38336).
Source-written, uncompiled.
-/
import AnthropicProjectedFlagExact
import AnthropicIntegralPrefixExact

namespace DASHI.AnthropicCoordinateFlagExact
open Matrix

section Support
variable {r : ℕ}

theorem action_preserves_support (A : Matrix (Fin r) (Fin r) ℤ)
    (I : Set (Fin r)) (x : Fin r → ℤ)
    (closed : ∀ i ∉ I, ∀ j ∈ I, A i j = 0)
    (hx : ∀ j ∉ I, x j = 0) :
    ∀ i ∉ I, (A *ᵥ x) i = 0 := by
  classical
  intro i hi
  change (∑ j : Fin r, A i j * x j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ I
  · rw [closed i hi j hj, zero_mul]
  · rw [hx j hj, mul_zero]

end Support

-- D_i are positive Gram determinants of the nested integral bases.
-- The projected quotient determinant is D_i / D_(i-1).
theorem slopeCross (a b c : ℚ) (ha : 0 < a) (hb : 0 < b) :
    b / a ≤ c / b ↔ b * b ≤ a * c := by
  rw [div_le_div_iff₀ ha hb]
  rw [mul_comm c a]

theorem strictSlopeCross (a b c : ℚ) (ha : 0 < a) (hb : 0 < b) :
    b / a < c / b ↔ b * b < a * c := by
  rw [div_lt_div_iff₀ ha hb]
  rw [mul_comm c a]

#print axioms action_preserves_support
#print axioms slopeCross
#print axioms strictSlopeCross
end DASHI.AnthropicCoordinateFlagExact
