import Mathlib
namespace DASHI.Portfolio83
theorem indexedGuardNecessary {α : Type} (Y K : Set α) (k : α)
    (hk : k ∈ K) (h : K ⊆ Y) : k ∈ Y := h hk
theorem positiveCostDescent (c v : ℝ) (h : 0 < c) : v < c + v := by linarith
end DASHI.Portfolio83
