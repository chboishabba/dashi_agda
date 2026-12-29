import Mathlib
namespace DASHI.Portfolio82
theorem lockIncrement (old delta sigma : ℝ) (h : sigma ≠ 0) :
    old + sigma * (delta / sigma) = old + delta := by
  field_simp
theorem strictActionCost (c v : ℝ) (hc : 0 < c) : v < c + v := by linarith
theorem losingTrapStep {S : Type} (lose : S → Prop) (x : S)
    (next : S → Prop) (h : lose x → ∃ y, next y ∧ lose y)
    (hx : lose x) : ∃ y, next y ∧ lose y := h hx
theorem budgetSlack (s budget : ℝ) (h : s > budget) : ¬ s ≤ budget := by linarith
end DASHI.Portfolio82
