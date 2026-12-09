import Mathlib

/-! Reference cross-check for §136, alongside the native Agda owner.
    Finite-field rejection is necessary, not sufficient, for Boolean feasibility. -/
namespace DASHI.CutModularObstructionExact

theorem combinationSound {R : Type*} [Fintype R] {p : ℕ}
    (w lhs rhs : R → ZMod p) (h : ∀ i, lhs i = rhs i) :
    (∑ i, w i * lhs i) = ∑ i, w i * rhs i := by
  simp only [h]

theorem projectedReject {X : Type*} {p : ℕ}
    (Valid Holds : X → Prop) (evaluate : X → ZMod p)
    (rhs fixed : ZMod p)
    (consequence : ∀ x, Valid x → evaluate x = rhs)
    (retained : ∀ x, Valid x → Holds x → evaluate x = fixed)
    (different : fixed ≠ rhs) :
    ∀ x, Valid x → Holds x → False := by
  intro x hv hh
  exact different ((retained x hv hh).symm.trans (consequence x hv))

theorem selectorF3 (a x₁ x₂ x₃ x₄ : ZMod 3)
    (h₁ : a + x₂ + x₃ + x₄ = 1)
    (h₂ : a + x₁ + x₃ + x₄ = 1)
    (h₃ : a + x₁ + x₂ + x₄ = 1)
    (h₄ : a + x₁ + x₂ + x₃ = 1) : a = 1 := by
  linear_combination h₁ + h₂ + h₃ + h₄

theorem newlyContained {V : Type*} [DecidableEq V]
    (C P : Finset V) (v : V)
    (clean : ¬ C ⊆ P) (hit : C ⊆ insert v P) : v ∈ C := by
  by_contra absent
  apply clean
  intro w hw
  rcases Finset.mem_insert.mp (hit hw) with eq | old
  · subst w
    exact False.elim (absent hw)
  · exact old

theorem extensionClean {G V : Type*} [DecidableEq V]
    (active : G → Finset (Finset V)) (g : G) (P : Finset V) (v : V)
    (clean : ∀ C ∈ active g, ¬ C ⊆ P)
    (posting : ∀ C ∈ active g, v ∈ C → ¬ C ⊆ insert v P) :
    ∀ C ∈ active g, ¬ C ⊆ insert v P := by
  intro C hC hit
  exact posting C hC (newlyContained C P v (clean C hC) hit) hit

end DASHI.CutModularObstructionExact
