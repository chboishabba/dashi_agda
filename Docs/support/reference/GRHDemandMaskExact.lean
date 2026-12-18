import Mathlib
import GRHProgressionReceiptExact

/-! Johl Brown / DASHI. Consumer-relative finite mask refinement.
Classical finite partition and inclusion-exclusion; not a novel CRT
or finite Fourier theorem. Native execution remains separately checked. -/
namespace Dashi.GRHDemandMaskExact
open scoped BigOperators

variable {X : Type*} [DecidableEq X]

-- A paid fibre is never acquired again in a subsequent round.
def residual (paid demand : Finset X) : Finset X := demand \ paid

theorem residual_disjoint (paid demand : Finset X) :
    Disjoint paid (residual paid demand) := by
  classical
  rw [Finset.disjoint_left]
  intro x hp hx
  exact (Finset.mem_sdiff.mp hx).2 hp

theorem paid_union_residual (paid demand : Finset X) :
    paid ∪ residual paid demand = paid ∪ demand := by
  classical
  ext x
  simp only [residual, Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem no_reacquisition (paid demand : Finset X) (h : demand ⊆ paid) :
    residual paid demand = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact (Finset.mem_sdiff.mp hx).2 (h (Finset.mem_sdiff.mp hx).1)

-- A nonnegative exact prime-count histogram is sufficient on every
-- requested class whose fibre lies inside the paid mask.
theorem selected_sum_eq (paid demand : Finset X) (f g : X → ℕ)
    (h : demand ⊆ paid) (heq : ∀ x ∈ paid, f x = g x) :
    ∑ x ∈ demand, f x = ∑ x ∈ demand, g x := by
  apply Finset.sum_congr rfl
  intro x hx
  exact heq x (h hx)

-- Counterexample to sufficiency when a demanded cell is not observed:
-- a delta at that cell is indistinguishable from zero on paid cells.
theorem unpaid_collision (paid demand : Finset X) (x : X)
    (hd : x ∈ demand) (hp : x ∉ paid) :
    ∃ f g : X → ℕ, (∀ y ∈ paid, f y = g y) ∧
      (∑ y ∈ demand, f y) ≠ ∑ y ∈ demand, g y := by
  classical
  refine ⟨fun _ => 0, fun y => if y = x then 1 else 0, ?_, ?_⟩
  · intro y hy
    have hne : y ≠ x := fun h => hp (h ▸ hy)
    simp [hne]
  · simp [Finset.sum_ite_eq', hd]

end Dashi.GRHDemandMaskExact
