/-!
The finite joint-law collision from the introspective diagram.
Two positive joint laws have the same marginals and support, but
different matching-coordinate event mass. This is not an LWE instance.
-/
import Mathlib

namespace DASHI.CryptoJointLawCollisionExact

def weight (m : Bool) (i j : Fin 2) : ℕ :=
  if i = j then (if m then 3 else 1) else (if m then 1 else 3)

def rowMass (m : Bool) (i : Fin 2) : ℕ := ∑ j, weight m i j
def colMass (m : Bool) (j : Fin 2) : ℕ := ∑ i, weight m i j
def total (m : Bool) : ℕ := ∑ i, rowMass m i
def diagonalMass (m : Bool) : ℕ := ∑ i, weight m i i

theorem support_full (m : Bool) (i j : Fin 2) : 0 < weight m i j := by
  cases m <;> fin_cases i <;> fin_cases j <;> decide

theorem same_rows (i : Fin 2) : rowMass true i = rowMass false i := by
  fin_cases i <;> decide

theorem same_cols (j : Fin 2) : colMass true j = colMass false j := by
  fin_cases j <;> decide

theorem same_total : total true = total false := by decide
theorem total_eight (m : Bool) : total m = 8 := by cases m <;> decide
theorem diagonal_true : diagonalMass true = 6 := by decide
theorem diagonal_false : diagonalMass false = 2 := by decide

theorem distinct_normalized_event :
    (diagonalMass true : ℚ) / total true ≠
    (diagonalMass false : ℚ) / total false := by
  rw [diagonal_true, diagonal_false, total_eight, total_eight]
  norm_num

-- Matching support and marginal weights does not determine this event.
theorem no_marginal_consumer
    (f : (Fin 2 → ℕ) → (Fin 2 → ℕ) → ℕ)
    (h : ∀ m, f (rowMass m) (colMass m) = diagonalMass m) : False := by
  have hr : rowMass true = rowMass false := funext same_rows
  have hc : colMass true = colMass false := funext same_cols
  have he : diagonalMass true = diagonalMass false := by
    rw [← h true, ← h false, hr, hc]
  rw [diagonal_true, diagonal_false] at he
  omega

#print axioms no_marginal_consumer
end DASHI.CryptoJointLawCollisionExact
