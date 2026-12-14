import Mathlib

namespace DASHI.ArithmeticGeometry

/-- Legendre's factorial bound and the filtration cutoff at p = 5.
The inequality is the arithmetic part of the divided-Frobenius estimate. -/
theorem fm_tail_envelope (N w j q v : ℕ)
    (hTail : 4 * (N + w) ≤ 3 * (j + q))
    (hFac : 4 * v ≤ j) : N + w + v ≤ j + q := by
  omega

/-- A cycle in the mapping fibre of negative identity has a boundary.
This mirrors the constructive Agda witness, not the comparison theorem. -/
theorem neg_id_fiber_boundary {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (d : A →+ B) (e : C →+ A) (a : B) (b : A)
    (h : -a = d b) :
    ∃ x : A, ∃ y : C, d x = a ∧ -x - e y = b := by
  refine ⟨-b, 0, ?_, ?_⟩
  · calc
      d (-b) = -(d b) := by simp
      _ = -(-a) := congrArg (fun z : B => -z) h.symm
      _ = a := neg_neg a
  · simp

end DASHI.ArithmeticGeometry
