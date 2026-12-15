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


/-- Three Frobenius steps on nonzero grades modulo 125 exhaust the nilpotent block. -/
theorem grade_pivot_inverse_three {R : Type*} [Ring R] (k : R)
    (hk : k * k * k = 0) :
    (-1 + k) * (-(1 + k + k*k)) = 1 ∧
      (-(1 + k + k*k)) * (-1 + k) = 1 := by
  constructor
  · calc
      (-1 + k) * (-(1 + k + k*k)) = 1 - k*k*k := by noncomm_ring
      _ = 1 := by rw [hk]; simp
  · calc
      (-(1 + k + k*k)) * (-1 + k) = 1 - k*k*k := by noncomm_ring
      _ = 1 := by rw [hk]; simp

/-- Endomorphism form of exact block cancellation. -/
theorem grade_projection_idempotent {R : Type*} [Ring R] (d h : R)
    (hd : d*d = 0) (hh : h*h = 0) (hdh : h*d*h = h) :
    (1-d*h-h*d)*(1-d*h-h*d) = 1-d*h-h*d := by
  calc
    (1-d*h-h*d)*(1-d*h-h*d) =
        1-d*h-h*d + d*(h*d*h-h) + (h*d*h-h)*d + d*(h*h)*d + h*(d*d)*h := by
          noncomm_ring
    _ = 1-d*h-h*d := by simp [hdh, hd, hh]

theorem grade_projection_chain {R : Type*} [Ring R] (d h : R)
    (hd : d*d = 0) : d*(1-d*h-h*d) = (1-d*h-h*d)*d := by
  apply sub_eq_zero.mp
  calc
    d*(1-d*h-h*d) - (1-d*h-h*d)*d = h*(d*d)-(d*d)*h := by noncomm_ring
    _ = 0 := by simp [hd]

/-- The source-cycle charge is indispensable when the precision map does
not commute with the selected coordinate splitting. -/
theorem grade_precision_charge {R : Type*} [Ring R] (r ds dt h : R)
    (comm : r*ds = dt*r) :
    r-r*h*ds = r*(1-ds*h-h*ds) + dt*r*h := by
  rw [← comm]
  noncomm_ring

end DASHI.ArithmeticGeometry
