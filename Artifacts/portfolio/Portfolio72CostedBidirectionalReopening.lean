import Mathlib

/- Source-written algebraic proof candidates for Portfolio 72.
   No Lean kernel execution is claimed. The field trace application,
   original packing graph duality and dependency locality are in the
   analytical ledger, not proved by these scalar identities. -/
namespace Portfolio72

theorem quadratic_active_probe {R : Type*} [CommRing R] (c d : R) :
    (c+d)^2-(c-d)^2 = 4*c*d := by ring

theorem cubic_active_probe {R : Type*} [CommRing R] (c d : R) :
    (c+d)^3+(c-d)^3-2*c^3 = 6*c*d^2 := by ring

theorem scalar_dual_gap (s x y : ℝ) (hs : 0 ≤ s) :
    2*y*(s*x)-s*y^2 ≤ s*x^2 := by
  have h : 0 ≤ s*(x-y)^2 := mul_nonneg hs (sq_nonneg _)
  nlinarith only [h]

theorem inverse_delta {R : Type*} [Ring R] (a b ai bi : R)
    (h₁ : bi*b = 1) (h₂ : a*ai = 1) :
    bi-ai = bi*(a-b)*ai := by
  rw [mul_sub, sub_mul, mul_assoc bi a ai, h₂, mul_one, h₁, one_mul]

end Portfolio72
