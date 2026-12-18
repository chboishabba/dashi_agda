import Mathlib

/- Portfolio 69 scalar proof candidates. Kernel unrun.
   Full source and assumptions are in the portfolio proof ledger. -/
namespace Portfolio69

theorem variance_gap (a b : ℝ) :
    2*((a+b)/2)*(1-(a+b)/2) - (a*(1-a)+b*(1-b)) =
      (a-(a+b)/2)^2 + (b-(a+b)/2)^2 := by ring

theorem hidden_detail_payment (c0 c1 c2 d0 d1 d2 t : ℝ) :
    c0*d0 + t*(c1*d2+c2*d1) - c0*d0 =
      t*(c1*d2+c2*d1) := by ring

theorem orthogonal_energy (a b : ℝ) :
    (a+b)^2 - 2*a*b = a^2+b^2 := by ring

theorem pointwise_sign_bound (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ x*(1-x) ∧ x*(1-x) ≤ 1/4 := by
  constructor
  · exact mul_nonneg h0 (sub_nonneg.mpr h1)
  · nlinarith [sq_nonneg (x-1/2)]

end Portfolio69
