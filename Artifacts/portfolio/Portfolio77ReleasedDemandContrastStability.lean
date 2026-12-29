import Mathlib

/- Portfolio77: exact scalar and residual algebra candidates.
   Original spectral projection, conditional expectation, cubical
   incidence and physical field admission remain separate obligations.
   No proof-kernel replay claimed. -/
namespace Portfolio77

theorem phase_gradient (a b c : ℝ) :
    (a-b)^2+(b-c)^2+(c-a)^2 =
      3*(a^2+b^2+c^2)-(a+b+c)^2 := by ring

theorem phase_gradient_bound (a b c : ℝ) :
    (a-b)^2+(b-c)^2+(c-a)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a+b+c)]

theorem total_cut_quarter (q M ell : ℝ) (h : ell ≤ q^2*M/324) :
    3*ell/2 ≤ q^2*M/216 := by linarith

end Portfolio77
