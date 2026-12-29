import Mathlib

/- Scalar consequences of Portfolio 64, source-written only.
   The literal incidence matrix and Fourier chart are checked separately
   by scripts/check_portfolio64.py. -/
namespace DASHI.Portfolio64

theorem atomicSquareBudget (l r u : ℝ)
    (h : r ≤ l) (hu : 0 ≤ u) :
    (l-r)*(l+r-2*u) ≤ l^2-r^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr h) hu
  nlinarith

theorem spectralResidualCoercivity (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    6*(a+b) ≤ 6*a+15*b ∧ 6*a+15*b ≤ 15*(a+b) := by
  constructor <;> linarith

theorem phaseFactor (u v w : ℤ) :
    u*(v+w) = u*v+u*w := by ring

theorem returnMetricShift (r g : ℝ)
    (hr : 0 < r) (hg : 0 < g) :
    g*r/(g+r) < r := by
  apply (div_lt_iff₀ (by linarith : 0 < g+r)).2
  nlinarith

end DASHI.Portfolio64
