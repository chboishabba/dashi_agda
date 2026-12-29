import Mathlib

/-! SH4–5: scalar residual receiver, not a proof of the analytic
conditional expectation or physical normalization hypotheses. -/
set_option autoImplicit false
namespace DASHI.YM.SmoothHorizontalWeld

theorem residualDecomposition (b a m e pb pa pm pe : ℝ)
    (h : b = a+m+e) (hp : pb=pa+pm+pe) :
    b-pb=(a-pa)+(m-pm)+(e-pe) := by linarith

theorem threeTermSquare (a m e : ℝ) :
    (a+m+e)^2 ≤ 3*(a^2+m^2+e^2) := by
  nlinarith [sq_nonneg (a-m), sq_nonneg (a-e), sq_nonneg (m-e)]

theorem nestedPayment (v w t u : ℝ)
    (h : v=w+t) (hw : w≤u) (ht : 0≤t) :
    v≤u+t := by linarith

end DASHI.YM.SmoothHorizontalWeld
