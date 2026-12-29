import Mathlib

/-! RP2 arithmetic receiver. Conditional covariance and event Cauchy
are analytic inputs; no physical-scale estimate or gap is assumed.
Wilson DOI 10.1103/PhysRevD.10.2445. -/
set_option autoImplicit false
namespace DASHI.YM.RootedChartPayment

theorem exceptionalScaled (p k b loss : ℝ)
    (hp : 0 ≤ p) (hp1 : p < 1) (hk : 0 ≤ k)
    (hb : b^2 ≤ p*k) (h : (1-p)*loss = (1-p)*k+b^2) :
    (1-p)*k ≤ (1-p)*loss ∧ (1-p)*loss ≤ k := by
  constructor
  · rw [h]
    linarith [sq_nonneg b]
  · rw [h]
    nlinarith

theorem exceptionalLower (p k b loss : ℝ)
    (hp : p < 1) (h : (1-p)*loss = (1-p)*k+b^2) :
    k ≤ loss := by
  apply (mul_le_mul_left (show 0 < 1-p by linarith)).mp
  rw [h]
  linarith [sq_nonneg b]

end DASHI.YM.RootedChartPayment
