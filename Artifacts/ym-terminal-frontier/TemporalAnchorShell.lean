import Mathlib

/-! AS2 and AS5 finite scalar receivers. The conditional compact
group convolution and analytic bounds are in the proof manuscript;
this file does not assert them or the physical gap. -/
set_option autoImplicit false
namespace DASHI.YM.TemporalAnchorShell

theorem twoGapUpper (a b z eps : ℝ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ 1+eps) (hb : b ≤ 1+eps)
    (he0 : 0 ≤ eps) (he : eps < 1) (hz : 1-eps ≤ z) :
    a*b/z ≤ (1+eps)^2/(1-eps) := by
  have hp : 0 < 1-eps := by linarith
  have hz' : 0 < z := lt_of_lt_of_le hp hz
  have hab : a*b ≤ (1+eps)^2 := by
    calc
      a*b ≤ (1+eps)*(1+eps) :=
        mul_le_mul ha hb hb0 (by linarith)
      _ = (1+eps)^2 := by ring
  apply (div_le_div_iff₀ hz' hp).2
  calc
    a*b*(1-eps) ≤ (1+eps)^2*(1-eps) :=
      mul_le_mul_of_nonneg_right hab (le_of_lt hp)
    _ ≤ (1+eps)^2*z := mul_le_mul_of_nonneg_left hz (sq_nonneg _)

theorem signedAnchorPayment (endpoint anchor integral eps : ℝ)
    (h : integral = endpoint-anchor) (ha : |anchor| ≤ eps) :
    |integral-endpoint| ≤ eps := by
  rw [h]
  have he : endpoint-anchor-endpoint = -anchor := by ring
  rw [he, abs_neg]
  exact ha

end DASHI.YM.TemporalAnchorShell
