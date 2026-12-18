import GRHEPBoundedHeightExact
import Mathlib.Tactic

/-! Scalar envelope for BMOR Theorem 1.1 -> Corollary 1.2.
Bennett–Martin–O'Bryant–Rechnitzer attribution retained.
DASHI supplies direct tangent majorant; logarithm interval certificates
remain explicit numerical inputs (executed independently, not Lean).
Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPBMORCorollaryExact

theorem log_tangent {u d : ℝ} (hu : 0 < u) (hd : 0 < d) :
    2*Real.log u-d*(u-1) ≤ 2*Real.log (2/d)-2+d := by
  have hv : 0 < 2/d := by positivity
  have H := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at H
  have he : u/(2/d) = u*d/2 := by field_simp
  rw [he] at H
  linarith

theorem bmor_shifted_envelope {ell x c B : ℝ}
    (hell : -1 < ell) (hx : ell+(502/1000:ℝ) ≤ x)
    (hc : (22737/100000:ℝ) < c)
    (hB : 2*Real.log (2/(c-22737/100000))-2+(c-22737/100000)
      -1/4-c*(502/1000) ≤ B) :
    (22737/100000:ℝ)*ell+2*Real.log (1+ell)-1/4 ≤ c*x+B := by
  have hd : 0 < c-22737/100000 := sub_pos.mpr hc
  have hc0 : 0 ≤ c := by linarith
  have H := log_tangent (u := 1+ell) (d := c-22737/100000) (by linarith) hd
  have hmul := mul_le_mul_of_nonneg_left hx hc0
  linarith

-- The exact signed parity offset is removed once, not counted again.
theorem count_error_envelope {N main sign ell x c B : ℝ}
    (hsign : |sign| ≤ 1) (hell : -1 < ell)
    (hcount : |N-(main-sign/4)| ≤
      (22737/100000:ℝ)*ell+2*Real.log (1+ell)-1/2)
    (hx : ell+(502/1000:ℝ) ≤ x)
    (hc : (22737/100000:ℝ) < c)
    (hB : 2*Real.log (2/(c-22737/100000))-2+(c-22737/100000)
      -1/4-c*(502/1000) ≤ B) :
    |N-main| ≤ c*x+B := by
  have H : |N-main| ≤ |N-(main-sign/4)|+|sign/4| := by
    rw [show N-main = (N-(main-sign/4))-(sign/4) by ring]
    exact abs_sub _ _
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)] at H
  have H' := bmor_shifted_envelope hell hx hc hB
  linarith

end Dashi.GRHEPBMORCorollaryExact
