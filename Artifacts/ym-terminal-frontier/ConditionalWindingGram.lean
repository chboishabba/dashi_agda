import Mathlib

/-! TG186/OS5 conditional winding Gram arithmetic receiver.
Wilson DOI 10.1103/PhysRevD.10.2445. Conditional Cauchy–Schwarz and
Bayes input are analytical, not assumed physical attenuation.
No continuum uniformity or gap is asserted. -/
set_option autoImplicit false
namespace DASHI.YM.ConditionalWindingGram

theorem relativeInnovation (N P u d V : ℝ)
    (hd : 0 ≤ d) (hd1 : d < 1) (hP : 1-d ≤ P)
    (hN : N^2 ≤ d^2 * V) (hu : u * P = N) :
    (1-d)^2 * u^2 ≤ d^2 * V := by
  have hp : 0 ≤ P := by linarith
  have hq : (1-d)^2 ≤ P^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) (show 0 ≤ P + (1-d) by linarith)]
  calc
    (1-d)^2 * u^2 ≤ P^2 * u^2 :=
      mul_le_mul_of_nonneg_right hq (sq_nonneg u)
    _ = (u*P)^2 := by ring
    _ = N^2 := by rw [hu]
    _ ≤ d^2 * V := hN

theorem movingPair (u v du dv score : ℝ) :
    score * (u*v) + du*v + u*dv =
      score * (v*u) + dv*u + v*du := by ring

theorem flatInnovation (N P u : ℝ) (hp : 0 < P)
    (hn : N = 0) (hu : u * P = N) : u = 0 := by
  have h : u * P = 0 := hu.trans hn
  exact (mul_eq_zero.mp h).resolve_right (ne_of_gt hp)

end DASHI.YM.ConditionalWindingGram
