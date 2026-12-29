import GRHDirichletWeightedPrimeExact
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! EP (Ernvall-Hytönen–Palojärvi, Math. Comp. 91 (2022),
DOI 10.1090/MCOM/3691), Lemma 9 and Section 3.3.
DASHI source proofs of elementary log-power comparisons and exact rational
coefficient caps. The sharp analytic truncation, parity/log derivative
estimates and Lean admission of the numerical transcendental enclosures
remain separate obligations. -/
noncomputable section
namespace Dashi.GRHEPScalarExact

-- Global tangent inequality; no derivative maximum search is required.
theorem log_le_power_of_exp_one {a C x : ℝ} (ha : 0 < a)
    (hx : 0 < x) (hC : 1 ≤ a*C*Real.exp 1) :
    Real.log x ≤ C*x^a := by
  have h := Real.add_one_le_exp (a*Real.log x-1)
  have he : Real.exp (a*Real.log x-1) = x^a/Real.exp 1 := by
    rw [Real.exp_sub, Real.rpow_def_of_pos hx, mul_comm a (Real.log x)]
  rw [he] at h
  have hE := Real.exp_pos 1
  have h1 : a*Real.log x ≤ x^a/Real.exp 1 := by linarith
  have h2 := (le_div_iff₀ hE).1 h1
  have hp : 0 ≤ x^a := Real.rpow_nonneg hx.le _
  have h3 := mul_le_mul_of_nonneg_right hC hp
  have h4 : a*Real.exp 1*Real.log x ≤ a*Real.exp 1*(C*x^a) := by
    calc
      _ ≤ x^a := by nlinarith only [h2]
      _ ≤ _ := by nlinarith only [h3]
  exact le_of_mul_le_mul_left h4 (mul_pos ha hE)

theorem ep_log_power_077 {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ (4.778:ℝ)*x^(0.077:ℝ) := by
  apply log_le_power_of_exp_one (by norm_num) hx
  have h := Real.exp_one_gt_d9
  linarith

theorem ep_log_power_0385 {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ (9.556:ℝ)*x^(0.0385:ℝ) := by
  apply log_le_power_of_exp_one (by norm_num) hx
  have h := Real.exp_one_gt_d9
  linarith

theorem ep_loglog_linear {q x : ℝ} (hq : 3 ≤ q) (hx : 2 ≤ x) :
    Real.log (Real.log (q*x)) ≤ Real.log (4.778:ℝ) +
      0.077*Real.log q+0.077*Real.log x := by
  have hq0 : 0 < q := by linarith
  have hx0 : 0 < x := by linarith
  have hp : 1 < q*x := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hx)]
  have hl := Real.log_le_log (Real.log_pos hp) (ep_log_power_077 (mul_pos hq0 hx0))
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (mul_pos hq0 hx0) _).ne',
    Real.log_rpow (mul_pos hq0 hx0), Real.log_mul hq0.ne' hx0.ne'] at hl
  linarith

theorem ep_loglog_weighted {q x : ℝ} (hq : 3 ≤ q) (hx : 2 ≤ x) :
    x^(0.423:ℝ)*Real.log (Real.log (q*x)) ≤
      4.778*0.077*x^(0.5:ℝ) +
        (0.077*Real.log q+Real.log (4.778:ℝ))*x^(0.423:ℝ) := by
  have hx0 : 0 < x := by linarith
  have h := mul_le_mul_of_nonneg_left (ep_loglog_linear hq hx)
    (Real.rpow_nonneg hx0.le (0.423:ℝ))
  have H := mul_le_mul_of_nonneg_left (ep_log_power_077 hx0)
    (show 0 ≤ 0.077*x^(0.423:ℝ) by positivity)
  have he : x^(0.423:ℝ)*x^(0.077:ℝ) = x^(0.5:ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  calc
    _ ≤ x^(0.423:ℝ)*(Real.log (4.778:ℝ)+0.077*Real.log q+0.077*Real.log x) := h
    _ = (0.077*Real.log q+Real.log (4.778:ℝ))*x^(0.423:ℝ)+
          (0.077*x^(0.423:ℝ))*Real.log x := by ring
    _ ≤ (0.077*Real.log q+Real.log (4.778:ℝ))*x^(0.423:ℝ)+
          (0.077*x^(0.423:ℝ))*(4.778*x^(0.077:ℝ)) := add_le_add_left H _
    _ = _ := by
      calc
        _ = 4.778*0.077*(x^(0.423:ℝ)*x^(0.077:ℝ))+
          (0.077*Real.log q+Real.log (4.778:ℝ))*x^(0.423:ℝ) := by ring
        _ = _ := by rw [he]

theorem ep_loglog_square {q x : ℝ} (hq : 3 ≤ q) (hx : 2 ≤ x) :
    (Real.log (Real.log (q*x)))^2 ≤
      (0.077*9.556*x^(0.0385:ℝ)+0.077*Real.log q+
        Real.log (4.778:ℝ))^2 := by
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < q := by linarith
  have hqx : (6:ℝ) ≤ q*x := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hx)]
  have hl : 1 ≤ Real.log (q*x) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    linarith [Real.exp_one_lt_d9]
  have h0 : 0 ≤ Real.log (Real.log (q*x)) := Real.log_nonneg hl
  have h1 := ep_loglog_linear hq hx
  have h2 := ep_log_power_0385 hx0
  have hle : Real.log (Real.log (q*x)) ≤
      0.077*9.556*x^(0.0385:ℝ)+0.077*Real.log q+Real.log (4.778:ℝ) := by
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ 0.077*9.556*x^(0.0385:ℝ)+0.077*Real.log q+
      Real.log (4.778:ℝ)+Real.log (Real.log (q*x)) by linarith)]

-- Exact rational upper endpoints, tested independently with a rigorous
-- positive log-series remainder. Their transcendental Lean realization
-- is a separate task; these theorems certify the rational arithmetic only.
def zCap : ℚ := 1.56402205
def wCap : ℚ := 0.94802697
def logSixLower : ℚ := 1.79175946

theorem ep_rounding_arithmetic :
    (1.737+1.363*4.778 : ℚ) < 8.250 ∧
    (1.693+18.610*0.077*0.949+2.382*0.949 : ℚ) < 5.314 ∧
    (11.946+14.712*4.778+18.610*(4.778*0.077+0.949*zCap)+8.018*0.949 : ℚ) < 124.318 ∧
    (127.562*0.077^2*0.949+32.449*0.077*0.949+2.064*0.949 : ℚ) < 5.048 ∧
    (127.562*2*(0.077^2*9.556*0.974+0.077*zCap*0.949)+
      32.449*(4.778*0.077+0.949*zCap)+6.570*0.949 : ℚ) < 109.573 ∧
    ((79.146-1.72*0.583)*0.949+127.562*((0.077*9.556)^2+
      zCap^2*0.949+2*0.077*9.556*zCap*0.974) : ℚ) < 725.316 ∧
    (1/logSixLower+1.456 : ℚ) < 2.015 ∧
    (1.376+(8.4*0.077+1.255)*wCap : ℚ) < 3.179 ∧
    (12.939+1.3+13.962*4.778+8.4*4.778*0.077+
      (8.4*zCap+8.510)*wCap : ℚ) < 104.563 := by
  norm_num [zCap,wCap,logSixLower]

end Dashi.GRHEPScalarExact
