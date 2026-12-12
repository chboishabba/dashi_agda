import GRHSharpCutoffVariationExact

/-! Literal zeroth-order integral bound and scale normalization. The
remaining first/second derivative global integral proof uses the actual
transition moment owners; no fake proof or assumed closure of that gap. -/
namespace Dashi.GRHSharpCutoffExact
open MeasureTheory Set

theorem extendedStep_nonneg (t : ℝ) : 0 ≤ extendedStep t := by
  by_cases h0 : t ≤ 0
  · simp [extendedStep_left h0]
  · by_cases h1 : 1 ≤ t
    · simp [extendedStep_right h1]
    · rw [extendedStep_middle (by linarith) (by linarith)]
      exact step_nonneg (by linarith) (by linarith)

theorem extendedStep_le_one (t : ℝ) : extendedStep t ≤ 1 := by
  have h := extendedStep_nonneg (1-t)
  rw [extendedStep_reflect] at h
  linarith

theorem realWeight_nonneg (x h v : ℝ) : 0 ≤ realWeight x h v := by
  unfold realWeight
  exact mul_nonneg (extendedStep_nonneg _) (extendedStep_nonneg _)

theorem realWeight_le_one (x h v : ℝ) : realWeight x h v ≤ 1 := by
  unfold realWeight
  calc
    _ ≤ 1 * extendedStep ((x+h-v)/h) :=
      mul_le_mul_of_nonneg_right (extendedStep_le_one _) (extendedStep_nonneg _)
    _ ≤ 1 := by simpa using extendedStep_le_one ((x+h-v)/h)

theorem cutoffTest_norm_le_exp (x h u : ℝ) :
    ‖cutoffTest x h u‖ ≤ Real.exp (u/2) := by
  unfold cutoffTest
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (realWeight_nonneg _ _ _))]
  calc
    _ ≤ Real.exp (u/2) * 1 :=
      mul_le_mul_of_nonneg_left (realWeight_le_one _ _ _) (Real.exp_pos _).le
    _ = _ := mul_one _

theorem cutoffTest_norm_support {x h : ℝ} (hh : 0 < h) (hx : 0 < x+h) :
    Function.support (fun u => ‖cutoffTest x h u‖) ⊆
      Ioc 0 (Real.log (x+h)) := by
  intro u hu
  have hn : cutoffTest x h u ≠ 0 := by
    intro hz
    exact hu (by simp [hz])
  have hpos : 0 < u := lt_of_not_ge (fun hz => hn (cutoffTest_left x h hz))
  exact ⟨hpos,(cutoffTest_support hh hx hn).2⟩

theorem integral_exp_half (a b : ℝ) :
    (∫ u in a..b, Real.exp (u/2)) =
      2*Real.exp (b/2) - 2*Real.exp (a/2) := by
  have hderiv : ∀ u : ℝ, HasDerivAt
      (fun t : ℝ => 2*Real.exp (t/2)) (Real.exp (u/2)) u := by
    have h := ((Real.hasDerivAt_exp (u/2)).comp u
      ((hasDerivAt_id u).div_const 2)).const_mul 2
    convert h using 1 <;> ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hderiv u) (by
      exact (show Continuous (fun u : ℝ => Real.exp (u/2)) by fun_prop).intervalIntegrable a b)

theorem cutoff_L1 {x h : ℝ} (hx : 2 ≤ x) (hh : 0 < h) :
    (∫ u, ‖cutoffTest x h u‖) ≤ 2*Real.sqrt (x+h) := by
  have hpos : 0 < x+h := by linarith
  have hlog : 0 ≤ Real.log (x+h) := Real.log_nonneg (by linarith)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset
    (cutoffTest_norm_support hh hpos)]
  have hcon := (cutoffTest_contDiff x h).continuous.norm
  have hex : Continuous (fun u : ℝ => Real.exp (u/2)) := by fun_prop
  calc
    _ ≤ ∫ u in (0:ℝ)..Real.log (x+h), Real.exp (u/2) :=
      intervalIntegral.integral_mono_on hlog
        (hcon.intervalIntegrable _ _) (hex.intervalIntegrable _ _)
        (fun u _ => cutoffTest_norm_le_exp x h u)
    _ = 2*Real.sqrt (x+h)-2 := by
      rw [integral_exp_half, ← Real.log_sqrt hpos.le,
        Real.exp_log (Real.sqrt_pos.2 hpos)]
      norm_num
    _ ≤ _ := by linarith

-- Scale inequalities valid for every admissible real h, including ceil sqrt x.
theorem cutoff_scale_bounds {x h : ℝ} (hx : 2 ≤ x)
    (hhlo : Real.sqrt x ≤ h) (hhhi : h ≤ x) :
    2*Real.sqrt (x+h) ≤ 3*Real.sqrt x ∧
    3*Real.sqrt (x+h) ≤ 5*Real.sqrt x ∧
    Real.sqrt (x+h)*(9/2+(15/4)*(2+x/h)) ≤ 30*x := by
  have hx0 : 0 ≤ x := by linarith
  have hs0 := Real.sqrt_nonneg x
  have hs2 := Real.sq_sqrt hx0
  have hs1 : 1 ≤ Real.sqrt x := by
    by_contra H
    push_neg at H
    nlinarith
  have hh0 : 0 < h := by linarith
  have hm0 := Real.sqrt_nonneg (x+h)
  have hm2 := Real.sq_sqrt (by linarith : 0 ≤ x+h)
  have hm : Real.sqrt (x+h) ≤ (3/2)*Real.sqrt x := by
    by_contra H
    push_neg at H
    have hsq := sq_lt_sq' (show -Real.sqrt (x+h) < (3/2)*Real.sqrt x by linarith) H
    nlinarith
  have hdiv : x/h ≤ Real.sqrt x := by
    apply (div_le_iff₀ hh0).2
    have h := mul_le_mul_of_nonneg_left hhlo hs0
    nlinarith
  have hc : 9/2+(15/4)*(2+x/h) ≤ (63/4)*Real.sqrt x := by linarith
  have hc0 : 0 ≤ 9/2+(15/4)*(2+x/h) := by positivity
  refine ⟨by linarith,by linarith,?_⟩
  calc
    _ ≤ ((3/2)*Real.sqrt x)*((63/4)*Real.sqrt x) :=
      mul_le_mul hm hc hc0 (by positivity)
    _ ≤ 30*x := by nlinarith

end Dashi.GRHSharpCutoffExact
