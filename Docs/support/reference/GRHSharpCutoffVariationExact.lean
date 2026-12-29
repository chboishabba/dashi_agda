import GRHSharpCutoffGlueExact
import Mathlib

/-! Exact transition variations in the literal cutoff chart. All interval
integrals here are ordinary real Lebesgue interval integrals. No GRH premise.
The polynomial is the classical quintic smoothstep. -/
namespace Dashi.GRHSharpCutoffExact
open Set Filter MeasureTheory
open scoped Topology

theorem extendedStep_reflect (t : ℝ) : extendedStep (1-t) = 1-extendedStep t := by
  by_cases h0 : t ≤ 0
  · rw [extendedStep_left h0, extendedStep_right (by linarith : 1 ≤ 1-t)]
    ring
  · by_cases h1 : 1 ≤ t
    · rw [extendedStep_right h1, extendedStep_left (by linarith : 1-t ≤ 0)]
      ring
    · rw [extendedStep_middle (by linarith) (by linarith),
        extendedStep_middle (by linarith) (by linarith), step_reflect]

theorem realWeight_sub {x h : ℝ} (hx : 2 ≤ x) (hh : 0 < h) (v : ℝ) :
    realWeight x h v =
      extendedStep (v-1) - extendedStep ((v-x)/h) := by
  unfold realWeight
  have he : (x+h-v)/h = 1-(v-x)/h := by
    field_simp [hh.ne'] <;> ring
  rw [he, extendedStep_reflect]
  by_cases hv : v ≤ x
  · rw [extendedStep_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) hh.le)]
    ring
  · rw [extendedStep_right (by linarith : 1 ≤ v-1)]
    ring

def stepD (t : ℝ) : ℝ := 30*t^2*(1-t)^2
def stepDD (t : ℝ) : ℝ := 60*t*(1-t)*(1-2*t)

theorem step_hasDeriv (t : ℝ) : HasDerivAt step (stepD t) t := by
  have ht := hasDerivAt_id t
  have h := (ht.pow 3).mul
    (((hasDerivAt_const t (10 : ℝ)).sub (ht.const_mul 15)).add
      ((ht.pow 2).const_mul 6))
  convert h using 1 <;> simp [step, stepD] <;> ring

theorem stepD_hasDeriv (t : ℝ) : HasDerivAt stepD (stepDD t) t := by
  have ht := hasDerivAt_id t
  have hs := (hasDerivAt_const t (1 : ℝ)).sub ht
  have h := ((ht.pow 2).const_mul 30).mul (hs.pow 2)
  convert h using 1 <;> simp [stepD, stepDD] <;> ring

theorem stepD_nonneg (t : ℝ) : 0 ≤ stepD t := by unfold stepD; positivity

theorem stepDD_nonneg {t : ℝ} (ht : t ∈ Icc 0 (1/2 : ℝ)) : 0 ≤ stepDD t := by
  have h1 : 0 ≤ 1-t := by linarith [ht.2]
  have h2 : 0 ≤ 1-2*t := by linarith [ht.2]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1) h1) h2

theorem stepDD_nonpos {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) 1) : stepDD t ≤ 0 := by
  have h0 : 0 ≤ t := by linarith [ht.1]
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h2 : 1-2*t ≤ 0 := by linarith [ht.1]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by norm_num) h0) h1) h2

theorem integral_stepD (a b : ℝ) :
    (∫ t in a..b, stepD t) = step b-step a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => step_hasDeriv t)
  exact (show Continuous stepD by unfold stepD; fun_prop).intervalIntegrable a b

theorem integral_stepDD (a b : ℝ) :
    (∫ t in a..b, stepDD t) = stepD b-stepD a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => stepD_hasDeriv t)
  exact (show Continuous stepDD by unfold stepDD; fun_prop).intervalIntegrable a b

theorem slope_mass : (∫ t in (0:ℝ)..1, stepD t) = 1 := by
  rw [integral_stepD, step_zero, step_one, sub_zero]

theorem curvature_mass : (∫ t in (0:ℝ)..1, |stepDD t|) = 15/4 := by
  have hc : Continuous (fun t => |stepDD t|) := by unfold stepDD; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1/2)) (hc.intervalIntegrable (1/2) 1)]
  have hL : (∫ t in (0:ℝ)..1/2, |stepDD t|) = ∫ t in (0:ℝ)..1/2, stepDD t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at ht
    exact abs_of_nonneg (stepDD_nonneg ht)
  have hR : (∫ t in (1/2:ℝ)..1, |stepDD t|) = ∫ t in (1/2:ℝ)..1, -stepDD t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at ht
    exact abs_of_nonpos (stepDD_nonpos ht)
  rw [hL,hR,intervalIntegral.integral_neg,integral_stepDD,integral_stepDD]
  norm_num [stepD]

def momentPrimitive (t : ℝ) : ℝ := t * stepD t - step t

theorem moment_hasDeriv (t : ℝ) : HasDerivAt momentPrimitive (t * stepDD t) t := by
  have h := ((hasDerivAt_id t).mul (stepD_hasDeriv t)).sub (step_hasDeriv t)
  convert h using 1 <;> simp [momentPrimitive] <;> ring

theorem integral_curvature_moment (a b : ℝ) :
    (∫ t in a..b, t * stepDD t) = momentPrimitive b - momentPrimitive a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => moment_hasDeriv t)
  exact (show Continuous (fun t => t*stepDD t) by unfold stepDD; fun_prop).intervalIntegrable a b

theorem curvature_first_moment : (∫ t in (0:ℝ)..1, t * |stepDD t|) = 15/8 := by
  have hc : Continuous (fun t => t*|stepDD t|) := by unfold stepDD; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1/2)) (hc.intervalIntegrable (1/2) 1)]
  have hL : (∫ t in (0:ℝ)..1/2, t*|stepDD t|) = ∫ t in (0:ℝ)..1/2, t*stepDD t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at ht
    rw [abs_of_nonneg (stepDD_nonneg ht)]
  have hR : (∫ t in (1/2:ℝ)..1, t*|stepDD t|) =
      ∫ t in (1/2:ℝ)..1, -(t*stepDD t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at ht
    rw [abs_of_nonpos (stepDD_nonpos ht), mul_neg]
  rw [hL,hR,intervalIntegral.integral_neg,integral_curvature_moment,integral_curvature_moment]
  norm_num [momentPrimitive,stepD,step]

-- Actual logarithmic transition chart. This change of variables is the
-- same coordinate used in cutoffTest, not a surrogate measure.
noncomputable def transitionCoord (a h u : ℝ) : ℝ := (Real.exp u-a)/h

theorem transition_integral {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ u in Real.log a..Real.log (a+h),
      g (transitionCoord a h u) * (Real.exp u/h)) = ∫ t in (0:ℝ)..1, g t := by
  have hderiv : ∀ u : ℝ, HasDerivAt (transitionCoord a h) (Real.exp u/h) u := by
    intro u
    exact ((Real.hasDerivAt_exp u).sub_const a).div_const h
  have hc : Continuous (fun u : ℝ => Real.exp u/h) := by fun_prop
  have H := intervalIntegral.integral_comp_mul_deriv
    (a := Real.log a) (b := Real.log (a+h)) (f := transitionCoord a h)
    (f' := fun u => Real.exp u/h) (g := g)
    (fun u _ => hderiv u) hc.continuousOn hg
  have h0 : transitionCoord a h (Real.log a) = 0 := by
    simp [transitionCoord, Real.exp_log ha]
  have h1 : transitionCoord a h (Real.log (a+h)) = 1 := by
    rw [transitionCoord, Real.exp_log (by linarith : 0 < a+h)]
    field_simp [hh.ne'] <;> ring
  simpa [Function.comp_def,h0,h1] using H

theorem transition_slope_mass {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    (∫ u in Real.log a..Real.log (a+h),
      stepD (transitionCoord a h u) * (Real.exp u/h)) = 1 := by
  rw [transition_integral ha hh stepD (by unfold stepD; fun_prop), slope_mass]

theorem transition_weighted_curvature {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    (∫ u in Real.log a..Real.log (a+h),
      |stepDD (transitionCoord a h u)| * (Real.exp u/h)^2) =
      (a/h)*(15/4)+15/8 := by
  let g : ℝ → ℝ := fun t => (a/h+t)*|stepDD t|
  have hg : Continuous g := by unfold g stepDD; fun_prop
  have H := transition_integral ha hh g hg
  have he : (fun u => g (transitionCoord a h u)*(Real.exp u/h)) =
      fun u => |stepDD (transitionCoord a h u)|*(Real.exp u/h)^2 := by
    funext u
    have ht : a/h+transitionCoord a h u=Real.exp u/h := by
      unfold transitionCoord
      ring
    simp only [g,ht]
    ring
  rw [he] at H
  rw [H]
  have hfun : g = fun t => (a/h)*|stepDD t|+t*|stepDD t| := by
    funext t
    simp only [g]
    ring
  rw [hfun,intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
    curvature_mass,curvature_first_moment]
  · exact (show Continuous (fun t => (a/h)*|stepDD t|) by unfold stepDD; fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun t => t*|stepDD t|) by unfold stepDD; fun_prop).intervalIntegrable _ _

end Dashi.GRHSharpCutoffExact
