import GRHEPVariableWidthMassExact
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds

/-! Johl Brown / DASHI. Finite arctangent proof of the previous cutoff
majorant, avoiding the improper Stieltjes substitution. Original
Mathlib integral and pi-bound owners retained. Source-written,
unelaborated; no additional analytic source premise. -/
noncomputable section
namespace Dashi.GRHEPFiniteCutoffKernelExact
open MeasureTheory Set
open Dashi.GRHEPVariableWidthMassExact
open Dashi.GRHEPBoundedHeightExact

def spectralWeight (y : ℝ) : ℝ := 1/Real.sqrt (1/4+y^2)

def cutoffIntegral (B y : ℝ) : ℝ :=
  ∫ w in Icc (1:ℝ) B, 1/(w^2+y^2)

theorem arctan_bounds {y : ℝ} (hy : 0 ≤ y) :
    y/(1+y^2) ≤ Real.arctan y ∧ Real.arctan y ≤ y := by
  have hc : Continuous (fun t : ℝ => 1/(1+t^2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun t => by positivity)
  have hi : IntervalIntegrable (fun t : ℝ => 1/(1+t^2)) volume 0 y :=
    hc.intervalIntegrable _ _
  have hlow := intervalIntegral.integral_mono_on hy
    (f := fun _ : ℝ => 1/(1+y^2)) intervalIntegrable_const hi
    (fun t ht => by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2)
        (show 0 ≤ y+t by linarith [ht.1])])
  have hup := intervalIntegral.integral_mono_on hy hi
    (g := fun _ : ℝ => (1:ℝ)) intervalIntegrable_const
    (fun t _ => (div_le_iff₀ (by positivity : (0:ℝ)<1+t^2)).2
      (by nlinarith [sq_nonneg t]))
  rw [intervalIntegral.integral_const,integral_one_div_one_add_sq,
    Real.arctan_zero,sub_zero] at hlow
  rw [integral_one_div_one_add_sq,Real.arctan_zero,sub_zero,
    intervalIntegral.integral_const] at hup
  constructor
  · simpa [div_eq_mul_inv,smul_eq_mul] using hlow
  · simpa using hup

theorem cutoffIntegral_eq {B y : ℝ} (hB : 1 ≤ B) (hy : 0 < y) :
    cutoffIntegral B y =
      (Real.arctan y-Real.arctan (y/B))/y := by
  have hB0 : 0 < B := by linarith
  unfold cutoffIntegral
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hB]
  have he : (fun w : ℝ => 1/(w^2+y^2)) = fun w => (y^2+w^2)⁻¹ := by
    funext w
    rw [add_comm]
    exact one_div _
  rw [he,integral_inv_sq_add_sq hy.ne']
  have h1 := Real.arctan_inv_of_pos hy
  have h2 := Real.arctan_inv_of_pos (div_pos hy hB0)
  have he1 : (y/B)⁻¹ = B/y := by field_simp
  rw [he1] at h2
  rw [← one_div] at h1
  rw [h1,h2]
  ring

theorem cutoffIntegral_zero {B : ℝ} (hB : 1 ≤ B) :
    cutoffIntegral B 0 = 1-1/B := by
  unfold cutoffIntegral
  simpa using (inverse_square_integral (a:=1) (by norm_num) hB)

-- Both inequalities on the square root are elementary.
theorem spectral_small {y : ℝ} (hy : 0 ≤ y) (h1 : y ≤ 1) :
    spectralWeight y ≤ 2/(1+y^2) := by
  have hs := Real.sq_sqrt (show 0 ≤ (1/4:ℝ)+y^2 by positivity)
  have hs0 : 0 < Real.sqrt ((1/4:ℝ)+y^2) := Real.sqrt_pos.2 (by positivity)
  have hsq : (1+y^2)^2 ≤ (2*Real.sqrt (1/4+y^2))^2 := by
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 2-y^2 by nlinarith)]
  have H : 1+y^2 ≤ 2*Real.sqrt (1/4+y^2) := by
    by_contra! hn
    have H := mul_pos (sub_pos.mpr hn)
      (show 0 < 1+y^2+2*Real.sqrt (1/4+y^2) by positivity)
    nlinarith only [H,hsq]
  unfold spectralWeight
  exact (div_le_div_iff₀ hs0 (by positivity)).2 (by linarith)

theorem spectral_large {y : ℝ} (hy : 0 < y) :
    spectralWeight y ≤ 1/y := by
  have hs := Real.sq_sqrt (show 0 ≤ (1/4:ℝ)+y^2 by positivity)
  have hs0 : 0 < Real.sqrt ((1/4:ℝ)+y^2) := Real.sqrt_pos.2 (by positivity)
  have H : y ≤ Real.sqrt (1/4+y^2) := by
    by_contra! hn
    have H := mul_pos (sub_pos.mpr hn)
      (show 0 < y+Real.sqrt (1/4+y^2) by positivity)
    nlinarith only [H,hs]
  exact one_div_le_one_div_of_le hy H

-- Finite cutoff only, with the original 0.71 coefficient and 1/B
-- tail. At y=0 the integral is the original inverse-square identity.
theorem finite_cutoff_kernel {B y : ℝ} (hB : 1 ≤ B) (hy : 0 ≤ y) :
    spectralWeight y ≤ (0.71:ℝ)*widthKernel 1 y+
      (2/Real.pi)*cutoffIntegral B y+(2/Real.pi)/B := by
  have hp := Real.pi_pos
  have hB0 : 0 < B := by linarith
  have hc0 : (0:ℝ) ≤ 2/Real.pi := by positivity
  have hc1 : (0.58:ℝ) ≤ 2/Real.pi := by
    apply (le_div_iff₀ hp).2
    linarith [Real.pi_lt_d2]
  have hc2 : 2/Real.pi ≤ (0.71:ℝ) := by
    apply (div_le_iff₀ hp).2
    linarith [Real.pi_gt_three]
  by_cases hz : y=0
  · subst y
    rw [cutoffIntegral_zero hB]
    have h2 : Real.sqrt (1/4:ℝ)=1/2 := by
      have H := Real.sq_sqrt (by norm_num : (0:ℝ)≤1/4)
      nlinarith [Real.sqrt_nonneg (1/4)]
    have hw : widthKernel 1 0=2 := by norm_num [widthKernel]
    have hf : spectralWeight 0=2 := by
      unfold spectralWeight
      norm_num [h2]
    rw [hw,hf]
    linarith only [hc1,show (2/Real.pi)*(1-1/B)+(2/Real.pi)/B=2/Real.pi by ring]
  · have hy0 : 0<y := lt_of_le_of_ne hy (Ne.symm hz)
    have htail := (arctan_bounds (div_nonneg hy hB0.le)).2
    have hJ : Real.arctan y/y ≤ cutoffIntegral B y+1/B := by
      rw [cutoffIntegral_eq hB hy0]
      have H := (div_le_div_iff₀ hy0 hB0).2 (show Real.arctan (y/B)*B≤y by
        exact (le_div_iff₀ hB0).1 htail)
      linarith
    have hcharge := mul_le_mul_of_nonneg_left hJ hc0
    rw [mul_add,show (2/Real.pi)*(1/B)=(2/Real.pi)/B by ring] at hcharge
    by_cases hsmall : y≤1
    · have H := spectral_small hy hsmall
      have ha := (arctan_bounds hy).1
      have hl : 1/(1+y^2) ≤ Real.arctan y/y := by
        apply (le_div_iff₀ hy0).2
        simpa [div_eq_mul_inv,mul_comm] using ha
      have h := mul_le_mul_of_nonneg_left hl hc0
      have h' := mul_le_mul_of_nonneg_right hc1 (show 0≤1/(1+y^2) by positivity)
      have he : (0.71:ℝ)*widthKernel 1 y + (0.58:ℝ)*(1/(1+y^2)) =
        2/(1+y^2) := by unfold widthKernel; ring
      linarith
    · have hy1 : 1≤y := le_of_lt (lt_of_not_ge hsmall)
      have H := spectral_large hy0
      have ha := (arctan_bounds (inv_nonneg.mpr hy)).2
      rw [Real.arctan_inv_of_pos hy0] at ha
      have hA : (Real.pi/2-1/y)/y ≤ Real.arctan y/y :=
        div_le_div_of_nonneg_right (by simpa [one_div] using (show Real.pi/2-y⁻¹≤Real.arctan y by linarith)) hy
      have h := mul_le_mul_of_nonneg_left hA hc0
      have he : (2/Real.pi)*((Real.pi/2-1/y)/y) =
          1/y-(2/Real.pi)/y^2 := by field_simp [hp.ne',hy0.ne']; ring
      rw [he] at h
      have hc : (2/Real.pi)/y^2 ≤ (0.71:ℝ)*widthKernel 1 y := by
        have h1 := div_le_div_of_nonneg_right hc2 (sq_nonneg y)
        have h2 : (0.71:ℝ)/y^2 ≤ (0.71:ℝ)*widthKernel 1 y := by
          unfold widthKernel
          rw [show (0.71:ℝ)*(2*1/(1^2+y^2))=1.42/(1+y^2) by ring]
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          nlinarith
        exact h1.trans h2
      linarith

end Dashi.GRHEPFiniteCutoffKernelExact
