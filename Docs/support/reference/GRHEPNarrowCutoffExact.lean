import GRHEPNarrowKernelExact
import GRHEPShiftedCountExact

/-! DASHI / Johl Brown. Sharp half-endpoint charge and finite cutoff at
b=13/20. No improper integral. Attach to actual shifted mass/closed
carrier; the analytic caps on the original right line remain the
same explicit producer obligations. Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPNarrowCutoffExact
open MeasureTheory Set
open Dashi.GRHEPFiniteCutoffKernelExact Dashi.GRHEPVariableWidthMassExact
open Dashi.GRHEPNarrowKernelExact

def b : ℝ := 13/20
def narrowIntegral (B y : ℝ) : ℝ := ∫ w in Icc b B, 1/(w^2+y^2)

theorem narrowIntegral_eq {B y : ℝ} (hB : b≤B) (hy : 0<y) :
    narrowIntegral B y=(Real.arctan (y/b)-Real.arctan (y/B))/y := by
  have hb : 0<b := by norm_num [b]
  have hB0 := hb.trans_le hB
  unfold narrowIntegral
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hB]
  have he : (fun w : ℝ => 1/(w^2+y^2)) = fun w => (y^2+w^2)⁻¹ := by
    funext w; rw [add_comm]; rfl
  rw [he,integral_inv_sq_add_sq hy.ne']
  have h1 := Real.arctan_inv_of_pos (div_pos hy hb)
  have h2 := Real.arctan_inv_of_pos (div_pos hy hB0)
  rw [show (y/b)⁻¹=b/y by field_simp] at h1
  rw [show (y/B)⁻¹=B/y by field_simp] at h2
  have H : Real.arctan (B/y)-Real.arctan (b/y)=
      Real.arctan (y/b)-Real.arctan (y/B) := by linarith
  rw [H]
  ring

theorem narrowIntegral_zero {B : ℝ} (hB : b≤B) :
    narrowIntegral B 0=1/b-1/B := by
  unfold narrowIntegral
  simpa using Dashi.GRHEPBoundedHeightExact.inverse_square_integral
    (a:=b) (by norm_num [b]) hB

theorem narrowIntegral_nonneg (B y : ℝ) : 0≤narrowIntegral B y := by
  unfold narrowIntegral
  exact setIntegral_nonneg measurableSet_Icc (fun w _ => by positivity)

-- A sharp finite endpoint ratio. For t<=1, the integrand
-- (1+t²)/(1+t²v²) is pointwise <= 2/(1+v²) on 0<=v<=1.
theorem arctan_half_endpoint {t : ℝ} (ht : 0<t) (h1 : t≤1) :
    (1+t^2)*(Real.arctan t/t)≤Real.pi/2 := by
  have hs : t^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤1+t by positivity)]
  have hF : Continuous (fun v : ℝ => (1+t^2)/(1+(v*t)^2)) :=
    continuous_const.div (continuous_const.add ((continuous_id.mul continuous_const).pow 2))
      (fun v => by positivity)
  have hG : Continuous (fun v : ℝ => 2/(1+v^2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun v => by positivity)
  have H := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (hF.intervalIntegrable 0 1) (hG.intervalIntegrable 0 1)
    (fun v hv => by
      have hv2 : v^2≤1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (show 0≤1+v by linarith [hv.1])]
      apply (div_le_div_iff₀ (by positivity : (0:ℝ)<1+(v*t)^2)
        (by positivity : (0:ℝ)<1+v^2)).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hv2)])
  simp only [div_eq_mul_inv] at H
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_right _ ht.ne',
    zero_mul,one_mul,integral_inv_one_add_sq,integral_inv_one_add_sq,
    Real.arctan_zero,sub_zero,sub_zero,Real.arctan_one] at H
  simpa [div_eq_mul_inv,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using H

theorem narrow_weight {y : ℝ} (hy : 0<y) :
    spectralWeight y≤0.402*widthKernel b y+
      (2/Real.pi)*(Real.arctan (y/b)/y) := by
  have hb : 0<b := by norm_num [b]
  let t : ℝ := y/b
  have ht : 0<t := div_pos hy hb
  have H := if h : t≤1 then scaled_small ht h else scaled_large (le_of_not_ge h)
  have hs : Real.sqrt (1/4+y^2)=b*Real.sqrt ((10/13:ℝ)^2+t^2) := by
    have he : (1/4:ℝ)+y^2=b^2*((10/13:ℝ)^2+t^2) := by
      dsimp [t,b]; ring
    rw [he,Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq_eq_abs,abs_of_pos hb]
  have H' := div_le_div_of_nonneg_right H hb.le
  unfold spectralWeight widthKernel
  rw [hs]
  convert H' using 1
  · field_simp [hb.ne'] <;> ring
  · dsimp [t]
    field_simp [hb.ne',hy.ne',Real.pi_ne_zero] <;> ring

theorem narrow_tail_half {B y : ℝ} (hB : 0<B) (hy : 0<y) (hyB : y≤B) :
    (2/Real.pi)*(Real.arctan (y/B)/y)≤(1/2)*widthKernel B y := by
  have ht : 0<y/B := div_pos hy hB
  have h1 : y/B≤1 := (div_le_iff₀ hB).2 (by simpa using hyB)
  have H := arctan_half_endpoint ht h1
  unfold widthKernel
  have hden : 0<B^2+y^2 := by positivity
  apply (le_div_iff₀ hden).2
  have he : (2/Real.pi)*(Real.arctan (y/B)/y)*(B^2+y^2)=
      B*(2/Real.pi)*((1+(y/B)^2)*(Real.arctan (y/B)/(y/B))) := by
    field_simp [hB.ne',hy.ne',Real.pi_ne_zero] <;> ring
  rw [he]
  have H' := mul_le_mul_of_nonneg_left H (show 0≤B*(2/Real.pi) by positivity)
  calc
    _ ≤ B*(2/Real.pi)*(Real.pi/2) := by linarith only [H']
    _ = _ := by ring

-- Low region: exact half charge, rather than previous 2/3.
theorem narrow_low_point {B y : ℝ} (hB : b≤B) (hy : 0≤y) (hyB : y≤B) :
    spectralWeight y≤0.402*widthKernel b y+
      (2/Real.pi)*narrowIntegral B y+(1/2)*widthKernel B y := by
  have hb : 0<b := by norm_num [b]
  have hB0 := hb.trans_le hB
  by_cases hz : y=0
  · subst y
    rw [narrowIntegral_zero hB]
    have hf : spectralWeight 0=2 := by norm_num [spectralWeight,Real.sqrt_eq_iff_sq_eq]
    have hw (w : ℝ) (hw0 : w≠0) : widthKernel w 0=2/w := by
      unfold widthKernel; field_simp [hw0]; ring
    rw [hf,hw b hb.ne',hw B hB0.ne']
    have hP := coefficient_pi
    have hE : 0≤(1-2/Real.pi)/B := by
      apply div_nonneg (by linarith [hP.2]) hB0.le
    have H : 2≤(0.804+2/Real.pi)/b := by
      apply (le_div_iff₀ hb).2
      norm_num [b] at *
      linarith [hP.1]
    linarith only [H,hE,show (0.402:ℝ)*(2/b)+(2/Real.pi)*(1/b-1/B)+(1/2)*(2/B)=
      (0.804+2/Real.pi)/b+(1-2/Real.pi)/B by ring]
  · have hy0 : 0<y := lt_of_le_of_ne hy (Ne.symm hz)
    have H := narrow_weight hy0
    have ht := narrow_tail_half hB0 hy0 hyB
    rw [narrowIntegral_eq hB hy0]
    linarith only [H,ht,show (2/Real.pi)*(Real.arctan (y/b)/y)=
      (2/Real.pi)*((Real.arctan (y/b)-Real.arctan (y/B))/y)+
      (2/Real.pi)*(Real.arctan (y/B)/y) by ring]

-- Hybrid clipped charge. For y<=B use atan(y/B)<=y/B;
-- for y>B use the elementary spectral weight <=1/y.
theorem narrow_clipped_point {B y : ℝ} (hB : b≤B) (hy : 0≤y) :
    spectralWeight y≤0.402*widthKernel b y+
      (2/Real.pi)*narrowIntegral B y+1/max B y := by
  have hb : 0<b := by norm_num [b]
  have hB0 := hb.trans_le hB
  by_cases h : y≤B
  · rw [max_eq_left h]
    have H := narrow_low_point hB hy h
    have ht : (1/2)*widthKernel B y≤1/B := by
      unfold widthKernel
      rw [show (1/2:ℝ)*(2*B/(B^2+y^2))=B/(B^2+y^2) by ring]
      exact (div_le_div_iff₀ (by positivity) hB0).2 (by nlinarith [sq_nonneg y])
    linarith
  · rw [max_eq_right (le_of_not_ge h)]
    have H := spectral_large (by linarith : 0<y)
    have H1 := widthKernel_nonneg (y:=y) hb.le
    have H2 := mul_nonneg (by positivity : 0≤2/Real.pi) (narrowIntegral_nonneg B y)
    linarith

end Dashi.GRHEPNarrowCutoffExact
