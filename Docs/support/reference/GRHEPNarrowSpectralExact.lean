import GRHEPNarrowCutoffExact
import GRHEPFiniteWidthSpectralExact

/-! DASHI / Johl Brown. The actual narrow finite spectral composition,
reusing the original finite width integration, multiplicity and clipped
Abel owners. This replaces their numerical lower width and endpoint
constant on the BMOR-free route. Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPNarrowSpectralExact
open MeasureTheory Set Complex Zeta23 Zeta23.ThmE
open Dashi.GRHEPFiniteCutoffKernelExact Dashi.GRHEPVariableWidthMassExact
open Dashi.GRHEPRealMassExact Dashi.GRHEPBoundedHeightExact
open Dashi.GRHEPFiniteWidthSpectralExact Dashi.GRHEPNarrowCutoffExact
open Dashi.GRHEPShiftedCountExact

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hp : χ.IsPrimitive)

-- Exact finite integral transport, before ANY comparison to the
-- infinite positive mass. All denominators are positive on Icc b B.
theorem narrow_finite_integral_identity {B : ℝ} (hB : b≤B)
    (S : Finset (C χ hq hp)) :
    (∑ r ∈ S, mult χ hq hp r*((2/Real.pi)*narrowIntegral B (y χ hq hp r))) =
      (1/Real.pi)*∫ w in Icc b B,
        (∑ r ∈ S, widthTerm χ hq hp w r)/w := by
  classical
  have hb0 : 0<b := by norm_num [b]
  have hterm : ∀ r ∈ S, IntegrableOn
      (fun w : ℝ => widthTerm χ hq hp w r/w) (Icc b B) := by
    intro r hr
    have hc : ContinuousOn (fun w : ℝ => widthTerm χ hq hp w r/w)
        (Icc b B) := by
      unfold widthTerm widthKernel
      apply ContinuousOn.div
      · apply continuousOn_const.mul
        apply ContinuousOn.div (continuousOn_const.mul continuousOn_id)
          ((continuousOn_id.pow 2).add continuousOn_const)
        intro w hw
        exact ne_of_gt (by have hw0 := hb0.trans_le hw.1; positivity)
      · exact continuousOn_id
      · intro w hw; linarith [hb0,hw.1]
    exact hc.integrableOn_compact isCompact_Icc
  have hsum : (fun w : ℝ => (∑ r ∈ S, widthTerm χ hq hp w r)/w) =
      fun w => ∑ r ∈ S, widthTerm χ hq hp w r/w := by
    funext w
    rw [Finset.sum_div]
  rw [hsum,integral_finset_sum S hterm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  unfold narrowIntegral
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro w hw
  unfold widthTerm widthKernel mult y
  rw [sq_abs]
  have hw0 : w≠0 := by linarith [hb0,hw.1]
  field_simp [hw0,Real.pi_ne_zero] <;> ring

-- Low cutoff: pay the exact endpoint mass, not an independent count.
theorem narrow_low_spectral_finite
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {B : ℝ} (hB : b≤B) (S : Finset (C χ hq hp))
    (hS : ∀ r ∈ S, y χ hq hp r≤B)
    {F : ℝ → ℝ} (hF : IntegrableOn F (Icc b B))
    (hcap : ∀ w ∈ Icc b B, widthMass χ hq hp w/w≤F w) :
    (∑ r ∈ S, mult χ hq hp r*spectralWeight (y χ hq hp r)) ≤
      0.402*widthMass χ hq hp b+(1/Real.pi)*∫ w in Icc b B, F w+
      (1/2)*widthMass χ hq hp B := by
  have h1 := finite_width_mass_le χ hq hp hGRH (by norm_num [b] : (0:ℝ)<b) S
  have hB0 : 0<B := (by norm_num [b] : (0:ℝ)<b).trans_le hB
  have h2 := finite_width_mass_le χ hq hp hGRH hB0 S
  have hi := finite_width_integral_le_from χ hq hp hGRH (by norm_num [b] : (0:ℝ)<b) hB S hF hcap
  have hpoint : ∀ r ∈ S,
      mult χ hq hp r*spectralWeight (y χ hq hp r) ≤
        0.402*widthTerm χ hq hp b r+
        mult χ hq hp r*((2/Real.pi)*narrowIntegral B (y χ hq hp r))+
        (1/2)*widthTerm χ hq hp B r := by
    intro r hr
    have H := mul_le_mul_of_nonneg_left
      (narrow_low_point hB (abs_nonneg _) (hS r hr)) (mult_nonneg χ hq hp r)
    rw [mul_add,mul_add,
      show mult χ hq hp r*(0.402*widthKernel b (y χ hq hp r))=
        0.402*widthTerm χ hq hp b r by rw [← width_abs]; ring,
      show mult χ hq hp r*((1/2)*widthKernel B (y χ hq hp r))=
        (1/2)*widthTerm χ hq hp B r by rw [← width_abs]; ring] at H
    exact H
  have H := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,narrow_finite_integral_identity χ hq hp hB S] at H
  exact H.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left hi (by positivity)))
    (mul_le_mul_of_nonneg_left h2 (by norm_num)))

-- High cutoff: the exact clipped inverse receiver at B replaces
-- the endpoint penalty. N_S is the original cumulative mass of S.
theorem narrow_hybrid_spectral_finite
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {B U : ℝ} (hB : b≤B) (hBU : B≤U)
    (S : Finset (C χ hq hp))
    (hS : ∀ r ∈ S, y χ hq hp r≤U)
    {F : ℝ → ℝ} (hF : IntegrableOn F (Icc b B))
    (hcap : ∀ w ∈ Icc b B, widthMass χ hq hp w/w≤F w) :
    (∑ r ∈ S, mult χ hq hp r*spectralWeight (y χ hq hp r)) ≤
      0.402*widthMass χ hq hp b+(1/Real.pi)*∫ w in Icc b B, F w+
      cumulative S (y χ hq hp) (mult χ hq hp) U/U+
      ∫ t in Icc B U, cumulative S (y χ hq hp) (mult χ hq hp) t/t^2 := by
  have h1 := finite_width_mass_le χ hq hp hGRH (by norm_num [b] : (0:ℝ)<b) S
  have hi := finite_width_integral_le_from χ hq hp hGRH (by norm_num [b] : (0:ℝ)<b) hB S hF hcap
  have hpoint : ∀ r ∈ S,
      mult χ hq hp r*spectralWeight (y χ hq hp r) ≤
        0.402*widthTerm χ hq hp b r+
        mult χ hq hp r*((2/Real.pi)*narrowIntegral B (y χ hq hp r))+
        mult χ hq hp r/max B (y χ hq hp r) := by
    intro r hr
    have H := mul_le_mul_of_nonneg_left
      (narrow_clipped_point hB (abs_nonneg _)) (mult_nonneg χ hq hp r)
    rw [mul_add,mul_add,
      show mult χ hq hp r*(0.402*widthKernel b (y χ hq hp r))=
        0.402*widthTerm χ hq hp b r by rw [← width_abs]; ring,
      show mult χ hq hp r*(1/max B (y χ hq hp r))=
        mult χ hq hp r/max B (y χ hq hp r) by ring] at H
    exact H
  have H := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    narrow_finite_integral_identity χ hq hp hB S,
    clipped_inverse_identity S (y χ hq hp) (mult χ hq hp)
      ((by norm_num [b] : (0:ℝ)<b).trans_le hB) hBU hS] at H
  have H' := H.trans (add_le_add_right (add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left hi (by positivity))) _)
  linarith only [H']


-- For an exact original closed window U, the cumulative finite
-- subtype sum at t<=U equals the same closed multiplicity count.
theorem cumulative_closedCarrier {t U : ℝ} (ht : t≤U) :
    cumulative (closedCarrier χ hq hp U) (y χ hq hp) (mult χ hq hp) t =
      closedCount (LZeros (LSeam_of hq hp)) t := by
  classical
  unfold cumulative
  rw [← Finset.sum_filter]
  have he : (closedCarrier χ hq hp U).filter
      (fun r => y χ hq hp r≤t)=closedCarrier χ hq hp t := by
    ext r
    simp only [Finset.mem_filter,mem_closedCarrier,y]
    exact ⟨fun h => h.2,fun h => ⟨h.trans ht,h⟩⟩
  rw [he]
  exact closedCarrier_count χ hq hp t


open Dashi.GRHEPShiftedWidthMassExact

-- Exact same real-width cap and elementary antiderivative from the
-- existing BMOR-free proof. pi is charged by the finite receiver,
-- NOT also by the primitive below.
def realWidthBudget (Q w : ℝ) :=
    Q-Real.log (2*Real.pi)+Real.log (w+1.5)+2/(w-1/2)

def realWidthIntegrand (Q w : ℝ) :=
    (Q-Real.log (2*Real.pi)+Real.log w)/w+
      1.5/w^2+2/(w*(w-1/2))

def realWidthPrimitive (Q w : ℝ) :=
    (Q-Real.log (2*Real.pi))*Real.log w+(Real.log w)^2/2-
      1.5/w+4*Real.log (2-1/w)

private theorem realWidthPrimitive_deriv (Q : ℝ) {w : ℝ} (hw : 1/2<w) :
    HasDerivAt (realWidthPrimitive Q) (realWidthIntegrand Q w) w := by
  have hw0 : 0<w := by linarith
  have h2 : 0<2-1/w := by
    have hi : 1/w<2 := (div_lt_iff₀ hw0).2 (by linarith)
    linarith
  have hlog := Real.hasDerivAt_log hw0.ne'
  have hinv := (hasDerivAt_id w).inv hw0.ne'
  have hA := hlog.const_mul (Q-Real.log (2*Real.pi))
  have hB := (hlog.pow 2).div_const 2
  have hC := hinv.const_mul (1.5:ℝ)
  have hD := ((hinv.const_sub 2).log h2.ne').const_mul 4
  have hd := ((hA.add hB).sub hC).add hD
  convert hd using 1
  · funext t
    unfold realWidthPrimitive
    ring
  · unfold realWidthIntegrand
    field_simp [hw0.ne',h2.ne',show w-1/2≠0 by linarith] <;> ring

theorem realWidth_integrable (Q : ℝ) {B : ℝ} (hB : b≤B) :
    IntegrableOn (realWidthIntegrand Q) (Icc b B) := by
  have hb : 1/2<b := by norm_num [b]
  have hw : ∀ w ∈ Icc b B, 0<w := fun w hw => by linarith [hw.1]
  apply ContinuousOn.integrableOn_compact _ isCompact_Icc
  unfold realWidthIntegrand
  apply ContinuousOn.add
  · apply ContinuousOn.add
    · apply ContinuousOn.div
      · apply continuousOn_const.add
        exact continuousOn_id.log (fun w hw' => (hw w hw').ne')
      · exact continuousOn_id
      · exact fun w hw' => (hw w hw').ne'
    · apply ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
      intro w hw'
      exact pow_ne_zero _ (hw w hw').ne'
  · apply ContinuousOn.div continuousOn_const
      (continuousOn_id.mul (continuousOn_id.sub continuousOn_const))
    intro w hw'
    exact mul_ne_zero (hw w hw').ne' (by linarith [hw'.1])

theorem actual_width_integral_cap
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {w : ℝ} (hw : 1/2<w) :
    widthMass χ hq hp w/w ≤ realWidthIntegrand (Real.log (q:ℝ)) w := by
  have hw0 : 0<w := by linarith
  have H := div_le_div_of_nonneg_right (widthMass_cap χ hq hp hGRH hw) hw0.le
  have hl : Real.log (w+1.5)≤Real.log w+1.5/w := by
    have HH := Real.log_one_add_le_self (x:=1.5/w) (by positivity)
    rw [show w+1.5=w*(1+1.5/w) by field_simp [hw0.ne'] <;> ring,
      Real.log_mul hw0.ne' (by positivity : 1+1.5/w≠0)]
    linarith
  have HH := div_le_div_of_nonneg_right hl hw0.le
  unfold realWidthIntegrand
  rw [add_div,add_div] at H
  rw [add_div] at HH
  have h1 : (1.5/w)/w=1.5/w^2 := by ring
  have h2 : (2/(w-1/2))/w=2/(w*(w-1/2)) := by ring
  rw [h1] at HH
  rw [h2] at H
  linarith

theorem realWidth_integral_identity (Q : ℝ) {B : ℝ} (hB : b≤B) :
    (∫ w in Icc b B, realWidthIntegrand Q w) =
      realWidthPrimitive Q B-realWidthPrimitive Q b := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hB]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro w hw
    rw [Set.uIcc_of_le hB] at hw
    exact realWidthPrimitive_deriv Q (by have hb : (1/2:ℝ)<b := by norm_num [b]; linarith [hw.1])
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hB]
    exact realWidth_integrable Q hB

-- Actual finite closed window: the old pointwise spectral and
-- finite integration owners now consume their genuine producers.
theorem actual_narrow_low_budget
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {B : ℝ} (hB : b≤B) :
    (∑ r ∈ closedCarrier χ hq hp B, mult χ hq hp r*spectralWeight (y χ hq hp r)) ≤
      0.402*realWidthBudget (Real.log (q:ℝ)) b+
      (1/Real.pi)*(realWidthPrimitive (Real.log (q:ℝ)) B-
        realWidthPrimitive (Real.log (q:ℝ)) b)+
      (1/2)*realWidthBudget (Real.log (q:ℝ)) B := by
  have hb : 1/2<b := by norm_num [b]
  have hB' := hb.trans_le hB
  have H := narrow_low_spectral_finite χ hq hp hGRH hB
    (closedCarrier χ hq hp B)
    (fun r hr => (mem_closedCarrier χ hq hp).mp hr)
    (realWidth_integrable (Real.log (q:ℝ)) hB)
    (fun w hw => actual_width_integral_cap χ hq hp hGRH (hb.trans_le hw.1))
  rw [realWidth_integral_identity (Real.log (q:ℝ)) hB] at H
  have h1 := widthMass_cap χ hq hp hGRH hb
  have h2 := widthMass_cap χ hq hp hGRH hB'
  unfold realWidthBudget
  linarith


-- Original high-height normalized count and its exact Abel primitive.
-- The -3 power boundary is essential: dropping the cancelling term
-- would introduce a spurious growing logarithmic charge.
def shiftedR (Q t : ℝ) := Q-Real.log (2*Real.pi)+Real.log t-1

def shiftedRate (Q t : ℝ) :=
    shiftedR Q t/Real.pi+t^(-(1/3:ℝ))*(0.54*shiftedR Q t+2.1)

def shiftedAbelPrimitive (Q t : ℝ) :=
    ((Real.log t)^2/2+(Q-Real.log (2*Real.pi)-1)*Real.log t)/Real.pi-
      3*t^(-(1/3:ℝ))*(0.54*(shiftedR Q t+3)+2.1)

private theorem shiftedAbelPrimitive_deriv (Q : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (shiftedAbelPrimitive Q) (shiftedRate Q t/t) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have hp := (hasDerivAt_id t).rpow_const (p:= -(1/3:ℝ)) (Or.inl ht.ne')
  have hmain := (((hl.pow 2).div_const 2).add
    (hl.const_mul (Q-Real.log (2*Real.pi)-1))).div_const Real.pi
  have hr := ((hl.const_add (Q-Real.log (2*Real.pi)-1)).add_const 3).const_mul 0.54
  have htail := (hp.mul (hr.add_const 2.1)).const_mul 3
  have hd := hmain.sub htail
  convert hd using 1
  · funext v
    unfold shiftedAbelPrimitive shiftedR
    ring
  · unfold shiftedRate shiftedR
    rw [show -(1/3:ℝ)-1= -(1/3:ℝ)-1 by rfl,Real.rpow_sub ht,Real.rpow_one]
    field_simp [ht.ne',Real.pi_ne_zero] <;> ring

private theorem shiftedRate_continuousOn (Q : ℝ) {A U : ℝ} (hA : 0<A) :
    ContinuousOn (fun t => shiftedRate Q t/t) (Icc A U) := by
  have hlog : ContinuousOn Real.log (Icc A U) :=
    fun t ht => (Real.continuousAt_log (hA.trans_le ht.1).ne').continuousWithinAt
  have hr : ContinuousOn (shiftedR Q) (Icc A U) :=
    (continuousOn_const.add hlog).sub continuousOn_const
  have hp : ContinuousOn (fun t : ℝ => t^(-(1/3:ℝ))) (Icc A U) :=
    fun t ht => ((hasDerivAt_id t).rpow_const (p:= -(1/3:ℝ))
      (Or.inl (hA.trans_le ht.1).ne')).continuousAt.continuousWithinAt
  unfold shiftedRate
  exact ContinuousOn.div
    ((hr.div_const Real.pi).add
      (hp.mul ((continuousOn_const.mul hr).add continuousOn_const)))
    continuousOn_id (fun t ht => (hA.trans_le ht.1).ne')

theorem shiftedAbel_integral (Q : ℝ) {A U : ℝ} (hA : 0<A) (hU : A≤U) :
    (∫ t in Icc A U, shiftedRate Q t/t) =
      shiftedAbelPrimitive Q U-shiftedAbelPrimitive Q A := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hU]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [Set.uIcc_of_le hU] at ht
    exact shiftedAbelPrimitive_deriv Q (hA.trans_le ht.1)
  · exact (shiftedRate_continuousOn Q hA).intervalIntegrable_of_Icc hU

-- Actual closed spectral sum and high-height count; the old clipped
-- identity consumes the actual count rate, not a BMOR premise.
theorem actual_narrow_high_evaluated
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {U : ℝ} (hU : 100000≤U) :
    (∑ r ∈ closedCarrier χ hq hp U, mult χ hq hp r*spectralWeight (y χ hq hp r)) ≤
      0.402*realWidthBudget (Real.log (q:ℝ)) b+
      (1/Real.pi)*(realWidthPrimitive (Real.log (q:ℝ)) 100000-
        realWidthPrimitive (Real.log (q:ℝ)) b)+
      shiftedRate (Real.log (q:ℝ)) U+
      shiftedAbelPrimitive (Real.log (q:ℝ)) U-
      shiftedAbelPrimitive (Real.log (q:ℝ)) 100000 := by
  let A : ℝ := 100000
  let Q := Real.log (q:ℝ)
  let S := closedCarrier χ hq hp U
  have hA : 0<A := by norm_num [A]
  have hU0 : 0<U := hA.trans_le hU
  have hb : 1/2<b := by norm_num [b]
  have hBA : b≤A := by norm_num [b,A]
  have H := narrow_hybrid_spectral_finite χ hq hp hGRH hBA hU S
    (fun r hr => (mem_closedCarrier χ hq hp).mp hr)
    (realWidth_integrable Q hBA)
    (fun w hw => actual_width_integral_cap χ hq hp hGRH (hb.trans_le hw.1))
  rw [realWidth_integral_identity Q hBA] at H
  have he : ∀ t∈Icc A U,
      cumulative S (y χ hq hp) (mult χ hq hp) t/t^2 ≤ shiftedRate Q t/t := by
    intro t ht
    have hh := actual_normalized_shifted_count_rpow χ hq hp hGRH ht.1
    rw [show cumulative S (y χ hq hp) (mult χ hq hp) t =
      closedCount (LZeros (LSeam_of hq hp)) t from cumulative_closedCarrier χ hq hp ht.2]
    have ht0 := hA.trans_le ht.1
    rw [show (closedCount (LZeros (LSeam_of hq hp)) t)/t^2 =
      (closedCount (LZeros (LSeam_of hq hp)) t/t)/t by ring]
    exact div_le_div_of_nonneg_right hh ht0.le
  have hi := setIntegral_mono_on
    (cumulative_integrable S (y χ hq hp) (mult χ hq hp) hA)
    ((shiftedRate_continuousOn Q hA).integrableOn_compact isCompact_Icc)
    measurableSet_Icc he
  rw [shiftedAbel_integral Q hA hU] at hi
  have hcount := actual_normalized_shifted_count_rpow χ hq hp hGRH hU
  have hend : cumulative S (y χ hq hp) (mult χ hq hp) U/U≤shiftedRate Q U := by
    rw [show cumulative S (y χ hq hp) (mult χ hq hp) U =
      closedCount (LZeros (LSeam_of hq hp)) U from cumulative_closedCarrier χ hq hp le_rfl]
    exact hcount
  have hlow := widthMass_cap χ hq hp hGRH hb
  unfold realWidthBudget
  dsimp [A,Q,S] at H hi hend
  linarith

-- Exact cancellation of the endpoint and integrated error. This is the
-- numerical scalar certificate's high-domain expression.
theorem shiftedAbel_endpoint (Q U : ℝ) :
    shiftedRate Q U+shiftedAbelPrimitive Q U =
      ((Real.log U)^2/2+(Q-Real.log (2*Real.pi))*Real.log U+
        Q-Real.log (2*Real.pi)-1)/Real.pi-
      U^(-(1/3:ℝ))*(2*(0.54*shiftedR Q U+2.1)+9*0.54) := by
  unfold shiftedRate shiftedAbelPrimitive shiftedR
  ring

-- Direct norm transport from the actual critical line and original
-- closed-height finset. The scalar budget remains to be kernelized.
theorem actual_narrow_complex_norm
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {x U : ℝ} (hx : 0<x) :
    ‖∑ r ∈ closedCarrier χ hq hp U,
      (zeroMultL χ r:ℂ)*((x:ℂ)^(r:ℂ)/(r:ℂ))‖ ≤
      Real.sqrt x*(∑ r ∈ closedCarrier χ hq hp U,
        mult χ hq hp r*spectralWeight (y χ hq hp r)) := by
  classical
  calc
    _ ≤ ∑ r ∈ closedCarrier χ hq hp U,
        ‖(zeroMultL χ r:ℂ)*((x:ℂ)^(r:ℂ)/(r:ℂ))‖ := norm_sum_le _ _
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hl := hGRH r r.2
      rw [norm_mul,norm_div,critical_line_power_norm hx hl,Complex.norm_natCast]
      have hn : ‖(r:ℂ)‖=Real.sqrt (1/4+(y χ hq hp r)^2) := by
        rw [Complex.norm_eq_sqrt_sq_add_sq,hl]
        unfold y
        rw [sq_abs]
        norm_num
      rw [hn]
      unfold mult spectralWeight
      ring


-- Exact scalar expressions consumed by check_grh_ep_bmor_free_height.py.
-- The primitive retains its original 1/pi receiver, not a second one.
def narrowLowBudget (Q U : ℝ) :=
    0.402*realWidthBudget Q b+
      (realWidthPrimitive Q U-realWidthPrimitive Q b)/Real.pi+
      (1/2)*realWidthBudget Q U

def narrowHighBudget (Q U : ℝ) :=
    0.402*realWidthBudget Q b+
      (realWidthPrimitive Q 100000-realWidthPrimitive Q b)/Real.pi+
      ((Real.log U)^2/2+(Q-Real.log (2*Real.pi))*Real.log U+
        Q-Real.log (2*Real.pi)-1-
        ((Real.log 100000)^2/2+
          (Q-Real.log (2*Real.pi)-1)*Real.log 100000))/Real.pi+
      3*0.022*(0.54*(Q-Real.log (2*Real.pi)+Real.log 100000+2)+2.1)

private theorem shiftedR_nonneg {q : ℕ} (hq : 1<q) {U : ℝ}
    (hU : 100000≤U) : 0≤shiftedR (Real.log (q:ℝ)) U := by
  have hqR : 1<(q:ℝ) := by exact_mod_cast hq
  have hqlog := Real.log_nonneg hqR.le
  have hp : Real.pi<4 := by linarith [Real.pi_lt_d2]
  have hlogpi : Real.log (2*Real.pi)≤Real.log 8 :=
    Real.log_le_log (by positivity) (by linarith)
  have hlogU : Real.log 32≤Real.log U :=
    Real.log_le_log (by norm_num) (by linarith)
  have h8 : Real.log (8:ℝ)=3*Real.log 2 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  have h32 : Real.log (32:ℝ)=5*Real.log 2 := by
    rw [show (32:ℝ)=2^5 by norm_num,Real.log_pow]; norm_num
  unfold shiftedR
  linarith [Real.log_two_gt_d9]

theorem actual_narrow_high_budget
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {U : ℝ} (hU : 100000≤U) :
    (∑ r ∈ closedCarrier χ hq hp U, mult χ hq hp r*spectralWeight (y χ hq hp r)) ≤
      narrowHighBudget (Real.log (q:ℝ)) U := by
  let Q := Real.log (q:ℝ)
  have h := actual_narrow_high_evaluated χ hq hp hGRH hU
  have hRU := shiftedR_nonneg hq hU
  have hRA := shiftedR_nonneg hq (U:=100000) le_rfl
  obtain ⟨hxU,_,_⟩ := shifted_height_cubic_address hU
  obtain ⟨_,hxA,_⟩ := shifted_height_cubic_address (T:=100000) le_rfl
  have hdrop : 0≤U^(-(1/3:ℝ))*(2*(0.54*shiftedR Q U+2.1)+9*0.54) := by
    apply mul_nonneg hxU.le
    dsimp [Q]
    linarith
  have hcoef : 0≤0.54*(shiftedR Q 100000+3)+2.1 := by dsimp [Q]; linarith
  have htail := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hxA (show (0:ℝ)≤3 by norm_num)) hcoef
  have he := shiftedAbel_endpoint Q U
  have hA : shiftedAbelPrimitive Q 100000 =
      ((Real.log 100000)^2/2+(Q-Real.log (2*Real.pi)-1)*Real.log 100000)/Real.pi-
      3*(100000:ℝ)^(-(1/3:ℝ))*(0.54*(shiftedR Q 100000+3)+2.1) := rfl
  dsimp [Q] at he hA htail hdrop
  unfold narrowHighBudget shiftedR at *
  linarith

-- Original closedHeightZeros, not the subtype view as an endpoint.
theorem actual_narrow_complex_norm_original
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {x U : ℝ} (hx : 0<x) :
    ‖∑ r ∈ closedHeightZeros (LZeros (LSeam_of hq hp)) U,
      (zeroMultL χ r:ℂ)*((x:ℂ)^r/r)‖ ≤
      Real.sqrt x*(∑ r ∈ closedCarrier χ hq hp U,
        mult χ hq hp r*spectralWeight (y χ hq hp r)) := by
  classical
  have he : (∑ r ∈ closedCarrier χ hq hp U,
      (zeroMultL χ r:ℂ)*((x:ℂ)^(r:ℂ)/(r:ℂ))) =
      ∑ r ∈ closedHeightZeros (LZeros (LSeam_of hq hp)) U,
        (zeroMultL χ r:ℂ)*((x:ℂ)^r/r) := by
    unfold closedCarrier
    rw [Finset.sum_map]
    simp [Finset.sum_attach]
  rw [← he]
  exact actual_narrow_complex_norm χ hq hp hGRH hx

-- Unified actual low/high estimate. The only remaining Lemma30 scalar
-- step is strict comparison to the original J(L,Q), already checked
-- externally on the full domain by the existing directed checker.
theorem actual_narrow_height_budget
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {x U : ℝ} (hx : 0<x) (hU : b≤U) :
    ‖∑ r ∈ closedHeightZeros (LZeros (LSeam_of hq hp)) U,
      (zeroMultL χ r:ℂ)*((x:ℂ)^r/r)‖ ≤
      Real.sqrt x*(if U≤100000 then narrowLowBudget (Real.log (q:ℝ)) U
        else narrowHighBudget (Real.log (q:ℝ)) U) := by
  refine (actual_narrow_complex_norm_original χ hq hp hGRH hx).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg x))
  by_cases h : U≤100000
  · rw [if_pos h]
    have hl := actual_narrow_low_budget χ hq hp hGRH hU
    unfold narrowLowBudget
    linarith
  · rw [if_neg h]
    exact actual_narrow_high_budget χ hq hp hGRH (le_of_lt (lt_of_not_ge h))

end Dashi.GRHEPNarrowSpectralExact
