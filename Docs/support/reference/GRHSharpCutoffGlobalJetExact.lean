import GRHSharpCutoffNormExact

/-! Global jets of the literal truncated-power cutoff, including endpoints.
The polynomial and transition moment owners are unchanged. The remaining
Bochner assembly is separate from the source differentiation. -/
noncomputable section
namespace Dashi.GRHSharpCutoffExact
open Filter Set MeasureTheory
open scoped Topology

def extendedStepD (t : ℝ) : ℝ :=
  30*rp 2 t - 60*rp 3 t + 30*rp 4 t -
    30*rp 2 (t-1) - 60*rp 3 (t-1) - 30*rp 4 (t-1)

def extendedStepDD (t : ℝ) : ℝ :=
  60*rp 1 t - 180*rp 2 t + 120*rp 3 t -
    60*rp 1 (t-1) - 180*rp 2 (t-1) - 120*rp 3 (t-1)

theorem extendedStep_hasDeriv (t : ℝ) :
    HasDerivAt extendedStep (extendedStepD t) t := by
  have h3 := rp_deriv 1 t
  have h4 := rp_deriv 2 t
  have h5 := rp_deriv 3 t
  have hs := (hasDerivAt_id t).sub_const (1:ℝ)
  have h3s := (rp_deriv 1 (t-1)).comp t hs
  have h4s := (rp_deriv 2 (t-1)).comp t hs
  have h5s := (rp_deriv 3 (t-1)).comp t hs
  have H := (((((h3.const_mul 10).sub (h4.const_mul 15)).add
    (h5.const_mul 6)).sub (h3s.const_mul 10)).sub
    (h4s.const_mul 15)).sub (h5s.const_mul 6)
  convert H using 1 <;> norm_num [extendedStep, extendedStepD, Function.comp_def] <;> ring

theorem extendedStepD_hasDeriv (t : ℝ) :
    HasDerivAt extendedStepD (extendedStepDD t) t := by
  have h2 := rp_deriv 0 t
  have h3 := rp_deriv 1 t
  have h4 := rp_deriv 2 t
  have hs := (hasDerivAt_id t).sub_const (1:ℝ)
  have h2s := (rp_deriv 0 (t-1)).comp t hs
  have h3s := (rp_deriv 1 (t-1)).comp t hs
  have h4s := (rp_deriv 2 (t-1)).comp t hs
  have H := (((((h2.const_mul 30).sub (h3.const_mul 60)).add
    (h4.const_mul 30)).sub (h2s.const_mul 30)).sub
    (h3s.const_mul 60)).sub (h4s.const_mul 30)
  convert H using 1 <;> norm_num [extendedStepD, extendedStepDD, Function.comp_def] <;> ring

theorem extendedStepD_left {t : ℝ} (h : t ≤ 0) : extendedStepD t = 0 := by
  have hs : t-1 ≤ 0 := by linarith
  simp [extendedStepD,rp,max_eq_right h,max_eq_right hs]

theorem extendedStepDD_left {t : ℝ} (h : t ≤ 0) : extendedStepDD t = 0 := by
  have hs : t-1 ≤ 0 := by linarith
  simp [extendedStepDD,rp,max_eq_right h,max_eq_right hs]

theorem extendedStepD_right {t : ℝ} (h : 1 ≤ t) : extendedStepD t = 0 := by
  have ht : 0 ≤ t := by linarith
  have hs : 0 ≤ t-1 := by linarith
  simp only [extendedStepD,rp,max_eq_left ht,max_eq_left hs]
  ring

theorem extendedStepDD_right {t : ℝ} (h : 1 ≤ t) : extendedStepDD t = 0 := by
  have ht : 0 ≤ t := by linarith
  have hs : 0 ≤ t-1 := by linarith
  simp only [extendedStepDD,rp,max_eq_left ht,max_eq_left hs]
  ring

theorem extendedStepD_middle {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    extendedStepD t = stepD t := by
  have hs : t-1 ≤ 0 := by linarith
  simp [extendedStepD,stepD,rp,max_eq_left h0,max_eq_right hs] <;> ring

theorem extendedStepDD_middle {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    extendedStepDD t = stepDD t := by
  have hs : t-1 ≤ 0 := by linarith
  simp [extendedStepDD,stepDD,rp,max_eq_left h0,max_eq_right hs] <;> ring

theorem extendedStepD_nonneg (t : ℝ) : 0 ≤ extendedStepD t := by
  by_cases h0 : t ≤ 0
  · rw [extendedStepD_left h0]
  · by_cases h1 : 1 ≤ t
    · rw [extendedStepD_right h1]
    · rw [extendedStepD_middle (by linarith) (by linarith)]
      exact stepD_nonneg t

theorem continuous_extendedStepD : Continuous extendedStepD := by
  have h : deriv extendedStep = extendedStepD :=
    funext (fun t => (extendedStep_hasDeriv t).deriv)
  rw [← h]
  exact extendedStep_contDiff.continuous_deriv (by norm_num)

theorem continuous_extendedStepDD : Continuous extendedStepDD := by
  have h : deriv extendedStep = extendedStepD :=
    funext (fun t => (extendedStep_hasDeriv t).deriv)
  have h' : deriv (deriv extendedStep) = extendedStepDD := by
    rw [h]
    exact funext (fun t => (extendedStepD_hasDeriv t).deriv)
  rw [← h']
  have H : ContDiff ℝ 1 (deriv extendedStep) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) extendedStep from extendedStep_contDiff)).2.2
  exact H.continuous_deriv_one

def transitionSlope (a h u : ℝ) : ℝ :=
  extendedStepD (transitionCoord a h u) * (Real.exp u/h)

def transitionCurve (a h u : ℝ) : ℝ :=
  extendedStepDD (transitionCoord a h u) * (Real.exp u/h)^2

def transitionSecond (a h u : ℝ) : ℝ :=
  transitionCurve a h u + transitionSlope a h u

theorem transition_hasDeriv (a h u : ℝ) :
    HasDerivAt (fun u => extendedStep (transitionCoord a h u))
      (transitionSlope a h u) u := by
  exact (extendedStep_hasDeriv (transitionCoord a h u)).comp u
    (((Real.hasDerivAt_exp u).sub_const a).div_const h)

theorem transitionSlope_hasDeriv (a h u : ℝ) :
    HasDerivAt (transitionSlope a h) (transitionSecond a h u) u := by
  have h1 := (extendedStepD_hasDeriv (transitionCoord a h u)).comp u
    (((Real.hasDerivAt_exp u).sub_const a).div_const h)
  have h2 := (Real.hasDerivAt_exp u).div_const h
  convert h1.mul h2 using 1 <;>
    simp [transitionSlope,transitionSecond,transitionCurve,Function.comp_def] <;> ring

theorem transitionSlope_nonneg {a h : ℝ} (hh : 0 < h) (u : ℝ) :
    0 ≤ transitionSlope a h u :=
  mul_nonneg (extendedStepD_nonneg _) (div_nonneg (Real.exp_pos _).le hh.le)

theorem transitionCoord_bounds {a h u : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hu : u ∈ Icc (Real.log a) (Real.log (a+h))) :
    0 ≤ transitionCoord a h u ∧ transitionCoord a h u ≤ 1 := by
  have hv : a ≤ Real.exp u := (Real.log_le_iff_le_exp ha).mp hu.1
  have hw : Real.exp u ≤ a+h := (Real.le_log_iff_exp_le (by linarith : 0 < a+h)).mp hu.2
  unfold transitionCoord
  exact ⟨div_nonneg (by linarith) hh.le,(div_le_iff₀ hh).2 (by linarith)⟩

theorem transitionSlope_support {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    Function.support (transitionSlope a h) ⊆ Ioc (Real.log a) (Real.log (a+h)) := by
  intro u hu
  have hl : Real.log a < u := by
    by_contra H
    push_neg at H
    have he := (Real.le_log_iff_exp_le ha).mp H
    have ht : transitionCoord a h u ≤ 0 := by
      unfold transitionCoord
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
    exact hu (by simp [transitionSlope,extendedStepD_left ht])
  have hr : u ≤ Real.log (a+h) := by
    by_contra H
    push_neg at H
    have he := (Real.log_le_iff_le_exp (by linarith : 0 < a+h)).mp H.le
    have ht : 1 ≤ transitionCoord a h u := by
      unfold transitionCoord
      apply (le_div_iff₀ hh).2
      linarith
    exact hu (by simp [transitionSlope,extendedStepD_right ht])
  exact ⟨hl,hr⟩

theorem transitionCurve_support {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    Function.support (transitionCurve a h) ⊆ Ioc (Real.log a) (Real.log (a+h)) := by
  intro u hu
  have hl : Real.log a < u := by
    by_contra H
    push_neg at H
    have he := (Real.le_log_iff_exp_le ha).mp H
    have ht : transitionCoord a h u ≤ 0 := by
      unfold transitionCoord
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
    exact hu (by simp [transitionCurve,extendedStepDD_left ht])
  have hr : u ≤ Real.log (a+h) := by
    by_contra H
    push_neg at H
    have he := (Real.log_le_iff_le_exp (by linarith : 0 < a+h)).mp H.le
    have ht : 1 ≤ transitionCoord a h u := by
      unfold transitionCoord
      apply (le_div_iff₀ hh).2
      linarith
    exact hu (by simp [transitionCurve,extendedStepDD_right ht])
  exact ⟨hl,hr⟩

theorem global_transition_slope_mass {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    (∫ u, transitionSlope a h u) = 1 := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (transitionSlope_support ha hh)]
  rw [← transition_slope_mass ha hh]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (Real.log_le_log ha (by linarith : a ≤ a+h))] at hu
  have ht := transitionCoord_bounds ha hh hu
  simp only [transitionSlope,extendedStepD_middle ht.1 ht.2]

theorem global_transition_curve_mass {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    (∫ u, |transitionCurve a h u|) = (a/h)*(15/4)+15/8 := by
  have hsupport : Function.support (fun u => |transitionCurve a h u|) ⊆
      Ioc (Real.log a) (Real.log (a+h)) := by
    intro u hu
    apply transitionCurve_support ha hh
    intro hz
    exact hu (by simp [hz])
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupport,
    ← transition_weighted_curvature ha hh]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (Real.log_le_log ha (by linarith : a ≤ a+h))] at hu
  have ht := transitionCoord_bounds ha hh hu
  rw [transitionCurve,extendedStepDD_middle ht.1 ht.2,abs_mul,
    abs_of_nonneg (sq_nonneg _)]

-- Same log-weight difference as the existing realWeight, with no extra
-- boundary term, since both globally defined jets vanish at the endpoints.
def logWeight (x h u : ℝ) : ℝ := realWeight x h (Real.exp u)
def logWeightD (x h u : ℝ) : ℝ := transitionSlope 1 1 u - transitionSlope x h u
def logWeightDD (x h u : ℝ) : ℝ := transitionSecond 1 1 u - transitionSecond x h u

theorem logWeight_hasDeriv {x h : ℝ} (hx : 2 ≤ x) (hh : 0 < h) (u : ℝ) :
    HasDerivAt (logWeight x h) (logWeightD x h u) u := by
  have H := (transition_hasDeriv 1 1 u).sub (transition_hasDeriv x h u)
  apply H.congr_of_eventuallyEq
  exact Eventually.of_forall (fun v => by
    simp only [logWeight,realWeight_sub hx hh,transitionCoord,div_one,Pi.sub_apply])

theorem logWeightD_hasDeriv (x h u : ℝ) :
    HasDerivAt (logWeightD x h) (logWeightDD x h u) u :=
  (transitionSlope_hasDeriv 1 1 u).sub (transitionSlope_hasDeriv x h u)

def cutoffRealD (x h u : ℝ) : ℝ :=
  Real.exp (u/2)*(logWeight x h u/2+logWeightD x h u)
def cutoffRealDD (x h u : ℝ) : ℝ :=
  Real.exp (u/2)*(logWeight x h u/4+logWeightD x h u+logWeightDD x h u)

theorem cutoff_hasDeriv {x h : ℝ} (hx : 2 ≤ x) (hh : 0 < h) (u : ℝ) :
    HasDerivAt (cutoffTest x h) (cutoffRealD x h u : ℂ) u := by
  have he := (Real.hasDerivAt_exp (u/2)).comp u ((hasDerivAt_id u).div_const 2)
  have H := (he.mul (logWeight_hasDeriv hx hh u)).ofReal_comp
  convert H using 1 <;> simp [cutoffTest,cutoffRealD,logWeight,Function.comp_def] <;> ring

theorem cutoffD_hasDeriv {x h : ℝ} (hx : 2 ≤ x) (hh : 0 < h) (u : ℝ) :
    HasDerivAt (deriv (cutoffTest x h)) (cutoffRealDD x h u : ℂ) u := by
  have he := (Real.hasDerivAt_exp (u/2)).comp u ((hasDerivAt_id u).div_const 2)
  have H := (he.mul (((logWeight_hasDeriv hx hh u).div_const 2).add
    (logWeightD_hasDeriv x h u))).ofReal_comp
  have hfun : deriv (cutoffTest x h) = fun v => (cutoffRealD x h v : ℂ) :=
    funext (fun v => (cutoff_hasDeriv hx hh v).deriv)
  rw [hfun]
  convert H using 1 <;> simp [cutoffRealD,cutoffRealDD,Function.comp_def] <;> ring

end Dashi.GRHSharpCutoffExact
