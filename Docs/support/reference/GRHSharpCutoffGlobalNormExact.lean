import GRHSharpCutoffGlobalJetExact

/-! Whole-line norm comparison for the actual complex cutoff. The oriented
slope and curvature coordinates are retained until the norm bound; compare
the PolySign anchored/detail and joint-boundary history (PR #1567).
No extra smoothness or GRH hypothesis is introduced. -/
noncomputable section
namespace Dashi.GRHSharpCutoffExact
open MeasureTheory Set Filter

theorem integrable_of_continuous_Ioc_support {f : ℝ → ℝ} {a b : ℝ}
    (hc : Continuous f) (hs : Function.support f ⊆ Ioc a b) :
    Integrable f := by
  have hk : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal (hs.trans Ioc_subset_Icc_self) isClosed_Icc)
  exact hc.integrable_of_hasCompactSupport hk

theorem transitionSlope_integrable {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    Integrable (transitionSlope a h) := by
  apply integrable_of_continuous_Ioc_support
  · exact (continuous_extendedStepD.comp
      (show Continuous (transitionCoord a h) by unfold transitionCoord; fun_prop)).mul
      (show Continuous (fun u : ℝ => Real.exp u/h) by fun_prop)
  · exact transitionSlope_support ha hh

theorem transitionAbsCurve_integrable {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    Integrable (fun u => |transitionCurve a h u|) := by
  apply integrable_of_continuous_Ioc_support
  · exact ((continuous_extendedStepDD.comp
      (show Continuous (transitionCoord a h) by unfold transitionCoord; fun_prop)).mul
      (show Continuous (fun u : ℝ => (Real.exp u/h)^2) by fun_prop)).abs
  · intro u hu
    apply transitionCurve_support ha hh
    intro hz
    exact hu (by simp [hz])

def slopeBudget (x h u : ℝ) : ℝ :=
  transitionSlope 1 1 u + transitionSlope x h u

def curveBudget (x h u : ℝ) : ℝ :=
  |transitionCurve 1 1 u| + |transitionCurve x h u|

theorem slopeBudget_nonneg {x h : ℝ} (hh : 0 < h) (u : ℝ) :
    0 ≤ slopeBudget x h u :=
  add_nonneg (transitionSlope_nonneg (by norm_num) _) (transitionSlope_nonneg hh _)

theorem curveBudget_nonneg (x h u : ℝ) : 0 ≤ curveBudget x h u :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem slopeBudget_integrable {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    Integrable (slopeBudget x h) :=
  (transitionSlope_integrable (by norm_num) (by norm_num)).add
    (transitionSlope_integrable hx hh)

theorem curveBudget_integrable {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    Integrable (curveBudget x h) :=
  (transitionAbsCurve_integrable (by norm_num) (by norm_num)).add
    (transitionAbsCurve_integrable hx hh)

theorem slopeBudget_mass {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    (∫ u, slopeBudget x h u) = 2 := by
  unfold slopeBudget
  rw [integral_add (transitionSlope_integrable (by norm_num) (by norm_num))
    (transitionSlope_integrable hx hh),
    global_transition_slope_mass (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1),
    global_transition_slope_mass hx hh]
  norm_num

theorem curveBudget_mass {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    (∫ u, curveBudget x h u) = (15/4)*(2+x/h) := by
  unfold curveBudget
  rw [integral_add (transitionAbsCurve_integrable (by norm_num) (by norm_num))
    (transitionAbsCurve_integrable hx hh),
    global_transition_curve_mass (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1),
    global_transition_curve_mass hx hh]
  ring

theorem logWeightD_abs_le {x h : ℝ} (hh : 0 < h) (u : ℝ) :
    |logWeightD x h u| ≤ slopeBudget x h u := by
  unfold logWeightD slopeBudget
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg (transitionSlope_nonneg (by norm_num : (0:ℝ)<1) u),
      abs_of_nonneg (transitionSlope_nonneg hh u)])

theorem logWeightDD_abs_le {x h : ℝ} (hh : 0 < h) (u : ℝ) :
    |logWeightDD x h u| ≤ slopeBudget x h u + curveBudget x h u := by
  unfold logWeightDD transitionSecond
  have h := abs_sub (transitionCurve 1 1 u + transitionSlope 1 1 u)
    (transitionCurve x h u + transitionSlope x h u)
  have h0 := abs_add (transitionCurve 1 1 u) (transitionSlope 1 1 u)
  have h1 := abs_add (transitionCurve x h u) (transitionSlope x h u)
  rw [abs_of_nonneg (transitionSlope_nonneg (by norm_num : (0:ℝ)<1) u)] at h0
  rw [abs_of_nonneg (transitionSlope_nonneg hh u)] at h1
  unfold slopeBudget curveBudget
  linarith

theorem exp_half_at_most {X u : ℝ} (hX : 0 < X) (hu : u ≤ Real.log X) :
    Real.exp (u/2) ≤ Real.sqrt X := by
  have h := Real.exp_le_exp.mpr (show u/2 ≤ Real.log X/2 by linarith)
  rw [← Real.log_sqrt hX.le, Real.exp_log (Real.sqrt_pos.2 hX)] at h
  exact h

-- Both oriented transitions share the same upper support edge. This
-- lemma is valid also beyond that edge, because the majorants vanish.
theorem transition_budgets_weighted {x h : ℝ} (hx : 2 ≤ x) (hh : 0 < h)
    (u : ℝ) :
    Real.exp (u/2)*slopeBudget x h u ≤ Real.sqrt (x+h)*slopeBudget x h u ∧
    Real.exp (u/2)*curveBudget x h u ≤ Real.sqrt (x+h)*curveBudget x h u := by
  have hx0 : 0 < x := by linarith
  have hX : 0 < x+h := by linarith
  by_cases hu : u ≤ Real.log (x+h)
  · have he := exp_half_at_most hX hu
    exact ⟨mul_le_mul_of_nonneg_right he (slopeBudget_nonneg hh u),
      mul_le_mul_of_nonneg_right he (curveBudget_nonneg x h u)⟩
  · have h2 : Real.log (1+1:ℝ) ≤ Real.log (x+h) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hs0 : transitionSlope 1 1 u = 0 := by
      by_contra H
      exact hu ((transitionSlope_support (by norm_num) (by norm_num)
        (show u ∈ Function.support (transitionSlope 1 1) from H)).2.trans h2)
    have hs1 : transitionSlope x h u = 0 := by
      by_contra H
      exact hu (transitionSlope_support hx0 hh
        (show u ∈ Function.support (transitionSlope x h) from H)).2
    have hc0 : transitionCurve 1 1 u = 0 := by
      by_contra H
      exact hu ((transitionCurve_support (by norm_num) (by norm_num)
        (show u ∈ Function.support (transitionCurve 1 1) from H)).2.trans h2)
    have hc1 : transitionCurve x h u = 0 := by
      by_contra H
      exact hu (transitionCurve_support hx0 hh
        (show u ∈ Function.support (transitionCurve x h) from H)).2
    simp [slopeBudget,curveBudget,hs0,hs1,hc0,hc1]

theorem cutoff_norm_eq_weight (x h u : ℝ) :
    ‖cutoffTest x h u‖ = Real.exp (u/2)*logWeight x h u := by
  unfold cutoffTest logWeight
  rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (realWeight_nonneg _ _ _))]

theorem cutoffD_pointwise_budget {x h : ℝ} (hx : 2 ≤ x) (hh : 0 < h) (u : ℝ) :
    ‖deriv (cutoffTest x h) u‖ ≤
      (1/2:ℝ)*‖cutoffTest x h u‖ + Real.sqrt (x+h)*slopeBudget x h u := by
  rw [(cutoff_hasDeriv hx hh u).deriv,Complex.norm_real,Real.norm_eq_abs,
    cutoffRealD,abs_mul,abs_of_nonneg (Real.exp_pos _).le,cutoff_norm_eq_weight]
  have hw : 0 ≤ logWeight x h u := realWeight_nonneg _ _ _
  have ha := abs_add (logWeight x h u/2) (logWeightD x h u)
  rw [abs_of_nonneg (div_nonneg hw (by norm_num))] at ha
  have h := mul_le_mul_of_nonneg_left (ha.trans
    (add_le_add_left (logWeightD_abs_le hh u) _)) (Real.exp_pos (u/2)).le
  have he := (transition_budgets_weighted hx hh u).1
  linarith [show Real.exp (u/2)*(logWeight x h u/2+slopeBudget x h u) =
    (1/2:ℝ)*(Real.exp (u/2)*logWeight x h u)+Real.exp (u/2)*slopeBudget x h u by ring]

theorem cutoffDD_pointwise_budget {x h : ℝ} (hx : 2 ≤ x) (hh : 0 < h) (u : ℝ) :
    ‖deriv (deriv (cutoffTest x h)) u‖ ≤
      (1/4:ℝ)*‖cutoffTest x h u‖ +
      (2*Real.sqrt (x+h))*slopeBudget x h u + Real.sqrt (x+h)*curveBudget x h u := by
  rw [(cutoffD_hasDeriv hx hh u).deriv,Complex.norm_real,Real.norm_eq_abs,
    cutoffRealDD,abs_mul,abs_of_nonneg (Real.exp_pos _).le,cutoff_norm_eq_weight]
  have hw : 0 ≤ logWeight x h u := realWeight_nonneg _ _ _
  have ha := abs_add (logWeight x h u/4+logWeightD x h u) (logWeightDD x h u)
  have hb := abs_add (logWeight x h u/4) (logWeightD x h u)
  rw [abs_of_nonneg (div_nonneg hw (by norm_num))] at hb
  have h := mul_le_mul_of_nonneg_left
    (ha.trans (add_le_add (hb.trans (add_le_add_left (logWeightD_abs_le hh u) _))
      (logWeightDD_abs_le hh u))) (Real.exp_pos (u/2)).le
  have he := transition_budgets_weighted hx hh u
  linarith [show Real.exp (u/2)*(logWeight x h u/4+slopeBudget x h u+
    (slopeBudget x h u+curveBudget x h u)) =
    (1/4:ℝ)*(Real.exp (u/2)*logWeight x h u)+
    2*(Real.exp (u/2)*slopeBudget x h u)+Real.exp (u/2)*curveBudget x h u by ring,
    show 2*Real.sqrt (x+h)*slopeBudget x h u =
      2*(Real.sqrt (x+h)*slopeBudget x h u) by ring]

theorem cutoff_global_norms {x h : ℝ} (hx : 2 ≤ x) (hh : 0 < h) :
    (∫ u, ‖deriv (cutoffTest x h) u‖) ≤ 3*Real.sqrt (x+h) ∧
    (∫ u, ‖deriv (deriv (cutoffTest x h)) u‖) ≤
      Real.sqrt (x+h)*(9/2+(15/4)*(2+x/h)) := by
  have hx0 : 0 < x := by linarith
  have hX : 0 < x+h := by linarith
  have hk := cutoffTest_contDiff x h
  have hc := cutoffTest_compact hh hX
  have hk0 := (hk.continuous.integrable_of_hasCompactSupport hc).norm
  have hk1 := ((hk.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hc.deriv).norm
  have hd : ContDiff ℝ 1 (deriv (cutoffTest x h)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) (cutoffTest x h) from hk)).2.2
  have hk2 := (hd.continuous_deriv_one.integrable_of_hasCompactSupport hc.deriv.deriv).norm
  have hs := slopeBudget_integrable hx0 hh
  have hcur := curveBudget_integrable hx0 hh
  have hzero := cutoff_L1 hx hh
  let M := Real.sqrt (x+h)
  constructor
  · have hmajor := integral_mono hk1
      ((hk0.const_mul (1/2:ℝ)).add (hs.const_mul M))
      (fun u => cutoffD_pointwise_budget hx hh u)
    rw [integral_add (hk0.const_mul (1/2:ℝ)) (hs.const_mul M),
      integral_const_mul,integral_const_mul,slopeBudget_mass hx0 hh] at hmajor
    dsimp [M] at hmajor
    linarith
  · have hmajor := integral_mono hk2
      (((hk0.const_mul (1/4:ℝ)).add (hs.const_mul (2*M))).add (hcur.const_mul M))
      (fun u => cutoffDD_pointwise_budget hx hh u)
    rw [integral_add ((hk0.const_mul (1/4:ℝ)).add (hs.const_mul (2*M))) (hcur.const_mul M),
      integral_add (hk0.const_mul (1/4:ℝ)) (hs.const_mul (2*M)),
      integral_const_mul,integral_const_mul,integral_const_mul,
      slopeBudget_mass hx0 hh,curveBudget_mass hx0 hh] at hmajor
    dsimp [M] at hmajor
    calc
      _ ≤ (1/4:ℝ)*(∫ u, ‖cutoffTest x h u‖)+
          2*Real.sqrt (x+h)*2+Real.sqrt (x+h)*((15/4)*(2+x/h)) := hmajor
      _ ≤ (1/4:ℝ)*(2*Real.sqrt (x+h))+
          2*Real.sqrt (x+h)*2+Real.sqrt (x+h)*((15/4)*(2+x/h)) := by linarith
      _ = _ := by ring

theorem cutoff_global_scaled_norms {x h : ℝ} (hx : 2 ≤ x)
    (hhlo : Real.sqrt x ≤ h) (hhhi : h ≤ x) :
    (∫ u, ‖cutoffTest x h u‖) ≤ 3*Real.sqrt x ∧
    (∫ u, ‖deriv (cutoffTest x h) u‖) ≤ 5*Real.sqrt x ∧
    (∫ u, ‖deriv (deriv (cutoffTest x h)) u‖) ≤ 30*x := by
  have hh : 0 < h := (Real.sqrt_pos.2 (by linarith : 0 < x)).trans_le hhlo
  obtain ⟨h0,h1,h2⟩ := cutoff_scale_bounds hx hhlo hhhi
  obtain ⟨hd,hdd⟩ := cutoff_global_norms hx hh
  exact ⟨(cutoff_L1 hx hh).trans h0, hd.trans h1,hdd.trans h2⟩

end Dashi.GRHSharpCutoffExact
