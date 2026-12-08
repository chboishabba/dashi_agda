import Zeta23.Analytic.RectangleLogDeriv
import Mathlib.Tactic

/-! Sharp (unsmoothed) Perron kernel: direct use of the original
zeta23/PNT+ rectangle and one-pole residue calculus. The exponent is
a = log y. No Dirichlet-series or zero-count hypotheses enter this
scalar step. Original upstream authorship/Apache-2.0 retained.
Source candidate; kernel elaboration not yet performed. -/

noncomputable section
namespace Dashi.GRHEPPerronKernelExact
open Complex Real Set Filter Topology Asymptotics
open scoped Interval

def point (c t : ℝ) : ℂ := (c : ℂ) + (t : ℂ) * I
def kernel (a : ℝ) (s : ℂ) : ℂ := Complex.exp ((a : ℂ) * s) / s
def perron (a c T : ℝ) : ℂ := VIntegral' (kernel a) c (-T) T

@[simp] theorem point_re (c t : ℝ) : (point c t).re = c := by
  simp [point]
@[simp] theorem point_im (c t : ℝ) : (point c t).im = t := by
  simp [point]

theorem kernel_diff (a : ℝ) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (kernel a) s := by
  unfold kernel
  fun_prop

theorem kernel_holo (a : ℝ) :
    HolomorphicOn (kernel a) ({0}ᶜ : Set ℂ) := by
  intro s hs
  exact (kernel_diff a (by simpa using hs)).differentiableWithinAt

theorem kernel_near_origin (a : ℝ) :
    (kernel a - (fun s : ℂ => (1 : ℂ) / (s - 0))) =O[𝓝[≠] (0:ℂ)]
      (1 : ℂ → ℂ) := by
  let g : ℂ → ℂ := fun s => Complex.exp ((a : ℂ) * s)
  have hd : DifferentiableAt ℂ g 0 := by
    dsimp [g]
    fun_prop
  have h := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hl : Tendsto (fun s : ℂ => (g s - 1) / s) (𝓝[≠] (0:ℂ))
      (𝓝 (deriv g 0)) := by
    simpa [slope_fun_def_field, g] using h
  have he : (fun s : ℂ => (g s - 1) / s) =
      kernel a - (fun s : ℂ => (1 : ℂ) / (s - 0)) := by
    funext s
    simp [kernel, g, sub_div]
  rw [← he]
  exact hl.isBigO_one ℂ

theorem rectangle_left (a : ℝ) {l c T : ℝ}
    (hl : l < 0) (hc : 0 < c) (hT : 0 < T) :
    RectangleIntegral' (kernel a) (point l (-T)) (point c T) = 1 := by
  apply ResidueTheoremOnRectangleWithSimplePole'
    (p := (0:ℂ)) (A := (1:ℂ))
  · simpa using hl.le.trans hc.le
  · simp only [point_im]; linarith
  · rw [rectangle_mem_nhds_iff]
    simp [point, uIoo_of_le (hl.le.trans hc.le),
      uIoo_of_le (show -T ≤ T by linarith), hl, hc, hT]
  · apply (kernel_holo a).mono
    intro s hs
    simpa using hs.2
  · exact kernel_near_origin a

theorem rectangle_right (a : ℝ) {c r T : ℝ}
    (hc : 0 < c) (hcr : c ≤ r) :
    RectangleIntegral' (kernel a) (point c (-T)) (point r T) = 0 := by
  have hsub : Rectangle (point c (-T)) (point r T) ⊆ ({0}ᶜ : Set ℂ) := by
    intro s hs
    have h : c ≤ s.re := by
      simpa [Rectangle, uIcc_of_le hcr] using hs.1.1
    intro hzero
    have hz : s = 0 := by simpa using hzero
    rw [hz, Complex.zero_re] at h
    linarith
  have h := (kernel_holo a).vanishesOnRectangle hsub
  change (1 / (2 * (Real.pi:ℂ) * I)) •
    RectangleIntegral (kernel a) (point c (-T)) (point r T) = 0
  rw [h, smul_zero]

theorem rectangle_edges (a l r T : ℝ) :
    RectangleIntegral' (kernel a) (point l (-T)) (point r T) =
    HIntegral' (kernel a) l r (-T) - HIntegral' (kernel a) l r T +
      perron a r T - perron a l T := by
  simp [RectangleIntegral', RectangleIntegral, HIntegral', perron,
    VIntegral', smul_add, smul_sub]

theorem left_displacement (a : ℝ) {l c T : ℝ}
    (hl : l < 0) (hc : 0 < c) (hT : 0 < T) :
    perron a c T - 1 = perron a l T -
      HIntegral' (kernel a) l c (-T) + HIntegral' (kernel a) l c T := by
  have h := rectangle_left a hl hc hT
  rw [rectangle_edges] at h
  linear_combination h

theorem right_displacement (a : ℝ) {c r T : ℝ}
    (hc : 0 < c) (hcr : c ≤ r) :
    perron a c T = perron a r T +
      HIntegral' (kernel a) c r (-T) - HIntegral' (kernel a) c r T := by
  have h := rectangle_right a hc hcr (T := T)
  rw [rectangle_edges] at h
  linear_combination -h

theorem kernel_norm (a c t : ℝ) :
    ‖kernel a (point c t)‖ = Real.exp (a*c) / ‖point c t‖ := by
  rw [kernel, norm_div, Complex.norm_exp]
  simp [Complex.mul_re]

theorem horizontal_point_bound (a c t : ℝ) (ht : t ≠ 0) :
    ‖kernel a (point c t)‖ ≤ Real.exp (a*c) / |t| := by
  rw [kernel_norm]
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr ht)
  simpa using Complex.abs_im_le_norm (point c t)

theorem vertical_point_bound (a c t : ℝ) (hc : c ≠ 0) :
    ‖kernel a (point c t)‖ ≤ Real.exp (a*c) / |c| := by
  rw [kernel_norm]
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr hc)
  simpa using Complex.abs_re_le_norm (point c t)


-- Use the original normalized contour integrals, including their factor I.
private theorem norm_factor :
    ‖(1 / (2 * (Real.pi:ℂ) * I) : ℂ)‖ = 1 / (2 * Real.pi) := by
  simp [norm_div, norm_mul, Complex.norm_real, abs_of_pos Real.pi_pos]

theorem vertical_bound (a c T : ℝ) (hc : c ≠ 0) (hT : 0 < T) :
    ‖perron a c T‖ ≤ T * Real.exp (a*c) / (Real.pi * |c|) := by
  unfold perron VIntegral' VIntegral
  rw [norm_smul, norm_smul, norm_factor, Complex.norm_I, one_mul]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => kernel a (point c t))
    (a := -T) (b := T) (C := Real.exp (a*c) / |c|)
    (fun t _ => vertical_point_bound a c t hc)
  have h' := mul_le_mul_of_nonneg_left h
    (show 0 ≤ 1 / (2 * Real.pi) by positivity)
  have ht : |T - -T| = 2*T := by
    rw [abs_of_nonneg (by linarith)]
    ring
  rw [ht] at h'
  convert h' using 1
  ring

private theorem exp_integral (a l r : ℝ) (ha : a ≠ 0) :
    (∫ s in l..r, Real.exp (a*s)) =
      (Real.exp (a*r) - Real.exp (a*l))/a := by
  have h (s : ℝ) :
      HasDerivAt (fun t : ℝ => Real.exp (a*t)/a) (Real.exp (a*s)) s := by
    have hd := ((Real.hasDerivAt_exp (a*s)).comp s
      ((hasDerivAt_id s).const_mul a)).div_const a
    convert hd using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => h s) (by fun_prop)]
  ring

theorem horizontal_bound (a l r t : ℝ) (ha : a ≠ 0) (ht : t ≠ 0)
    (hlr : l ≤ r) :
    ‖HIntegral' (kernel a) l r t‖ ≤
      ((Real.exp (a*r) - Real.exp (a*l))/a) / (2*Real.pi*|t|) := by
  have hcont : Continuous (fun s : ℝ => kernel a (point s t)) := by
    unfold kernel point
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro s hz
    have hi := congrArg Complex.im hz
    simp at hi
    exact ht hi
  have hm : Continuous (fun s : ℝ => Real.exp (a*s)/|t|) := by
    fun_prop
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (f := fun s : ℝ => kernel a (point s t)) (μ := MeasureTheory.volume) hlr
  have hmaj := intervalIntegral.integral_mono_on hlr
    hcont.norm.intervalIntegrable hm.intervalIntegrable
    (fun s _ => horizontal_point_bound a s t ht)
  rw [intervalIntegral.integral_div, exp_integral a l r ha] at hmaj
  unfold HIntegral' HIntegral
  rw [norm_smul, norm_factor]
  have h := mul_le_mul_of_nonneg_left (hnorm.trans hmaj)
    (show 0 ≤ 1/(2*Real.pi) by positivity)
  convert h using 1
  ring

-- Exact half weight at zero log argument, from the upstream primitive.
theorem half_weight_formula (c T : ℝ) (hc : c ≠ 0) :
    perron 0 c T = ((Real.arctan (T/c)/Real.pi : ℝ) : ℂ) := by
  have he : kernel 0 = fun s : ℂ => 1/s := by
    funext s
    simp [kernel]
  rw [perron, he]
  unfold VIntegral' VIntegral
  rw [integral_const_div_re_add_self hc]
  push_cast
  simp [Real.arctan_neg, smul_eq_mul, div_neg]
  field_simp [Real.pi_ne_zero]
  <;> ring


-- Eliminate the remote edge by an explicit Archimedean choice rather
-- than a convergence hypothesis or a supplied contour error.
private theorem remove_reciprocal_error {X B D : ℝ} (hD : 0 ≤ D)
    (h : ∀ R : ℝ, 0 < R → X ≤ B + D/R) : X ≤ B := by
  by_contra! hn
  let R := (D+1)/(X-B)
  have hR : 0 < R := by dsimp [R]; positivity
  have hh := h R hR
  have hmul : (X-B)*R ≤ D := by
    apply (le_div_iff₀ hR).mp
    linarith
  have he : (X-B)*R = D+1 := by
    dsimp [R]
    field_simp
  linarith

private theorem left_horizontal_cap (a l c t : ℝ) (ha : 0 < a)
    (ht : t ≠ 0) (hlc : l ≤ c) :
    ‖HIntegral' (kernel a) l c t‖ ≤
      Real.exp (a*c)/(2*Real.pi*|t|*a) := by
  apply (horizontal_bound a l c t ha.ne' ht hlc).trans
  have hd : 0 < 2*Real.pi*|t| := by positivity
  have he := div_le_div_of_nonneg_right
    (show Real.exp (a*c)-Real.exp (a*l) ≤ Real.exp (a*c) by
      linarith [Real.exp_pos (a*l)]) ha.le
  have hh := div_le_div_of_nonneg_right he hd.le
  convert hh using 1
  ring

private theorem right_horizontal_cap (a c r t : ℝ) (ha : a < 0)
    (ht : t ≠ 0) (hcr : c ≤ r) :
    ‖HIntegral' (kernel a) c r t‖ ≤
      Real.exp (a*c)/(2*Real.pi*|t|*(-a)) := by
  apply (horizontal_bound a c r t ha.ne ht hcr).trans
  have hd : 0 < 2*Real.pi*|t| := by positivity
  have he : (Real.exp (a*r)-Real.exp (a*c))/a ≤ Real.exp (a*c)/(-a) := by
    rw [show (Real.exp (a*r)-Real.exp (a*c))/a =
      (Real.exp (a*c)-Real.exp (a*r))/(-a) by ring]
    exact div_le_div_of_nonneg_right
      (by linarith [Real.exp_pos (a*r)]) (by linarith)
  have hh := div_le_div_of_nonneg_right he hd.le
  convert hh using 1
  ring

theorem positive_log_error (a c T : ℝ) (ha : 0 < a)
    (hc : 0 < c) (hT : 0 < T) :
    ‖perron a c T-1‖ ≤ Real.exp (a*c)/(Real.pi*T*a) := by
  apply remove_reciprocal_error (D := T/Real.pi) (by positivity)
  intro R hR
  have hl : -R < 0 := by linarith
  have hlc : -R ≤ c := by linarith
  have hv := vertical_bound a (-R) T (neg_ne_zero.mpr hR.ne') hT
  rw [abs_neg, abs_of_pos hR] at hv
  have hx : Real.exp (a*(-R)) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hvr : ‖perron a (-R) T‖ ≤ (T/Real.pi)/R := by
    apply hv.trans
    calc
      T*Real.exp (a*(-R))/(Real.pi*R) ≤ T*1/(Real.pi*R) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx hT.le) (by positivity)
      _ = (T/Real.pi)/R := by ring
  have hb := left_horizontal_cap a (-R) c (-T) ha
    (neg_ne_zero.mpr hT.ne') hlc
  have ht := left_horizontal_cap a (-R) c T ha hT.ne' hlc
  rw [abs_neg, abs_of_pos hT] at hb
  rw [abs_of_pos hT] at ht
  rw [left_displacement a hl hc hT]
  have hh := (norm_add_le (perron a (-R) T -
      HIntegral' (kernel a) (-R) c (-T)) _).trans
    (add_le_add_right (norm_sub_le _ _) _)
  calc
    _ ≤ ‖perron a (-R) T‖ + ‖HIntegral' (kernel a) (-R) c (-T)‖ +
        ‖HIntegral' (kernel a) (-R) c T‖ := hh
    _ ≤ (T/Real.pi)/R + Real.exp (a*c)/(2*Real.pi*T*a) +
        Real.exp (a*c)/(2*Real.pi*T*a) := add_le_add (add_le_add hvr hb) ht
    _ = _ := by ring

theorem negative_log_error (a c T : ℝ) (ha : a < 0)
    (hc : 0 < c) (hT : 0 < T) :
    ‖perron a c T‖ ≤ Real.exp (a*c)/(Real.pi*T*(-a)) := by
  apply remove_reciprocal_error (D := T*Real.exp (a*c)/Real.pi) (by positivity)
  intro R hR
  let r := c+R
  have hr : 0 < r := by dsimp [r]; linarith
  have hcr : c ≤ r := by dsimp [r]; linarith
  have hRr : R ≤ r := by dsimp [r]; linarith
  have hv := vertical_bound a r T hr.ne' hT
  rw [abs_of_pos hr] at hv
  have hx : Real.exp (a*r) ≤ Real.exp (a*c) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hcr ha.le)
  have hvr : ‖perron a r T‖ ≤ (T*Real.exp (a*c)/Real.pi)/R := by
    apply hv.trans
    calc
      _ ≤ T*Real.exp (a*c)/(Real.pi*r) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx hT.le) (by positivity)
      _ ≤ T*Real.exp (a*c)/(Real.pi*R) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hRr Real.pi_pos.le
      _ = _ := by ring
  have hb := right_horizontal_cap a c r (-T) ha
    (neg_ne_zero.mpr hT.ne') hcr
  have ht := right_horizontal_cap a c r T ha hT.ne' hcr
  rw [abs_neg, abs_of_pos hT] at hb
  rw [abs_of_pos hT] at ht
  rw [right_displacement a hc hcr]
  have hh := (norm_sub_le (perron a r T +
      HIntegral' (kernel a) c r (-T)) _).trans
    (add_le_add_right (norm_add_le _ _) _)
  calc
    _ ≤ ‖perron a r T‖ + ‖HIntegral' (kernel a) c r (-T)‖ +
        ‖HIntegral' (kernel a) c r T‖ := hh
    _ ≤ (T*Real.exp (a*c)/Real.pi)/R + Real.exp (a*c)/(2*Real.pi*T*(-a)) +
        Real.exp (a*c)/(2*Real.pi*T*(-a)) := add_le_add (add_le_add hvr hb) ht
    _ = _ := by ring

def stepWeight (a : ℝ) : ℂ := if a < 0 then 0 else if a = 0 then 1/2 else 1

theorem nonzero_log_error (a c T : ℝ) (ha : a ≠ 0)
    (hc : 0 < c) (hT : 0 < T) :
    ‖perron a c T-stepWeight a‖ ≤ Real.exp (a*c)/(Real.pi*T*|a|) := by
  rcases lt_or_gt_of_ne ha with hn | hp
  · simpa [stepWeight, hn, abs_of_neg hn] using negative_log_error a c T hn hc hT
  · simpa [stepWeight, not_lt.mpr hp.le, hp.ne', abs_of_pos hp] using
      positive_log_error a c T hp hc hT

theorem nonzero_log_strict (a c T : ℝ) (ha : a ≠ 0)
    (hc : 0 < c) (hT : 0 < T) :
    ‖perron a c T-stepWeight a‖ < Real.exp (a*c)/(T*|a|) := by
  apply (nonzero_log_error a c T ha hc hT).trans_lt
  have hp : 1 < Real.pi := by linarith [Real.pi_gt_three]
  apply div_lt_div_of_pos_left (Real.exp_pos _) (by positivity)
  nlinarith [mul_pos hT (abs_pos.mpr ha)]

end Dashi.GRHEPPerronKernelExact
