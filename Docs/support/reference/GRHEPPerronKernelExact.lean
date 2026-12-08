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

end Dashi.GRHEPPerronKernelExact
