import GRHSharpCutoffExact
import Mathlib

/-! Globally C² realization of the SAME quintic cutoff used in
GRHSharpCutoffExact. Truncated powers remove piecewise endpoint gluing.
No zero-location hypothesis or analytic explicit-formula assumption. -/
namespace Dashi.GRHSharpCutoffExact

open Filter Set
open scoped Topology BigOperators ArithmeticFunction

def rp (m : ℕ) (t : ℝ) : ℝ := (max t 0)^m

theorem continuous_rp (m : ℕ) : Continuous (rp m) := by
  unfold rp
  exact (continuous_id.max continuous_const).pow m

theorem rp_deriv (m : ℕ) (t : ℝ) :
    HasDerivAt (rp (m+2)) (((m+2 : ℕ) : ℝ) * rp (m+1) t) t := by
  have hne : ∀ y : ℝ, y ≠ 0 →
      HasDerivAt (rp (m+2)) (((m+2 : ℕ) : ℝ) * rp (m+1) y) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · have he : rp (m+2) =ᶠ[𝓝 y] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hneg] with z hz
        simp [rp, max_eq_right hz.le]
      have h := (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq he
      simpa [rp, max_eq_right hneg.le] using h
    · have he : rp (m+2) =ᶠ[𝓝 y] (fun z : ℝ => z^(m+2)) := by
        filter_upwards [Ioi_mem_nhds hpos] with z hz
        simp [rp, max_eq_left hz.le]
      have h := ((hasDerivAt_id y).pow (m+2)).congr_of_eventuallyEq he
      simpa [rp, max_eq_left hpos.le] using h
  by_cases ht : t = 0
  · subst t
    apply hasDerivAt_of_hasDerivAt_of_ne hne
    · exact (continuous_rp _).continuousAt
    · exact (continuous_const.mul (continuous_rp _)).continuousAt
  · exact hne t ht

theorem deriv_rp (m : ℕ) :
    deriv (rp (m+2)) = fun t => ((m+2 : ℕ) : ℝ) * rp (m+1) t := by
  funext t
  exact (rp_deriv m t).deriv

theorem contDiff_one_rp (m : ℕ) : ContDiff ℝ 1 (rp (m+2)) := by
  rw [show (1 : WithTop ℕ∞) = 0+1 by norm_num, contDiff_succ_iff_deriv,
    deriv_rp]
  simp only [WithTop.natCast_ne_top, analyticOn_univ, IsEmpty.forall_iff, true_and]
  exact ⟨fun t => (rp_deriv m t).differentiableAt,
    contDiff_zero.2 (continuous_const.mul (continuous_rp _))⟩

theorem contDiff_two_rp (m : ℕ) : ContDiff ℝ 2 (rp (m+3)) := by
  change ContDiff ℝ (1+1) (rp ((m+1)+2))
  rw [contDiff_succ_iff_deriv, deriv_rp]
  simp only [WithTop.natCast_ne_top, analyticOn_univ, IsEmpty.forall_iff, true_and]
  exact ⟨fun t => (rp_deriv (m+1) t).differentiableAt,
    contDiff_const.mul (contDiff_one_rp m)⟩

def extendedStep (t : ℝ) : ℝ :=
  10*rp 3 t - 15*rp 4 t + 6*rp 5 t -
    10*rp 3 (t-1) - 15*rp 4 (t-1) - 6*rp 5 (t-1)

theorem extendedStep_left {t : ℝ} (ht : t ≤ 0) : extendedStep t = 0 := by
  have h : t-1 ≤ 0 := by linarith
  simp [extendedStep, rp, max_eq_right ht, max_eq_right h]

theorem extendedStep_middle {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    extendedStep t = step t := by
  have h : t-1 ≤ 0 := by linarith
  simp [extendedStep, rp, max_eq_left h0, max_eq_right h, step]
  <;> ring

theorem extendedStep_right {t : ℝ} (ht : 1 ≤ t) : extendedStep t = 1 := by
  have h0 : 0 ≤ t := by linarith
  have h : 0 ≤ t-1 := by linarith
  simp only [extendedStep, rp, max_eq_left h0, max_eq_left h]
  ring

theorem extendedStep_contDiff : ContDiff ℝ 2 extendedStep := by
  have h3 : ContDiff ℝ 2 (rp 3) := contDiff_two_rp 0
  have h4 : ContDiff ℝ 2 (rp 4) := contDiff_two_rp 1
  have h5 : ContDiff ℝ 2 (rp 5) := contDiff_two_rp 2
  have hs : ContDiff ℝ 2 (fun t : ℝ => t-1) := by fun_prop
  unfold extendedStep
  exact (((((contDiff_const.mul h3).sub (contDiff_const.mul h4)).add
    (contDiff_const.mul h5)).sub (contDiff_const.mul (h3.comp hs))).sub
    (contDiff_const.mul (h4.comp hs))).sub (contDiff_const.mul (h5.comp hs))

def realWeight (x h v : ℝ) : ℝ :=
  extendedStep (v-1) * extendedStep ((x+h-v)/h)

noncomputable def cutoffTest (x h : ℝ) (u : ℝ) : ℂ :=
  ((Real.exp (u/2) * realWeight x h (Real.exp u) : ℝ) : ℂ)

theorem cutoffTest_contDiff (x h : ℝ) : ContDiff ℝ 2 (cutoffTest x h) := by
  have hs := extendedStep_contDiff
  have h1 : ContDiff ℝ 2 (fun u : ℝ => Real.exp u-1) := by fun_prop
  have h2 : ContDiff ℝ 2 (fun u : ℝ => (x+h-Real.exp u)/h) := by
    exact ((contDiff_const.sub Real.contDiff_exp).div_const h)
  have he : ContDiff ℝ 2 (fun u : ℝ => Real.exp (u/2)) := by fun_prop
  have hr := he.mul ((hs.comp h1).mul (hs.comp h2))
  exact Complex.ofRealCLM.contDiff.comp hr

theorem cutoffTest_left (x h : ℝ) {u : ℝ} (hu : u ≤ 0) :
    cutoffTest x h u = 0 := by
  have he : Real.exp u ≤ 1 := by
    simpa using Real.exp_le_exp.mpr hu
  simp [cutoffTest, realWeight, extendedStep_left (by linarith : Real.exp u-1 ≤ 0)]

theorem cutoffTest_right {x h u : ℝ} (hh : 0 < h) (hx : 0 < x+h)
    (hu : Real.log (x+h) ≤ u) : cutoffTest x h u = 0 := by
  have he : x+h ≤ Real.exp u := (Real.log_le_iff_le_exp hx).mp hu
  have ht : (x+h-Real.exp u)/h ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
  simp [cutoffTest, realWeight, extendedStep_left ht]

theorem cutoffTest_support {x h : ℝ} (hh : 0 < h) (hx : 0 < x+h) :
    Function.support (cutoffTest x h) ⊆ Set.Icc 0 (Real.log (x+h)) := by
  intro u hu
  have hne : cutoffTest x h u ≠ 0 := hu
  exact ⟨le_of_lt (lt_of_not_ge (fun hz => hne (cutoffTest_left x h hz))),
    le_of_lt (lt_of_not_ge (fun hz => hne (cutoffTest_right hh hx hz)))⟩

theorem cutoffTest_compact {x h : ℝ} (hh : 0 < h) (hx : 0 < x+h) :
    HasCompactSupport (cutoffTest x h) := by
  exact isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (cutoffTest_support hh hx) isClosed_Icc)

theorem realWeight_nat {x h n : ℕ} (hh : 0 < h) (hn : 2 ≤ n) :
    realWeight x h n = weight x h n := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold realWeight weight
  rw [extendedStep_right (by linarith : 1 ≤ (n : ℝ)-1), one_mul]
  split_ifs with hi ho
  · apply extendedStep_right
    apply (le_div_iff₀ hhR).2
    have hiR : (n : ℝ) ≤ x := by exact_mod_cast hi
    linarith
  · have hoR : (n : ℝ) ≤ (x : ℝ)+h := by exact_mod_cast ho
    have hiR : (x : ℝ) < n := by exact_mod_cast (Nat.lt_of_not_ge hi)
    rw [extendedStep_middle (div_nonneg (by linarith) hhR.le)
      ((div_le_iff₀ hhR).2 (by linarith))]
    rw [Nat.cast_sub ho, Nat.cast_add]
  · apply extendedStep_left
    have hoR : (x : ℝ)+h < n := by exact_mod_cast (Nat.lt_of_not_ge ho)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hhR.le

theorem cutoffTest_log_nat {x h n : ℕ} (hh : 0 < h) (hn : 2 ≤ n) :
    cutoffTest x h (Real.log n) =
      ((Real.sqrt n * weight x h n : ℝ) : ℂ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold cutoffTest
  rw [Real.exp_log hnR, realWeight_nat hh hn, ← Real.log_sqrt hnR.le,
    Real.exp_log (Real.sqrt_pos.2 hnR)]

theorem cutoffTest_reflected_nat (x h n : ℕ) (hn : 1 ≤ n) :
    cutoffTest x h (-Real.log n) = 0 :=
  cutoffTest_left x h (neg_nonpos.mpr (Real.log_nonneg (by exact_mod_cast hn)))

noncomputable def twistedCoeff {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (Λ n : ℂ) * χ (n : ZMod q)

theorem twisted_boundary_norm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x h : ℕ) :
    ‖smooth (twistedCoeff χ) x h - sharp (twistedCoeff χ) x‖ ≤
      (h : ℝ)*Real.log (x+h : ℕ) := by
  apply boundary_norm
  intro n hn hle
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold twistedCoeff
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc
    _ ≤ Λ n * 1 := mul_le_mul_of_nonneg_left
      (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ Real.log n := by simpa using (ArithmeticFunction.vonMangoldt_le_log (n := n))
    _ ≤ _ := Real.log_le_log hnpos (by exact_mod_cast hle)


/-! The literal forward and conjugate-reflected Weil prime term, with the
same coefficient, square-root weight, and angular logarithmic chart
as zeta23 ThmE/EFLitChi. No analytic assumption is needed for this identity. -/
noncomputable def weilPrimeTerm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x h n : ℕ) : ℂ :=
  ((Λ n / Real.sqrt n : ℝ) : ℂ) *
    (χ (n : ZMod q) * cutoffTest x h (Real.log n) +
      (starRingEnd ℂ) (χ (n : ZMod q)) * cutoffTest x h (-Real.log n))

theorem weilPrimeTerm_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x h n : ℕ) (hh : 0 < h) :
    weilPrimeTerm χ x h n = (weight x h n : ℂ) * twistedCoeff χ n := by
  by_cases hn : 2 ≤ n
  · have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hs : (Real.sqrt n : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hnR).ne'
    unfold weilPrimeTerm twistedCoeff
    rw [cutoffTest_log_nat hh hn,
      cutoffTest_reflected_nat x h n (by omega)]
    push_cast
    simp only [mul_zero, add_zero]
    field_simp [hs] <;> ring
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl <;> simp [weilPrimeTerm, twistedCoeff]

theorem weilPrimeSum_eq_smooth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x h : ℕ) (hh : 0 < h) :
    (∑' n : ℕ, weilPrimeTerm χ x h n) = smooth (twistedCoeff χ) x h := by
  classical
  have hf : ∀ n ∉ Finset.range (x+h+1), weilPrimeTerm χ x h n = 0 := by
    intro n hn
    have hlt : x+h < n := by
      have := Finset.notMem_range.mp hn
      omega
    rw [weilPrimeTerm_eq χ x h n hh, weight_outside hlt]
    simp
  rw [tsum_eq_sum hf]
  unfold smooth
  exact Finset.sum_congr rfl (fun n _ => weilPrimeTerm_eq χ x h n hh)

theorem weilPrimeSum_sharp_error {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x h : ℕ) (hh : 0 < h) :
    ‖(∑' n : ℕ, weilPrimeTerm χ x h n) - sharp (twistedCoeff χ) x‖ ≤
      (h : ℝ) * Real.log (x+h : ℕ) := by
  rw [weilPrimeSum_eq_smooth χ x h hh]
  exact twisted_boundary_norm χ x h

end Dashi.GRHSharpCutoffExact
