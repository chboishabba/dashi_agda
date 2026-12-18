import GRHSharpCutoffInfiniteExact
import GRHSharpCutoffWeilExact
import Zeta23.ThmE.GammaFactsChiProof
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Quantitative improper Gamma integral on the actual zeta23 carrier.
Reuse EFLitChi.integrable_paperFT_mul_muq and gamma_term_chi, rather than
rebuilding integrability. Original Alpöge–Furman / Anthropic zeta23
Apache-2.0, Mathlib contributors; quantitative comparison DASHI.
The signed half-lines are compared separately: no evenness of the test
or its Fourier transform is required. -/
noncomputable section
namespace Dashi.GRHSharpCutoffExact

open MeasureTheory Set Filter Complex Zeta23 Zeta23.ThmE
open scoped Topology

def gammaHalfBudget (D A B C T : ℝ) : ℝ :=
  (A*D+B*(D*Real.log T+(Real.log T)^2/2)+
    C*(D+Real.log T+1)/T)/(2*Real.pi)

-- Finite upper bound for one half-line, with the exact retained
-- antiderivative residual at the upper endpoint discarded only by sign.
theorem gamma_half_truncation {f : ℝ → ℝ} {D A B C T R : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hT : 1 ≤ T) (hR : T ≤ R)
    (hi : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (h0 : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ A*D/(2*Real.pi))
    (h1 : ∀ t ∈ Icc (1:ℝ) T, f t ≤
      (B/(2*Real.pi))*((D+Real.log t)/t))
    (h2 : ∀ t ∈ Icc T R, f t ≤
      (C/(2*Real.pi))*((D+Real.log t)/t^2)) :
    (∫ t in (0:ℝ)..R, f t) ≤ gammaHalfBudget D A B C T := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 < R := hT0.trans_le hR
  have hp : 0 < 2*Real.pi := by positivity
  have hg1 : ContinuousOn (fun t : ℝ => (D+Real.log t)/t) (Icc 1 T) := by
    have hn : ∀ t ∈ Icc (1:ℝ) T, t ≠ 0 := fun t ht => (by linarith [ht.1] : 0 < t).ne'
    have hl : ContinuousOn Real.log (Icc 1 T) :=
      fun t ht => (Real.continuousAt_log (hn t ht)).continuousWithinAt
    exact (continuousOn_const.add hl).div continuousOn_id hn
  have hg2 : ContinuousOn (fun t : ℝ => (D+Real.log t)/t^2) (Icc T R) := by
    have hn : ∀ t ∈ Icc T R, t ≠ 0 :=
      fun t ht => (hT0.trans_le ht.1).ne'
    have hl : ContinuousOn Real.log (Icc T R) :=
      fun t ht => (Real.continuousAt_log (hn t ht)).continuousWithinAt
    exact (continuousOn_const.add hl).div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero _ (hn t ht))
  have H0 := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (hi 0 1) (continuous_const.intervalIntegrable 0 1) h0
  simp [intervalIntegral.integral_const] at H0
  have H1 := intervalIntegral.integral_mono_on hT (hi 1 T)
    ((continuousOn_const.mul hg1).intervalIntegrable_of_Icc hT) h1
  rw [intervalIntegral.integral_const_mul, log_over_first_integral D 1 T (by norm_num) hT] at H1
  simp only [Real.log_one, mul_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0),
    zero_div, add_zero, sub_zero] at H1
  have H2 := intervalIntegral.integral_mono_on hR (hi T R)
    ((continuousOn_const.mul hg2).intervalIntegrable_of_Icc hR) h2
  rw [intervalIntegral.integral_const_mul,log_over_second_integral D T R hT0 hR] at H2
  have hrem : 0 ≤ (D+Real.log R+1)/R :=
    div_nonneg (by linarith [Real.log_nonneg (show 1 ≤ R by linarith)]) hR0.le
  have htail : (∫ t in T..R, f t) ≤
      (C/(2*Real.pi))*((D+Real.log T+1)/T) :=
    H2.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hrem) (by positivity))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T R),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 T)]
  unfold gammaHalfBudget
  calc
    _ ≤ A*D/(2*Real.pi)+(B/(2*Real.pi))*
      (D*Real.log T+(Real.log T)^2/2)+(C/(2*Real.pi))*((D+Real.log T+1)/T) :=
        add_le_add (add_le_add H0 H1) htail
    _ = _ := by ring

-- The already-owned integrability permits the exhaustion by [-R,R].
-- A uniform bound on all sufficiently large finite truncations passes
-- to the integral, without deriving a new Gamma integrability theorem.
theorem gamma_whole_line_budget {f : ℝ → ℝ} {D A B C T : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hi : Integrable f)
    (h0 : ∀ t : ℝ, |t| ≤ 1 → f t ≤ A*D/(2*Real.pi))
    (h1 : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ T → f t ≤
      (B/(2*Real.pi))*((D+Real.log |t|)/|t|))
    (h2 : ∀ t : ℝ, T ≤ |t| → f t ≤
      (C/(2*Real.pi))*((D+Real.log |t|)/|t|^2)) :
    (∫ t, f t) ≤ 2*gammaHalfBudget D A B C T := by
  have hlim : Tendsto (fun R : ℝ => ∫ t in -R..R, f t) atTop
      (𝓝 (∫ t, f t)) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop T] with R hR
  have hp := gamma_half_truncation hD hA hB hC hT hR
    (fun a b => hi.intervalIntegrable)
    (fun t ht => h0 t (by rwa [abs_of_nonneg ht.1]))
    (fun t ht => by
      have ht0 : 0 ≤ t := by linarith [ht.1]
      simpa [abs_of_nonneg ht0] using h1 t
        (by rwa [abs_of_nonneg ht0]) (by rwa [abs_of_nonneg ht0]))
    (fun t ht => by
      have ht0 : 0 ≤ t := by linarith [ht.1]
      simpa [abs_of_nonneg ht0] using h2 t (by rwa [abs_of_nonneg ht0]))
  have hn := gamma_half_truncation (f := fun t => f (-t)) hD hA hB hC hT hR
    (fun a b => by
      have h : IntervalIntegrable f volume (-a) (-b) := hi.intervalIntegrable
      simpa only [neg_neg] using (IntervalIntegrable.iff_comp_neg.mp h))
    (fun t ht => h0 (-t) (by rwa [abs_neg,abs_of_nonneg ht.1]))
    (fun t ht => by
      have ht0 : 0 ≤ t := by linarith [ht.1]
      simpa [abs_neg,abs_of_nonneg ht0] using h1 (-t)
        (by rwa [abs_neg,abs_of_nonneg ht0]) (by rwa [abs_neg,abs_of_nonneg ht0]))
    (fun t ht => by
      have ht0 : 0 ≤ t := by linarith [ht.1]
      simpa [abs_neg,abs_of_nonneg ht0] using h2 (-t)
        (by rwa [abs_neg,abs_of_nonneg ht0]))
  rw [intervalIntegral.integral_comp_neg, neg_zero] at hn
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := -R) (b := 0)) (hi.intervalIntegrable (a := 0) (b := R))]
  linarith

def gammaLogConstant (q : ℕ) : ℝ :=
  Real.log q+|Real.log (2*Real.pi)|+20+2*Real.pi

theorem gammaLogConstant_nonneg {q : ℕ} (hq : 1 ≤ q) :
    0 ≤ gammaLogConstant q := by
  have h := Real.log_nonneg (by exact_mod_cast hq : (1:ℝ) ≤ q)
  unfold gammaLogConstant
  positivity

-- Use the original paperFT zero/second-order bounds and the existing
-- first-order receiver, not a different Fourier normalization.
theorem paperFT_gamma_integral_budget {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q)
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    {L : ℝ} (hL : 0 ≤ L) (hs : ∀ u, k u ≠ 0 → |u| ≤ L)
    (T : ℝ) (hT : 1 ≤ T) :
    ‖∫ t : ℝ, paperFT k t * (muq κ q t : ℂ)‖ ≤
      2*gammaHalfBudget (gammaLogConstant q)
        (∫ u, ‖k u‖) (∫ u, ‖deriv k u‖)
        (∫ u, ‖deriv (deriv k) u‖) T := by
  let A : ℝ := ∫ u, ‖k u‖
  let B : ℝ := ∫ u, ‖deriv k u‖
  let C : ℝ := ∫ u, ‖deriv (deriv k) u‖
  let D := gammaLogConstant q
  have hA : 0 ≤ A := integral_nonneg (fun u => norm_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (fun u => norm_nonneg _)
  have hC : 0 ≤ C := integral_nonneg (fun u => norm_nonneg _)
  have hD : 0 ≤ D := gammaLogConstant_nonneg hq
  have hkc := Zeta23.hasCompactSupport_of_support_subset_abs hs
  have hki := hk.continuous.integrable_of_hasCompactSupport hkc
  have hi := integrable_paperFT_mul_muq hk hkc (GammaChi.gammaFactsChi hκ hq) hq
  have hpi : 0 < 2*Real.pi := by positivity
  apply (norm_integral_le_integral_norm _).trans
  apply gamma_whole_line_budget hD hA hB hC hT hi.norm
  · intro t ht
    have hf := Zeta23.norm_paperFT_le hki hs (t:ℂ)
    simp only [Complex.ofReal_im,abs_zero,zero_mul,Real.exp_zero,one_mul] at hf
    have hm := muq_global_log_bound hκ hq t
    rw [max_eq_left ht,Real.log_one,add_zero] at hm
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ A*(D/(2*Real.pi)) :=
        mul_le_mul hf hm (abs_nonneg _) hA
      _ = _ := by ring
  · intro t ht htT
    have ht0 : 0 < |t| := by linarith
    have hf := norm_paperFT_mul_abs_le (hk.of_le (by norm_num)) hL hs t
    have hf' : ‖paperFT k (t:ℂ)‖ ≤ B/|t| := (le_div_iff₀ ht0).2 hf
    have hm := muq_global_log_bound hκ hq t
    rw [max_eq_right ht] at hm
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ (B/|t|)*((D+Real.log |t|)/(2*Real.pi)) :=
        mul_le_mul hf' hm (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · intro t ht
    have ht1 : 1 ≤ |t| := hT.trans ht
    have ht0 : 0 < |t| := by linarith
    have hf := Zeta23.norm_paperFT_mul_sq_le hk hs (t:ℂ)
    simp only [Complex.ofReal_im,abs_zero,zero_mul,Real.exp_zero,one_mul,
      Complex.norm_real,Real.norm_eq_abs] at hf
    have hf' : ‖paperFT k (t:ℂ)‖ ≤ C/|t|^2 := (le_div_iff₀ (sq_pos_of_pos ht0)).2 hf
    have hm := muq_global_log_bound hκ hq t
    rw [max_eq_right ht1] at hm
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ (C/|t|^2)*((D+Real.log |t|)/(2*Real.pi)) :=
        mul_le_mul hf' hm (abs_nonneg _) (by positivity)
      _ = _ := by ring

-- Exact reuse of the original Gamma-term normalization.
theorem cutoffGamma_integral_budget {κ q x h : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q)
    (hh : 0 < h) (T : ℝ) (hT : 1 ≤ T) :
    ‖cutoffGamma κ q x h‖ ≤ 2*gammaHalfBudget (gammaLogConstant q)
      (∫ u, ‖cutoffTest x h u‖) (∫ u, ‖deriv (cutoffTest x h) u‖)
      (∫ u, ‖deriv (deriv (cutoffTest x h)) u‖) T := by
  have hhR : (0:ℝ) < h := by exact_mod_cast hh
  have hxR : (0:ℝ) < (x:ℝ)+h := by positivity
  have hL : 0 ≤ Real.log ((x:ℝ)+h) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ x+h by omega))
  unfold cutoffGamma
  rw [gamma_term_chi hq]
  apply paperFT_gamma_integral_budget hκ hq (cutoffTest_contDiff x h) hL ?_ T hT
  intro u hu
  have H := cutoffTest_support hhR hxR hu
  rwa [abs_of_nonneg H.1]

end Dashi.GRHSharpCutoffExact
