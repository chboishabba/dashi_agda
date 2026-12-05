import Mathlib

/-! Finite part of the sharp cutoff construction. The imported zeta23 Weil
formula is a separate toolchain; no analytic estimate is asserted here.
The quintic transition is the classical smoothstep polynomial, not a new
analytic theorem. -/
namespace Dashi.GRHSharpCutoffExact
open scoped BigOperators

def step (t : ℝ) : ℝ := t^3 * (10 - 15*t + 6*t^2)

theorem step_reflect (t : ℝ) : step (1-t) = 1-step t := by
  unfold step
  ring

theorem step_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ step t := by
  unfold step
  have h : 0 ≤ 1-t := sub_nonneg.mpr h1
  have he : 10-15*t+6*t^2 = 1+3*(1-t)+6*(1-t)^2 := by ring
  rw [he]
  positivity

theorem step_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : step t ≤ 1 := by
  have h := step_nonneg (t := 1-t) (by linarith) (by linarith)
  rw [step_reflect] at h
  linarith

theorem step_zero : step 0 = 0 := by norm_num [step]
theorem step_one : step 1 = 1 := by norm_num [step]

noncomputable def weight (x h n : ℕ) : ℝ :=
  if n ≤ x then 1 else if n ≤ x+h then step (((x+h-n : ℕ) : ℝ)/(h : ℝ)) else 0

theorem weight_le_one (x h n : ℕ) : weight x h n ≤ 1 := by
  unfold weight
  split_ifs with hn hn'
  · exact le_rfl
  · have hh : 0 < h := by omega
    apply step_le_one (by positivity)
    apply (div_le_iff₀ (show (0 : ℝ) < h by exact_mod_cast hh)).2
    rw [one_mul]
    exact_mod_cast (show x+h-n ≤ h by omega)
  · norm_num

theorem weight_nonneg (x h n : ℕ) : 0 ≤ weight x h n := by
  unfold weight
  split_ifs with hn hn'
  · norm_num
  · have hh : 0 < h := by omega
    apply step_nonneg (by positivity)
    apply (div_le_iff₀ (show (0 : ℝ) < h by exact_mod_cast hh)).2
    rw [one_mul]
    exact_mod_cast (show x+h-n ≤ h by omega)
  · norm_num

theorem weight_inside {x h n : ℕ} (hn : n ≤ x) : weight x h n = 1 := by
  simp [weight, hn]

theorem weight_outside {x h n : ℕ} (hn : x+h < n) : weight x h n = 0 := by
  simp [weight, show ¬ n ≤ x by omega, show ¬ n ≤ x+h by omega]

noncomputable def sharp (a : ℕ → ℂ) (x : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (x+1), a n

noncomputable def smooth (a : ℕ → ℂ) (x h : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (x+h+1), (weight x h n : ℂ) * a n

theorem boundary_identity (a : ℕ → ℂ) (x h : ℕ) :
    smooth a x h - sharp a x =
      ∑ j ∈ Finset.range h, (weight x h (x+1+j) : ℂ) * a (x+1+j) := by
  unfold smooth sharp
  rw [show x+h+1 = (x+1)+h by omega, Finset.sum_range_add]
  have he : (∑ n ∈ Finset.range (x+1), (weight x h n : ℂ) * a n) =
      ∑ n ∈ Finset.range (x+1), a n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [weight_inside (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
    simp
  rw [he]
  abel

theorem boundary_norm (a : ℕ → ℂ) (x h : ℕ) (B : ℝ)
    (ha : ∀ n, x < n → n ≤ x+h → ‖a n‖ ≤ B) :
    ‖smooth a x h - sharp a x‖ ≤ (h : ℝ)*B := by
  rw [boundary_identity]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _j ∈ Finset.range h, B := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (weight_nonneg x h (x+1+j))]
      have hj' := Finset.mem_range.mp hj
      calc
        _ ≤ 1 * ‖a (x+1+j)‖ :=
          mul_le_mul_of_nonneg_right (weight_le_one x h _) (norm_nonneg _)
        _ ≤ B := by simpa using ha (x+1+j) (by omega) (by omega)
    _ = _ := by simp [nsmul_eq_mul]

-- Exact finite geometric tail, valid for every real intercept B.
theorem dyadic_tail (B : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (B+(j : ℝ))/(2:ℝ)^j) =
      2*B+2-(2*B+2*(m : ℝ)+2)/(2:ℝ)^m := by
  induction m with
  | zero => simp <;> ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]
    have h : (2:ℝ)^m ≠ 0 := by positivity
    field_simp [h] <;> ring

end Dashi.GRHSharpCutoffExact
