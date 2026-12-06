import GRHSharpCutoffSpectralExact
import GRHSharpCutoffExact

/-! Finite-to-infinite quantitative spectral receiver.
The dyadic prefix is a literal scalar series, not a replacement zero measure.
The remaining finite window-to-dyadic shell allocation is an explicit premise
of the final receiver. Original zeta23 and Mathlib contributors credited. -/
noncomputable section
namespace Dashi.GRHSharpCutoffExact
open MeasureTheory Set
open scoped BigOperators

theorem shifted_dyadic_prefix (B c : ℝ) (J m : ℕ) :
    (∑ j ∈ Finset.range m, (B+((J+j:ℕ):ℝ)*c)/(2:ℝ)^(J+j)) =
      (2*B+2*((J:ℝ)+1)*c)/(2:ℝ)^J -
      (2*B+2*((J:ℝ)+(m:ℝ)+1)*c)/(2:ℝ)^(J+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_succ, pow_succ, Nat.cast_add, Nat.cast_succ]
    have hJ : (2:ℝ)^J ≠ 0 := by positivity
    have hm : (2:ℝ)^(J+m) ≠ 0 := by positivity
    field_simp [hJ,hm] <;> ring

theorem shifted_dyadic_prefix_le {B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (J m : ℕ) :
    (∑ j ∈ Finset.range m, (B+((J+j:ℕ):ℝ)*c)/(2:ℝ)^(J+j)) ≤
      (2*B+2*((J:ℝ)+1)*c)/(2:ℝ)^J := by
  rw [shifted_dyadic_prefix]
  exact sub_le_self _ (by positivity)

theorem shifted_dyadic_summable {B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (J : ℕ) :
    Summable (fun j : ℕ => (B+((J+j:ℕ):ℝ)*c)/(2:ℝ)^(J+j)) := by
  apply summable_of_sum_range_le (c := (2*B+2*((J:ℝ)+1)*c)/(2:ℝ)^J)
  · intro j
    positivity
  · exact shifted_dyadic_prefix_le hB hc J

theorem shifted_dyadic_tsum_le {B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (J : ℕ) :
    (∑' j : ℕ, (B+((J+j:ℕ):ℝ)*c)/(2:ℝ)^(J+j)) ≤
      (2*B+2*((J:ℝ)+1)*c)/(2:ℝ)^J := by
  apply Real.tsum_le_of_sum_range_le
  · intro j
    positivity
  · exact shifted_dyadic_prefix_le hB hc J

-- A uniform bound over arbitrary finite sets controls the full norm sum.
-- It is important not to infer this from tests of particular finite windows.
theorem full_spectral_norm_of_finite_budget {ι : Type*}
    (f : ι → ℂ) (K : ℝ)
    (h : ∀ s : Finset ι, ∑ ρ ∈ s, ‖f ρ‖ ≤ K) :
    Summable (fun ρ => ‖f ρ‖) ∧
      (∑' ρ, ‖f ρ‖) ≤ K ∧ ‖∑' ρ, f ρ‖ ≤ K := by
  have hn : ∀ ρ, 0 ≤ ‖f ρ‖ := fun ρ => norm_nonneg _
  have hs := summable_of_sum_le hn h
  have hb := Real.tsum_le_of_sum_le hn h
  exact ⟨hs,hb,(norm_tsum_le_tsum_norm hs).trans hb⟩

open Zeta23 Zeta23.ThmE

-- Reuse the actual finite primitive zero theorem, not a fictitious index.
-- The budget premise is entirely a scalar window allocation problem.
theorem primitive_infinite_zero_of_window_budget_bounded :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ A₀ ≤ 100 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hq : 1 < q) (hp : χ.IsPrimitive),
        (∀ ρ, IsNontrivialZeroL χ ρ → ρ.re = 1/2) →
        ∀ (k : ℝ → ℂ) (hk : ContDiff ℝ 2 k)
          (L : ℝ) (hL : 0 ≤ L) (hs : ∀ u, k u ≠ 0 → |u| ≤ L)
          (K : ℝ),
          (∀ t : Finset ℤ, (∑ n ∈ t,
            A₀*Real.log (q*(|(n:ℝ)|+3)) *
              windowEnvelope (∫ u, ‖k u‖) (∫ u, ‖deriv k u‖)
                (∫ u, ‖deriv (deriv k) u‖) n) ≤ K) →
          ‖∑' ρ : (LZeros (LSeam_of hq hp)).carrier,
            ((LZeros (LSeam_of hq hp)).mult ρ : ℂ) *
              paperFT k (gammaOf ρ)‖ ≤ K := by
  classical
  obtain ⟨A₀,hA,hcap,hfinite⟩ := primitive_finite_zero_window_bound_bounded
  refine ⟨A₀,hA,hcap,?_⟩
  intro q _ χ hq hp hGRH k hk L hL hs K hK
  let Z := LZeros (LSeam_of hq hp)
  let f : Z.carrier → ℂ := fun ρ =>
    (Z.mult ρ : ℂ)*paperFT k (gammaOf ρ)
  apply (full_spectral_norm_of_finite_budget f K ?_).2.2
  intro s
  exact (hfinite q χ hq hp hGRH k hk L hL hs s).trans
    (hK (s.image (fun ρ => Zeta23.WeilEF.key (ρ:ℂ).im)))

-- Literal finite positive-frequency Gamma majorant primitives.
theorem log_over_first_integral (D a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (D+Real.log t)/t) =
      (D*Real.log b+(Real.log b)^2/2) -
        (D*Real.log a+(Real.log a)^2/2) := by
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun t => D*Real.log t+(Real.log t)^2/2)
        ((D+Real.log t)/t) t := by
    intro t ht
    have hl := Real.hasDerivAt_log ht.ne'
    have H := (hl.const_mul D).add ((hl.pow 2).div_const 2)
    convert H using 1 <;> field_simp [ht.ne'] <;> ring
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [uIcc_of_le hab] at ht
    exact hderiv t (ha.trans_le ht.1)
  · apply ContinuousOn.intervalIntegrable_of_Icc hab
    have hne : ∀ t ∈ Icc a b, t ≠ 0 := fun t ht => (ha.trans_le ht.1).ne'
    have hl : ContinuousOn Real.log (Icc a b) :=
      fun t ht => (Real.continuousAt_log (hne t ht)).continuousWithinAt
    exact (continuousOn_const.add hl).div continuousOn_id hne

theorem log_over_second_integral (D a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (D+Real.log t)/t^2) =
      (D+Real.log a+1)/a - (D+Real.log b+1)/b := by
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun t => -(D+Real.log t+1)/t)
        ((D+Real.log t)/t^2) t := by
    intro t ht
    have hl := Real.hasDerivAt_log ht.ne'
    have H := ((((hasDerivAt_const t D).add hl).add_const 1).neg.div
      (hasDerivAt_id t) ht.ne')
    convert H using 1 <;> field_simp [ht.ne'] <;> ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -(D+Real.log t+1)/t)
    (f' := fun t => (D+Real.log t)/t^2)
    (a := a) (b := b)
    (fun t ht => hderiv t (ha.trans_le ((uIcc_of_le hab ▸ ht).1)))
    (by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      have hne : ∀ t ∈ Icc a b, t ≠ 0 := fun t ht => (ha.trans_le ht.1).ne'
      have hl : ContinuousOn Real.log (Icc a b) :=
        fun t ht => (Real.continuousAt_log (hne t ht)).continuousWithinAt
      exact (continuousOn_const.add hl).div (continuousOn_id.pow 2)
        (fun t ht => pow_ne_zero _ (hne t ht)))
  rw [h]
  ring


-- Preserve the previous unbounded-existential interface.
theorem primitive_infinite_zero_of_window_budget :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hq : 1 < q) (hp : χ.IsPrimitive),
        (∀ ρ, IsNontrivialZeroL χ ρ → ρ.re = 1/2) →
        ∀ (k : ℝ → ℂ) (hk : ContDiff ℝ 2 k)
          (L : ℝ) (hL : 0 ≤ L) (hs : ∀ u, k u ≠ 0 → |u| ≤ L)
          (K : ℝ),
          (∀ t : Finset ℤ, (∑ n ∈ t,
            A₀*Real.log (q*(|(n:ℝ)|+3)) *
              windowEnvelope (∫ u, ‖k u‖) (∫ u, ‖deriv k u‖)
                (∫ u, ‖deriv (deriv k) u‖) n) ≤ K) →
          ‖∑' ρ : (LZeros (LSeam_of hq hp)).carrier,
            ((LZeros (LSeam_of hq hp)).mult ρ : ℂ) *
              paperFT k (gammaOf ρ)‖ ≤ K := by
  obtain ⟨A₀,hA,_,h⟩ := primitive_infinite_zero_of_window_budget_bounded
  exact ⟨A₀,hA,h⟩

end Dashi.GRHSharpCutoffExact
