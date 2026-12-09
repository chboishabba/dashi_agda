import GRHEPActualHadamardExact
import Zeta23.ThmE.LGrowth
import Zeta23.ThmE.FullLineChiProof
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Actual completed actor growth receiver. Classical Euler Gamma integral
and functional-equation order argument. PNT+ Matteo Cipollina and
contributors; zeta23 Alpöge–Furman/Anthropic; Mathlib (Apache-2.0).
DASHI supplies these composition lemmas. Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPCompletedGrowthExact
open Complex Set MeasureTheory Zeta23 Zeta23.ThmE DirichletCharacter
open Complex.Hadamard Real

-- Exact Euler integral domination, without Stirling or a numerical
-- Gamma estimate. The actual argument on the right half-plane is positive.
theorem norm_Gamma_le_real (z : ℂ) (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz,Complex.GammaIntegral,Real.Gamma_eq_integral hz]
  apply norm_integral_le_of_norm_le (Real.GammaIntegral_convergent hz)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos (-t)).le,
    Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  simp

-- A simple actual L-function polynomial growth bound from the donor.
theorem L_right_half {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (z : ℂ) (hz : 1/2 ≤ z.re) :
    ‖χ.LFunction z‖ ≤ 2*(q:ℝ)*‖z‖ := by
  have hz0 : 0 < z.re := by linarith
  apply (norm_LFunction_le_of_re_pos hχ hz0).trans
  apply (div_le_iff₀ hz0).2
  nlinarith [mul_nonneg (show 0 ≤ (q:ℝ)*‖z‖ by positivity) (show 0 ≤ 2*z.re-1 by linarith)]

-- Convert the ordinary r log r estimate into the exact epsilon-family
-- required by the upstream EntireOfOrderAtMost definition.
theorem order_of_log_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} (hC : 0 < C)
    (hg : ∀ z, ‖f z‖ ≤ Real.exp (C*(1+‖z‖)*Real.log (2+‖z‖))) :
    EntireOfOrderAtMost 1 f := by
  refine ⟨hf,?_⟩
  intro ε hε
  refine ⟨C*(1+1/ε),by positivity,?_⟩
  intro z
  let r : ℝ := 1+‖z‖
  have hr : 1 ≤ r := by dsimp [r]; linarith [norm_nonneg z]
  have hr0 : 0 < r := by linarith
  have hp : 1 ≤ r^ε := one_le_rpow hr hε.le
  have hlog : Real.log (2+‖z‖) ≤ (1+1/ε)*r^ε := by
    calc
      _ ≤ Real.log (2*r) := Real.log_le_log (by positivity) (by dsimp [r]; linarith [norm_nonneg z])
      _ = Real.log 2+Real.log r := Real.log_mul (by norm_num) hr0.ne'
      _ ≤ 1+r^ε/ε := by
        have H := Real.log_le_rpow_div hr0.le hε
        have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
        linarith
      _ ≤ (1+1/ε)*r^ε := by ring_nf; linarith
  apply (hg z).trans
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ C*r*((1+1/ε)*r^ε) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = C*(1+1/ε)*r^(1+ε) := by
      rw [Real.rpow_add hr0,Real.rpow_one]
      ring

-- Reflection of the half-plane growth bound across the actual functional
-- equation. Keep independent right bounds for chi and chi inverse.
theorem completed_order_of_right_log_growth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    {C C' : ℝ} (hC : 0 < C) (hC' : 0 < C')
    (hR : ∀ z : ℂ, 1/2 ≤ z.re →
      ‖completedLSym χ z‖ ≤ Real.exp (C*(1+‖z‖)*Real.log (2+‖z‖)))
    (hRi : ∀ z : ℂ, 1/2 ≤ z.re →
      ‖completedLSym χ⁻¹ z‖ ≤ Real.exp (C'*(1+‖z‖)*Real.log (2+‖z‖))) :
    EntireOfOrderAtMost 1 (completedLSym χ) := by
  let A : ℝ := C+4*C'+2*‖rootNumber χ‖
  have hA : 0 < A := by dsimp [A]; positivity
  apply order_of_log_growth (differentiable_completedLSym (ne_one_of_primitive hq hp)) hA
  intro z
  let r : ℝ := 1+‖z‖
  have hr : 1 ≤ r := by dsimp [r]; linarith [norm_nonneg z]
  have hr0 : 0 < r := by linarith
  have hl : 0 ≤ Real.log (2+‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
  by_cases H : 1/2 ≤ z.re
  · apply (hR z H).trans
    apply Real.exp_le_exp.mpr
    have hAC : C ≤ A := by dsimp [A]; linarith [norm_nonneg (rootNumber χ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hr0.le) hl
  · have hw : 1/2 ≤ (1-z).re := by simp; linarith
    have hn : ‖1-z‖ ≤ r := by
      simpa [r] using (norm_sub_le (1:ℂ) z)
    have hlin : 1+‖1-z‖ ≤ 2*r := by linarith
    have hlog : Real.log (2+‖1-z‖) ≤ 2*Real.log (2+‖z‖) := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      dsimp [r] at hn
      nlinarith [norm_nonneg z]
    have hexp : C'*(1+‖1-z‖)*Real.log (2+‖1-z‖) ≤
        (4*C')*r*Real.log (2+‖z‖) := by
      calc
        _ ≤ C'*(2*r)*(2*Real.log (2+‖z‖)) := by
          gcongr
        _ = _ := by ring
    have he : completedLSym χ z = rootNumber χ * completedLSym χ⁻¹ (1-z) := by
      simpa using (completedLSym_one_sub hp (1-z))
    -- Absorb the constant root-number factor without assuming unit norm.
    have hroot : ‖rootNumber χ‖ ≤ Real.exp ‖rootNumber χ‖ := by
      linarith [Real.add_one_le_exp ‖rootNumber χ‖]
    have hlog2 : 1/2 ≤ Real.log (2+‖z‖) := by
      have H := Real.log_le_sub_one_of_pos (show 0 < (1:ℝ)/2 by norm_num)
      rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),Real.log_one] at H
      exact (by linarith : (1/2:ℝ) ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) (by linarith [norm_nonneg z]))
    rw [he,norm_mul]
    calc
      _ ≤ Real.exp ‖rootNumber χ‖ * Real.exp (C'*(1+‖1-z‖)*Real.log (2+‖1-z‖)) :=
        mul_le_mul hroot (hRi (1-z) hw) (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (‖rootNumber χ‖+C'*(1+‖1-z‖)*Real.log (2+‖1-z‖)) := by rw [Real.exp_add]
      _ ≤ Real.exp ((4*C'+2*‖rootNumber χ‖)*r*Real.log (2+‖z‖)) := by
        apply Real.exp_le_exp.mpr
        have hh : 1 ≤ 2*r*Real.log (2+‖z‖) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hh (norm_nonneg (rootNumber χ))]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hA' : 4*C'+2*‖rootNumber χ‖ ≤ A := by
          -- use the larger coefficient fixed below, not a unit-root premise
          dsimp [A]
          linarith [norm_nonneg (rootNumber χ)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' hr0.le) hl

end Dashi.GRHEPCompletedGrowthExact
