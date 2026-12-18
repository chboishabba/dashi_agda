import GRHSharpCutoffGlueExact
import Zeta23.ExplicitFormula.Bridge

/-! The missing first-order angular Fourier bound. Reuse the actual
zeta23 paperFT, not Mathlib's differently normalized transform. The
integration by parts is on an enclosing interval with zero boundary values.
Existing zeroth and second-order bounds belong to zeta23 (Alpöge–Furman /
Anthropic, Apache-2.0); the present adapter is original DASHI source. -/
noncomputable section
namespace Dashi.GRHSharpCutoffExact

open Zeta23 Complex Set MeasureTheory

private def osc (t u : ℝ) : ℂ := Complex.exp (I*(t:ℂ)*(u:ℂ))

private theorem osc_deriv (t u : ℝ) :
    HasDerivAt (osc t) (osc t u * (I*(t:ℂ))) u := by
  have h : HasDerivAt (fun v : ℝ => (v:ℂ)) (1:ℂ) u :=
    Complex.ofRealCLM.hasDerivAt
  simpa [osc] using (h.const_mul (I*(t:ℂ))).cexp

private theorem osc_continuous (t : ℝ) : Continuous (osc t) := by
  unfold osc
  fun_prop

-- Finite interval integration by parts plus exact support reopening.
theorem paperFT_deriv_exact {k : ℝ → ℂ} (hk : ContDiff ℝ 1 k)
    {L : ℝ} (hL : 0 ≤ L) (hs : ∀ u, k u ≠ 0 → |u| ≤ L)
    (t : ℝ) :
    paperFT (deriv k) (t:ℂ) = -(I*(t:ℂ))*paperFT k (t:ℂ) := by
  let a := -L-1
  let b := L+1
  have hsupport : Function.support k ⊆ Icc (-L) L := by
    intro u hu
    exact abs_le.mp (hs u hu)
  have hdSupport : Function.support (deriv k) ⊆ Icc (-L) L :=
    support_deriv_subset.trans (closure_minimal hsupport isClosed_Icc)
  have hka : k a = 0 := by
    by_contra h
    have hh := hsupport (show a ∈ Function.support k from h)
    dsimp [a] at hh
    linarith [hh.1]
  have hkb : k b = 0 := by
    by_contra h
    have hh := hsupport (show b ∈ Function.support k from h)
    dsimp [b] at hh
    linarith [hh.2]
  have hI : Icc (-L) L ⊆ Ioc a b := by
    intro u hu
    exact ⟨by dsimp [a]; linarith [hu.1], by dsimp [b]; linarith [hu.2]⟩
  have hK : Function.support (fun u => k u * osc t u) ⊆ Ioc a b := by
    intro u hu
    apply hI
    apply hsupport
    intro hz
    exact hu (by simp [hz])
  have hD : Function.support (fun u => deriv k u * osc t u) ⊆ Ioc a b := by
    intro u hu
    apply hI
    apply hdSupport
    intro hz
    exact hu (by simp [hz])
  have hdk := hk.continuous_deriv_one
  have hosc := osc_continuous t
  have hIntD := (hdk.mul hosc).intervalIntegrable a b
  have hIntK := (hk.continuous.mul hosc).intervalIntegrable a b
  have hIntE : IntervalIntegrable (fun u => osc t u * (I*(t:ℂ))) volume a b :=
    (hosc.mul continuous_const).intervalIntegrable a b
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub
    (a := a) (b := b)
    (u := k) (u' := deriv k) (v := osc t)
    (v' := fun u => osc t u*(I*(t:ℂ)))
    (fun u _ => (hk.differentiable (by norm_num) u).hasDerivAt)
    (fun u _ => osc_deriv t u) (hdk.intervalIntegrable a b) hIntE
  rw [hka,hkb] at hibp
  simp only [zero_mul,sub_self] at hibp
  have he : (fun u => k u * (osc t u*(I*(t:ℂ)))) =
      fun u => (I*(t:ℂ))*(k u*osc t u) := by
    funext u
    ring
  have hIntE' : IntervalIntegrable (fun u => k u * (osc t u*(I*(t:ℂ)))) volume a b :=
    (hk.continuous.mul (hosc.mul continuous_const)).intervalIntegrable a b
  rw [intervalIntegral.integral_add hIntD hIntE',he,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_integral_of_support_subset hD,
    intervalIntegral.integral_eq_integral_of_support_subset hK] at hibp
  change (paperFT (deriv k) (t:ℂ))+(I*(t:ℂ))*paperFT k (t:ℂ)=0 at hibp
  linear_combination hibp

theorem norm_paperFT_mul_abs_le {k : ℝ → ℂ} (hk : ContDiff ℝ 1 k)
    {L : ℝ} (hL : 0 ≤ L) (hs : ∀ u, k u ≠ 0 → |u| ≤ L)
    (t : ℝ) :
    ‖paperFT k (t:ℂ)‖ * |t| ≤ ∫ u, ‖deriv k u‖ := by
  have hc : HasCompactSupport k := Zeta23.hasCompactSupport_of_support_subset_abs hs
  have hdi : Integrable (deriv k) :=
    hk.continuous_deriv_one.integrable_of_hasCompactSupport hc.deriv
  have hsupport : Function.support k ⊆ Icc (-L) L := by
    intro u hu
    exact abs_le.mp (hs u hu)
  have hdSupport : Function.support (deriv k) ⊆ Icc (-L) L :=
    support_deriv_subset.trans (closure_minimal hsupport isClosed_Icc)
  have hd : ∀ u, deriv k u ≠ 0 → |u| ≤ L := by
    intro u hu
    exact abs_le.mpr (hdSupport hu)
  have h := Zeta23.norm_paperFT_le hdi hd (t:ℂ)
  simp only [Complex.ofReal_im,abs_zero,zero_mul,Real.exp_zero,one_mul] at h
  rw [paperFT_deriv_exact hk hL hs t, norm_mul,norm_neg,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at h
  simpa only [mul_comm] using h

end Dashi.GRHSharpCutoffExact
